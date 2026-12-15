# 5 — The Type Checker

The type checker is the second stage of the pipeline. It reads the `Contract`
AST produced by the parser and either reports the first type error it finds,
or returns `Right` with the same contract annotated with the type of every
expression (a `TypedContract`), which is what the interpreter then runs.

---

## Three Errors the Type Checker Catches

Before diving into how it works, here are three concrete examples of what the
type checker prevents.

### Error 1: Return type mismatch

```typescript
contract C {
  storage: { x: int };

  @originate
  init(): int {
    return true;  // int expected, bool given
  }
}
```

Error: `return value has wrong type: expected int, inferred bool.`

### Error 2: Arithmetic on a non-integer

```typescript
contract C {
  storage: { x: int };

  @originate
  init(): int {
    return 1 + true;  // both operands must be int
  }
}
```

Error: `right operand of arithmetic operator has wrong type: expected int, inferred bool.`

### Error 3: Assignment to an immutable val

```typescript
contract C {
  storage: { x: int };

  @originate
  init(): int {
    val v: int = 1;
    v = 2;  // val cannot be reassigned
    return 0;
  }
}
```

Error: `Cannot assign to immutable val 'v' (or through it for field updates).`

---

## How the Type Checker Works

The entry point is:

```haskell
typeCheckContract :: ParsedContract -> Either String TypedContract
```

It runs these checks in order:

1. **Duplicate storage fields** — no two fields in `storage: { … }` may share
   a name.
2. **Duplicate parameters** — within each method, no two formal parameters may
   share a name.
3. **Method bodies** — every method is checked independently with
   `checkMethod`.
4. **Return on every path**: a method whose return type is not `unit` must
   reach a `return`; see [Return on every path](#return-on-every-path).
5. **Storage initialization**: the `@originate` method must write the whole
   storage; see [Storage initialization](#storage-initialization).

### Tracking names with `TcEnv`

To know the type of a variable at any point in a method body, the type checker
keeps an environment:

```haskell
data TcEnv = TcEnv
  { envStorageType        :: Type               -- the contract's full storage record type
  , envBindings           :: Map Name TcBinding
  , envFunctionSignatures :: Map Name Signature -- callable @private methods
  , envReturnType         :: Type               -- the method's declared return type
  }
```

`envFunctionSignatures` is built once per method check from all `@private`
methods in the contract (`buildSigMap`), so every method — `@originate`,
`@entrypoint`, or `@private` — can call any private helper.

Each binding records whether the name is a parameter, a mutable local (`var`),
or an immutable local (`val`):

```haskell
data BindingKind = Param | LocalMutable | LocalImmutable
```

### The checking monad

Rather than threading `TcEnv` manually through every function, the type checker
uses a monad:

```haskell
type TcM = StateT TcEnv (Either String)
```

`checkStmt` and `inferExpr` both run in `TcM`. Reading the environment uses
`gets`; adding a new local uses `modify`. Errors short-circuit via `lift .
Left`. The entry function `checkMethod` runs a `TcM` action with
`runStateT` and discards the final environment.

The environment for a method starts with all parameters bound as `Param`. As
the checker walks the statement sequence, `var` and `val` declarations extend
the map via `modify`, so declarations in earlier statements are visible to
later ones in the same sequence.

---

## Scoping Rules

### Statement sequences

`checkStmt` for `SequenceStmt` uses `mapM` in `TcM`, whose state carries the environment from
left to right:

```
stmt1 → extended env → stmt2 → extended env → stmt3 → …
```

A `var x` or `val x` declaration in `stmt1` is visible in `stmt2` and beyond.

### Branches do not export locals

`if` and `while` branches are checked inside `withSavedEnv`, which saves the
current `TcEnv` before entering the branch and restores it afterwards. Any
`var` or `val` declared inside a branch does not escape:

```typescript
if (flag) {
  var inner: int = 10;  // inner is visible only inside this branch
}
// inner is NOT in scope here
```

### Shadowing parameters

Declaring `var x` or `val x` is rejected if `x` is already a **local** in
the current environment. But if `x` is only a **parameter**, the declaration
is allowed and the new local **shadows** the parameter for the following
statements of the same block.
This mirrors the runtime lookup order: locals are checked before parameters.
When an `if` branch, a `while` body or a `match` case ends, the parameter is visible again, both in the type checker and in the interpreter.

---

## Expression Typing Rules

The core function is:

```haskell
inferExpr :: Expr () -> TcM (Expr Type)
```

It returns the same expression with every node annotated with its type.
It reads the environment with `gets`.
Only `checkStmt` extends the bindings map for the statements that follow; a list comprehension adds the names of its generators inside `withSavedEnv`, so they disappear when it ends.

Summary of the rules:

| Expression | Type |
|------------|------|
| Integer literal | `int` |
| `true` / `false` | `bool` |
| `()` | `unit` |
| `storage` | the contract's storage record type |
| `x` (variable) | the type bound to `x` in the environment |
| `e.f` | the type of field `f` in the record type of `e` |
| `{ k1: e1, … }` | `{ k1: T1, … }` where each `Ti` is inferred from `ei`; no field name may repeat |
| `f(e1, …, en)` | the `returnType` of the signature for `f` (arity and argument types must match) |
| `!e` | `bool` (requires `e : bool`) |
| `e1 && e2`, `e1 \|\| e2` | `bool` (requires both operands `bool`) |
| `+`, `-`, `*`, `/`, `%` | `int` (requires both operands `int`) |
| `<`, `<=`, `>`, `>=` | `bool` (requires both operands `int`) |
| `==`, `!=` | `bool` (requires both operands comparable, and of the **same** type) |
| `#Tag(e)` | `variant { Tag(T) }` where `T` is the type of `e` (a *partial* type, see below) |
| `[]` | `list<never>` (a *partial* type, see below) |
| `[e1, …, en]` | `list<T>` where `T` is the type of `e1`; every other `ei` must fit `T` |
| `[b for x in xs if g …]` | `list<B>` where `B` is the type of `b`; see [List comprehensions](#list-comprehensions) |

### Type equality

Two types are equal if and only if:

- They are the same primitive (`int`, `bool`, or `unit`), **or**
- They are both records, or both variants, of the same length, and at each position `i`, the
  names are equal and the types are recursively equal, **or**
- They are both lists with equal element types.

For records and variants the order is part of the type: `{ a: int, b: bool }` and
`{ b: bool, a: int }` are different, and so are `variant { A | B }` and `variant { B | A }`.
Equality is what `==` and `!=` use.

### Well-formed types

A type written by the user is checked before it is used, at every depth.
No record may repeat a field name, and no variant may repeat a tag.
This applies to storage fields, parameters, return types, and the types of `val` and `var`.
The error says where the type was written, for example
``Local `x` has an ill-formed type: duplicate tag `A` in variant { A | A }.``

### Values that carry only part of their type

The checker has a single mode: every expression infers its own type, from the bottom up, and the
result is compared with the declared type.
Two expressions cannot know their whole type from themselves:

- `#Ok(1)` does not say *which* variant it belongs to.
  It could be `variant { Ok(int) | Err }` or `variant { Ok(int) | Pending }`.
- `[]` does not say the type of its elements.

Instead of receiving the expected type from outside, each one infers a **partial type**:
`#Ok(1)` has type `variant { Ok(int) }` and `[]` has type `list<never>`.
`never` is the type of no value at all, so it fits anywhere.
The comparison with the declared type is then not equality, but `conforms got expected`
(used by `return`, `val`, `var`, assignment, call arguments and conditions):

1. `never` fits any type.
2. `list<a>` fits `list<b>` if `a` fits `b`.
3. A record fits another if it has the same fields, in the same order, and each field type fits.
4. A variant fits another if each of its tags appears in the other, in the same relative order,
   and each payload fits.
   The order is kept because the `or` of Michelson is an ordered tree.

For every other pair of types, `conforms` is equality.
It is not symmetric: `list<never>` fits `list<int>`, but `list<int>` does not fit `list<never>`.

| Program | Result |
|---------|--------|
| `val r: variant { Ok(int) \| Err } = #Ok(1);` | accepted |
| `val n: list<list<int>> = [[1], []];` | accepted |
| `storage.r = { a: [], n: 1 };` | accepted |
| `val o: variant { Some(int) \| None } = #Other(1);` | ``expected variant { Some(int) \| None }, inferred variant { Other(int) }`` |
| `val x: variant { Some(int) \| None } = #Some(true);` | ``inferred variant { Some(bool) }`` |
| `val y: list<int> = [1, true];` | ``element 2 of the list literal has wrong type: expected int, inferred bool`` |

Two limitations follow from this design, and both are deliberate:

1. The first element of a list literal decides the type of the list.
   `[#A, #B]` and `[[], [1]]` are rejected.
   To build a list of different constructors, declare each element with a `val` of the full variant type.
2. The typed tree keeps the partial type: the node for `#Ok(1)` is annotated `variant { Ok(int) }`, and the one for `[]`, `list<never>`.
   The interpreter never reads that annotation.
   Code generation will need the whole type (`LEFT t`, `NIL t` in Michelson), so it has to complete it first.
   `translateType TNever` is an `error` until then.

### Comparable types

`==` and `!=` accept the basic types (`int`, `bool`, `unit`) and records made only of comparable types.
Lists are never comparable, because Michelson only compares comparable types and a list is not one.
A variant could be, but it is left out of this delivery: test a variant with `match`.
Comparability is checked before equality, so `v == #None` reports
``Cannot compare values of type variant { … } with ==; lists and variants are not comparable (use match for variants).``
and not a mismatch between two types.

---

## Statement Checking Rules

| Statement | Rule |
|-----------|------|
| `return e` | Infer type of `e`; must fit `envReturnType`. |
| `var x: T = e` | No duplicate local `x`; `T` well formed; infer type of `e`; must fit `T`; add `LocalMutable` binding. |
| `val x: T = e` | Same as `var`, but binding is `LocalImmutable`. |
| `lv = e` | Check `lv` is assignable; compute type of `lv`; infer type of `e`; must fit. |
| `if (cond) then [else]` | Cond must be `bool`; check each branch with outer env; env unchanged after. |
| `while (cond) body` | Cond must be `bool`; check body with outer env; env unchanged after. |
| `match (e) { cases }` | `e` must be a variant; every case must name a tag of it; no tag repeats; every tag appears unless there is a `_`; see [Match](#match). |

### Match

`match (e) { … }` consumes a variant.
The type of `e` is inferred first, and it must be a variant.
The message is ``match scrutinee must be a variant, but it has type int.``

Each case is checked on its own, in order:

- A case `Tag(x) => body` needs `Tag` to be a tag of the variant.
  The message is ``Tag `Z` is not part of variant { A | B }.``
- `x` is an immutable local with the type of the payload of `Tag`.
  It exists only in `body`, and it may shadow a parameter, which comes back after the `match`.
- A tag without payload has payload `unit`, so `B(u)` is accepted and `u` has type `unit`.
- A `_` case has no tag and binds no name.
- Whatever `body` declares disappears at the end of the case.

After all the cases, the coverage is checked on the whole list:

- A tag that appears twice is an error, even with a `_`: ``Tag `A` is handled more than once in this match.``
- Unless there is a `_`, every tag of the variant must appear: ``match is not exhaustive: missing `B`, `C`; add those cases or a `_` case.``

A case written after a `_` never runs, but it is not a type error.
The scrutinee of `match (#A(1)) { … }` has only its own tag, so one case is enough.

### List comprehensions

`[body clause …]` reads its clauses from left to right, and each generator creates a name for everything that follows it.

- `for x in xs`: `xs` is inferred first, and it must be a list.
  The message is ``generator `for x in ...` needs a list, but the expression has type int.``
  Then `x` becomes an immutable local with the element type, for the next clauses and the body.
  `x` may shadow a parameter, but not a `val`, a `var` or an earlier generator (`Duplicate local`).
- `if g`: `g` must fit `bool`.
- The body is inferred last, with every generator in scope.
  The result is `list<B>`, where `B` is the type of the body.

The names of the generators do not exist after the comprehension.
A source `[]` has type `list<never>`, so the element has type `never`, which fits anywhere: `[x + 1 for x in []]` is `list<int>`.
The body may be a constructor: `[#Ok(x) for x in xs]` has type `list<variant { Ok(int) }>`, which fits `list<variant { Ok(int) | Err }>`.

### Assignability

Before type-checking an assignment's right-hand side, the checker verifies
the left-hand side is writable:

- `LStorage` or any `LField` rooted at `LStorage` — always assignable.
- `LVar x` or `LField (LVar x) …` — `x` must be a `LocalMutable` binding.
  Parameters (`Param`) and immutable locals (`LocalImmutable`) are rejected.

---

## Return on every path

A method whose return type is not `unit` must reach a `return` however it runs.
Otherwise the caller would receive no value.
The function `alwaysReturns` answers whether control never goes past a statement:

| Statement | Never goes past it when |
|-----------|-------------------------|
| `return e` | always |
| a sequence | one of its statements never goes past |
| `if` with `else` | both branches do |
| `match` | every case that can run does (the cases after a `_` cannot) |
| `if` without `else`, `while`, declarations, assignments | never |

Conditions are not evaluated, so even `while (true) { return 1; }` needs a `return` after it.
The message is ``Method `f` can finish without a `return`, but its return type is int.``
A `unit` method may reach its end, and then returns `()`.

---

## Storage initialization

`checkStorageInit`, in `lib/SmartTS/StorageInit.hs`, runs after all the methods are typed.
Without it, a contract could persist an incomplete storage, which no later command can load, or read a field that does not exist yet.

Only the `@originate` method and the `@private` methods it calls are analyzed, because entrypoints always start from a complete storage.
The analysis follows the code in evaluation order and keeps what has certainly been written:

```haskell
data Init
  = Whole
  | Fields (Map Name Init)  -- a record that is only written in these fields
```

- `storage.a.b = e` marks the path `a.b`; a record whose fields are all written becomes `Whole`.
- Reading `storage`, or a path of it, requires that part to be `Whole`.
- After an `if` or a `match`, only what every branch wrote remains (`meet`).
  The cases after a `_` never run and are ignored.
- The body of a `while` is checked, but its writes are dropped, because it may not run.
  The same applies to a comprehension, except for the source of its first generator.
- A call to a `@private` method continues the analysis inside it, and keeps what every way out of it wrote.
  A recursive call is not followed.
- Every `return` of the `@originate` method, and its end, must have the whole storage written.

The messages are:

```
`@originate` method `init` can finish without initializing `storage.pos.y`.
`storage.a` is read before it is initialized, in `@originate` method `init` (through `peek`).
```

The check is conservative.
When it cannot tell that a write happens, it rejects the contract, even in cases that would run fine, such as two complementary `if` statements.

---

## What the Type Checker Does Not Verify

- **Termination**: a `while` loop may never end.
- **Division by zero**: still a runtime error.
- **Exactly one `@originate`**: the interpreter enforces this when a contract is
  originated.
- **Polymorphism, type inference** — the language is fully annotated by
  design; the checker infers expression types but all declarations carry
  explicit annotations.

---

## Key Design Decision: First Error Only

The type checker stops and reports the first error it encounters. It does not
collect multiple errors and report them all at once. This is appropriate for
a language where contracts are short and errors are typically fixed one at a
time.

---

**What to read next →** [06-interpreter.md](06-interpreter.md)
