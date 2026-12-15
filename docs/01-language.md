# 1 — The SmartTS Language

This document describes SmartTS from a **user** perspective: what you can
write, what the rules are, and what a complete contract looks like. No
knowledge of the implementation is needed here.

---

## Types

SmartTS has these types:

| Type | Description | Example values |
|------|-------------|----------------|
| `int` | Integer | `0`, `42`, `-7` |
| `bool` | Boolean | `true`, `false` |
| `unit` | No value; used as a return type for side-effect-only methods | `()` |
| `{ f1: T1, f2: T2, … }` | Record — a named collection of fields | `{ count: 1, enabled: true }` |
| `list<T>` | List of values of one type | `[1, 2, 3]`, `[]` |
| `variant { A(T) \| B }` | Variant — exactly one of several tagged alternatives | `#A(1)`, `#B` |

Records can be nested: `{ pos: { x: int, y: int }, active: bool }` is a
record whose `pos` field is itself a record.

---

## Contract Structure

A SmartTS program is a single **contract declaration**. There are no
top-level functions or scripts. The contract has a name, a `storage` block,
and one or more methods:

```typescript
contract Name {
  storage: {
    field1: Type,
    field2: Type
  };

  @originate
  methodName(param: Type): ReturnType {
    // body
  }
}
```

### The `storage` block

`storage` declares the contract's persistent fields. Every field must have a
name and a type. Fields are separated by commas:

```typescript
storage: {
  count: int,
  enabled: bool
};
```

The semicolon after the closing `}` is required.

---

## Methods

Every method has a **decorator**, a name, a parameter list, a return type, and
a body.

### Decorators

| Decorator | Meaning |
|-----------|---------|
| `@originate` | Called once to deploy the contract and initialise storage. |
| `@entrypoint` | Can be called by the CLI after deployment. |
| `@private` | Internal helper; can be called from any other method within the same contract, but not from the CLI. |

A contract must have **exactly one** `@originate` method. It may have any
number of `@entrypoint` and `@private` methods.

### Parameters

Parameters are read-only. Each parameter has a name and a type, separated by a
colon:

```typescript
@entrypoint
increment(by: int): int {
  // `by` is read-only here
}
```

### Return type

Every method must declare a return type. Use `unit` when the method does not
return a meaningful value:

```typescript
@originate
init(n: int): unit {
  storage.count = n;
  return ();
}
```

A method with any other return type must reach a `return` on every path:

```typescript
@private
sign(n: int): int {
  if (n < 0) { return 0 - 1; }
  return 1;          // without this line the contract is rejected
}
```

An `if` counts only when both branches return, a `match` only when every case returns, and a `while` never counts.
A `unit` method may omit the final `return ();`.

---

## Locals

Inside a method body, you can declare local variables with `var` (mutable) or
`val` (immutable). Both require an explicit type and an initialiser:

```typescript
var x: int = 10;     // x can be reassigned later
val y: bool = true;  // y cannot be reassigned
```

There are no uninitialised variables in SmartTS.

---

## Statements

### Variable declaration

```typescript
var counter: int = 0;
val limit: int = 100;
```

### Assignment

```typescript
counter = counter + 1;
```

The left-hand side can be a local `var`, a storage field, or a nested field
path:

```typescript
storage.count = 42;           // top-level storage field
storage.pos.x = 10;           // nested storage field
myRecord.enabled = false;     // field of a local var
```

Parameters and `val` locals cannot be assigned.

### Block

A block groups multiple statements between `{` and `}`. Statements within a
block are executed in order, each terminated by `;`:

```typescript
{
  var x: int = 1;
  var y: int = 2;
  storage.sum = x + y;
}
```

### If / else

```typescript
if (storage.enabled) {
  storage.count = storage.count + by;
} else {
  storage.count = storage.count;
}
```

The `else` branch is optional. Both branches must be blocks.

### While loop

```typescript
while (i < 10) {
  storage.count = storage.count + 1;
  i = i + 1;
}
```

### Return

```typescript
return storage.count;
```

Methods with return type `unit` return `()`, explicitly or by reaching their end:

```typescript
return ();
```

---

## Expressions

### Arithmetic

| Operator | Meaning | Operand types | Result |
|----------|---------|---------------|--------|
| `+` | Addition | `int`, `int` | `int` |
| `-` | Subtraction | `int`, `int` | `int` |
| `*` | Multiplication | `int`, `int` | `int` |
| `/` | Division | `int`, `int` | `int` |
| `%` | Remainder | `int`, `int` | `int` |

Division and remainder by zero are **runtime errors**.

### Comparison

| Operator | Meaning | Operand types | Result |
|----------|---------|---------------|--------|
| `<` | Less than | `int`, `int` | `bool` |
| `<=` | Less than or equal | `int`, `int` | `bool` |
| `>` | Greater than | `int`, `int` | `bool` |
| `>=` | Greater than or equal | `int`, `int` | `bool` |
| `==` | Equal | comparable, same type | `bool` |
| `!=` | Not equal | comparable, same type | `bool` |

`==` and `!=` need two values of the **same type**, and that type must be comparable.
The comparable types are `int`, `bool`, `unit`, and records made only of comparable types.
Lists are not comparable, as in Michelson, and neither is a record that holds one.
Variants are not comparable either: test them with `match`.
Comparing an `int` to a `bool` is a type error.

### Boolean

| Operator | Meaning | Example |
|----------|---------|---------|
| `!e` | Logical not | `!storage.enabled` |
| `e1 && e2` | Logical and | `x > 0 && x < 10` |
| `e1 \|\| e2` | Logical or | `x < 0 \|\| x > 100` |

### Operator Precedence

From highest (evaluated first) to lowest (evaluated last):

| Priority | Operators |
|----------|-----------|
| 1 (highest) | unary `!` |
| 2 | `*`, `/`, `%` |
| 3 | `+`, `-` |
| 4 | `::`, `++` |
| 5 | `==`, `!=`, `<=`, `>=`, `<`, `>` |
| 6 | `&&` |
| 7 (lowest) | `\|\|` |

Arithmetic and boolean operators are **left-associative**: `1 - 2 - 3` means `(1 - 2) - 3`.
`::` and `++` are **right-associative**, so `1 :: 2 :: xs` means `1 :: (2 :: xs)` and `0 :: xs ++ ys` means `0 :: (xs ++ ys)`.
Comparisons do not chain: `a == b == c` is a parse error.

Use parentheses to override precedence: `(a + b) * c`.

### Private method calls

A `@private` method is called like a function expression. The call evaluates
to the method's return value, and any storage mutations made inside the callee
propagate back to the caller:

```typescript
storage.count = clampedAdd(storage.count, by, 1000);
```

The argument list matches the method's formal parameter list in order. Calling
an unknown method, passing the wrong number of arguments, or passing an
argument of the wrong type is a type error caught at check time.

Only `@private` methods can be called this way. `@entrypoint` and `@originate`
methods are not callable from within the contract.

---

### Field access

Use `.` to read a field from a record or from storage:

```typescript
storage.count         // field of storage
pos.x                 // field of a local record variable
storage.pos.x         // nested field of storage
{ a: 1, b: true }.a   // field of a record literal — evaluates to 1
```

### Record literals

```typescript
{ count: 10, enabled: true }
{ x: a + 1, y: b }
```

The inferred type follows source order: `{ a: int, b: bool }` and
`{ b: bool, a: int }` are **different** types.
A record literal may not repeat a field name.

### List literals and comprehensions

```typescript
[]                          // empty list
[1, 2, 3]                   // list literal
[[1, 2], [3]]               // lists nest
[x + 1 for x in xs]         // comprehension: one generator
[x for x in xs if x > 0]    // a guard filters the items
[x + y for x in xs for y in ys]   // several generators
```

A comprehension is `[element clause clause …]`. The first clause must be a
generator (`for name in expression`); later clauses may be generators or
guards (`if expression`) in any order. `for` and `in` are reserved words.

Two operators build lists from other lists:

| Operator | Meaning | Operand types | Result | Example |
|----------|---------|---------------|--------|---------|
| `x :: xs` | Cons: `x` in front of `xs` | `T`, `list<T>` | `list<T>` | `1 :: [2, 3]` is `[1, 2, 3]` |
| `xs ++ ys` | Concatenation | `list<T>`, `list<T>` | `list<T>` | `[1, 2] ++ [3]` is `[1, 2, 3]` |

Both evaluate the left operand first.
Under a declared type, `[]` may appear on either side, as in `val xs: list<int> = 1 :: [];`.
Without one, the left operand decides the type, so `1 :: []` works but `[] ++ [1]` does not: its left operand is a `[]` with no type.

The interpreter evaluates lists and comprehensions, as described in [06-interpreter.md](06-interpreter.md#lists).
`samples/Lists.smartts` is a complete example.
The type checker gives a list the type `list<T>`, and a comprehension the type `list<B>`, where `B` is the type of its element expression.
The rules are in [05-type-checker.md](05-type-checker.md).

`[]` does not say the type of its elements, so it takes the type declared where it appears: a `val` or `var`, the return type, a parameter, or the storage field it is assigned to.
That type also reaches a `[]` nested in a list, a record or a constructor:

```typescript
val xs: list<int> = [];                 // list<int>
val n: list<list<int>> = [[], [1]];     // the inner [] is list<int>
storage.r = { a: [], n: 1 };            // the field type of storage.r
```

Where no type is declared, `[]` is an error, as in `[] == []` or `[x + 1 for x in []]`.
Declare it first: `val e: list<int> = []; … [x + 1 for x in e]`.

### Variants

```typescript
variant { Circle(int) | Empty }      // type: one tag or the other
#Circle(5)                           // build a value; #Empty and #Empty() have no payload
match (s) {                          // consume a value (a statement)
  Circle(r) => { return r; }         // r is bound to the payload
  _ => { return 0; }                 // wildcard: any other tag
}
```

A tag without parentheses has payload `unit`. `match` must cover every tag or
end with `_`.
Like `[]`, a constructor does not say its whole type, so it takes the variant declared where it appears, as in `storage.last = #Empty;`.
Where no type is declared, as in `#A == #B` or `match (#A) { … }`, it is an error.
A variant does not fit where a variant with more tags is declared: `variant { A | B }` and `variant { A | B | C }` are different types.
The type checker rejects a `match` that misses a tag, repeats a tag, or examines something that is not a variant.
The rules are in [05-type-checker.md](05-type-checker.md).

---

## Accessing and Mutating Storage

Inside any method, `storage` refers to the contract's persistent state. You
can **read** a field:

```typescript
return storage.count;
```

And you can **write** a field:

```typescript
storage.count = storage.count + by;
```

### Initialising the storage

The `@originate` method starts with an uninitialised storage.
The type checker requires that it writes the whole storage, at every depth, before it ends, and that it writes each part before reading it.

```typescript
@originate
init(start: int): unit {
  storage.pos.x = start;
  storage.pos.y = storage.pos.x;   // allowed: x is already written
  return ();
}
```

The check does not evaluate conditions, so it only counts a write that certainly happens:

- an `if` counts it when both branches write it;
- a `match` counts it when every case writes it;
- a write inside a `while` body or inside a comprehension does not count, because it may never run;
- a write made by a `@private` method counts, except for what a recursive call writes.

When in doubt, write the field before the loop or the conditional, for example `storage.total = 0;`.
The `@private` methods that `@originate` calls are checked in the same way, and entrypoints are not restricted.

---

## Complete Example: Counter

The canonical example in `samples/Counter.smartts`:

```typescript
contract Counter {
  storage: {
    count: int,
    enabled: bool
  };

  @originate
  init(initialCount: int): unit {
    storage.count = initialCount;
    storage.enabled = true;
    return ();
  }

  @entrypoint
  increment(by: int): int {
    if (storage.enabled) {
      storage.count = clampedAdd(storage.count, by, 1000);
    } else {
      storage.count = storage.count;
    }
    return storage.count;
  }

  @entrypoint
  setEnabled(value: bool): unit {
    storage.enabled = value;
    return ();
  }

  @private
  clampedAdd(a: int, b: int, limit: int): int {
    var result: int = a + b;
    if (result > limit) {
      result = limit;
    }
    return result;
  }
}
```

Notice:
- `init` writes both storage fields directly and returns `()`.
- `increment` delegates the arithmetic to the private helper `clampedAdd`,
  which caps the result at 1000. Storage mutations inside `clampedAdd`
  propagate back to `increment`.
- `setEnabled` takes a `bool` parameter and writes it directly to storage.
- All methods that return `unit` end with `return ();`.

---

**What to read next →** [02-pipeline.md](02-pipeline.md)
