{-# LANGUAGE OverloadedStrings #-}

module Main (main) where

import Test.Tasty
import Test.Tasty.HUnit
import SmartTS.IR.AST
import SmartTS.Parser
import Control.Monad (foldM)
import Data.Aeson (Value (..), object, toJSON, (.=))
import Data.Either (isLeft)
import Data.List (isInfixOf)
import qualified Data.Map.Strict as M
import SmartTS.Interpreter
  ( ContractInstance (..)
  , callEntrypointWithJsonArgs
  , contractInstanceFromStorageValue
  , exprToJson
  , jsonToExprByType
  , originateWithJsonArgs
  )
import SmartTS.TypeCheck (typeCheckContract)
import SmartTS.CodeGen.CompileLLTZ (translateType)
import qualified SmartTS.IR.LLTZ as L
import Control.Monad.State (runStateT, modify)
import SmartTS.Interpreter (Runtime (..), Binding (..), EvalM, evalExpr, withLocal)

main :: IO ()
main = defaultMain tests

tests :: TestTree
tests =
  testGroup
    "SmartTS"
    [ testGroup
        "Parser Tests"
        [ contractTests
        , storageTests
        , methodTests
        , expressionTests
        , statementTests
        , errorTests
        , listTests
        , variantParsingTests
        ]
    , typeCheckTests
    , variantAndListValueTests
    , matchTypeTests
    , comprehensionTypeTests
    , interpreterTests
    , blockScopeTests
    , recordEqualityTests
    , storageInitTests
    , returnPathTests
    , recordLiteralTests
    , listInterpreterTests
    , listOperatorTests
    ]

-- Helper function to parse and assert success
parseSuccess :: String -> (ParsedContract -> Assertion) -> Assertion
parseSuccess input assertion = case parseContractFromString input of
  Left err      -> assertFailure $ "Parse failed: " ++ show err
  Right contract -> assertion contract

-- | Parse @return expr;@ in a method and hand the returned expression to the assertion.
parsesReturn :: String -> (ParsedExpr -> Assertion) -> Assertion
parsesReturn expr assertion =
  parseSuccess ("contract T { storage: { x: int }; @entrypoint t(): unit { return " ++ expr ++ "; } }") $ \c ->
    case c of
      Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt [ReturnStmt e])] -> assertion e
      _ -> assertFailure ("unexpected contract: " ++ show c)

-- Helper function to parse and assert failure
parseFailure :: String -> Assertion
parseFailure input = case parseContractFromString input of
  Left _  -> return ()  -- Expected failure
  Right _ -> assertFailure "Expected parse failure but got success"

typeCheckSuccess :: String -> Assertion
typeCheckSuccess input = case parseContractFromString input of
  Left err -> assertFailure $ "Parse failed: " ++ show err
  Right c ->
    case typeCheckContract c of
      Left err -> assertFailure $ "Type check failed: " ++ err
      Right _  -> return ()

typeCheckFailure :: String -> Assertion
typeCheckFailure input = case parseContractFromString input of
  Left err -> assertFailure $ "Parse failed (need valid parse for type test): " ++ show err
  Right c ->
    case typeCheckContract c of
      Left _  -> return ()
      Right _ -> assertFailure "Expected type error but checking succeeded"

-- Like 'typeCheckFailure', but the error message must also contain @expected@,
-- so a test cannot pass because of an unrelated error.
typeCheckFailureWith :: String -> String -> Assertion
typeCheckFailureWith expected input = case parseContractFromString input of
  Left err -> assertFailure $ "Parse failed (need valid parse for type test): " ++ show err
  Right c ->
    case typeCheckContract c of
      Left err
        | expected `isInfixOf` err -> return ()
        | otherwise ->
            assertFailure $
              "Type error message does not contain " ++ show expected ++ ".\nActual message: " ++ err
      Right _ -> assertFailure "Expected type error but checking succeeded"

contractTests :: TestTree
contractTests = testGroup "Contract Parsing"
  [ testCase "Simple contract with storage and method" $
      parseSuccess "contract MyContract { storage: { x: int }; @originate init(): int { return 0; } }" $ \contract ->
        case contract of
          Contract "MyContract" [( "x", TInt)] [MethodDecl Originate "init" [] TInt (SequenceStmt [ReturnStmt (CInt _ 0)])] ->
            return ()
          _ -> assertFailure $ "Unexpected contract structure: " ++ show contract

  , testCase "Contract with multiple storage fields" $
      parseSuccess "contract Test { storage: { x: int, y: int }; @entrypoint test(): int { return 1; } }" $ \contract ->
        case contract of
          Contract "Test" storage _ ->
            assertEqual "Storage should have 2 fields" 2 (length storage)
          _ -> assertFailure "Unexpected contract name"

  , testCase "Contract with multiple methods" $
      parseSuccess "contract Test { storage: { x: int }; @originate init(): int { return 0; } @entrypoint inc(): int { return 1; } }" $ \contract ->
        case contract of
          Contract _ _ methods ->
            assertEqual "Should have 2 methods" 2 (length methods)
  ]

storageTests :: TestTree
storageTests = testGroup "Storage Parsing"
  [ testCase "Single storage field" $
      parseSuccess "contract Test { storage: { x: int }; @originate init(): int { return 0; } }" $ \contract ->
        case contract of
          Contract _ [(name, typ)] _ -> do
            assertEqual "Storage field name" "x" name
            assertEqual "Storage field type" TInt typ
          _ -> assertFailure "Unexpected storage structure"

  , testCase "Multiple storage fields" $
      parseSuccess "contract Test { storage: { x: int, y: int, z: int }; @originate init(): int { return 0; } }" $ \contract ->
        case contract of
          Contract _ storage _ ->
            assertEqual "Should have 3 storage fields" 3 (length storage)

  , testCase "Storage with single field (no comma)" $
      parseSuccess "contract Test { storage: { x: int }; @originate init(): int { return 0; } }" $ \contract ->
        case contract of
          Contract _ storage _ ->
            assertEqual "Should have 1 storage field" 1 (length storage)
  ]

methodTests :: TestTree
methodTests = testGroup "Method Parsing"
  [ testCase "Method with @originate decorator" $
      parseSuccess "contract Test { storage: { x: int }; @originate init(): int { return 0; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl Originate "init" [] TInt _] ->
            return ()
          _ -> assertFailure "Expected @originate method"

  , testCase "Method with @entrypoint decorator" $
      parseSuccess "contract Test { storage: { x: int }; @entrypoint test(): int { return 0; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl EntryPoint "test" [] TInt _] ->
            return ()
          _ -> assertFailure "Expected @entrypoint method"

  , testCase "Method with @private decorator" $
      parseSuccess "contract Test { storage: { x: int }; @private helper(): int { return 0; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl Private "helper" [] TInt _] ->
            return ()
          _ -> assertFailure "Expected @private method"

  , testCase "Method with parameters" $
      parseSuccess "contract Test { storage: { x: int }; @entrypoint add(a: int, b: int): int { return a + b; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl EntryPoint "add" params TInt _] -> do
            assertEqual "Should have 2 parameters" 2 (length params)
            case params of
              [FormalParameter "a" TInt, FormalParameter "b" TInt] ->
                return ()
              _ -> assertFailure "Unexpected parameter structure"
          _ -> assertFailure "Unexpected method structure"

  , testCase "Method with single parameter" $
      parseSuccess "contract Test { storage: { x: int }; @entrypoint inc(x: int): int { return x + 1; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ params _ _] ->
            assertEqual "Should have 1 parameter" 1 (length params)
          _ -> assertFailure "Unexpected method structure"

  , testCase "Method with empty parameter list" $
      parseSuccess "contract Test { storage: { x: int }; @originate init(): int { return 0; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ params _ _] ->
            assertEqual "Should have 0 parameters" 0 (length params)
          _ -> assertFailure "Unexpected method structure"
  ]

expressionTests :: TestTree
expressionTests = testGroup "Expression Parsing"
  [ testCase "Integer literal" $
      parseSuccess "contract Test { storage: { x: int }; @originate init(): int { return 42; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt [ReturnStmt (CInt _ 42)])] ->
            return ()
          _ -> assertFailure $ "Expected integer literal 42, got: " ++ show contract

  , testCase "Variable reference" $
      parseSuccess "contract Test { storage: { x: int }; @entrypoint test(): int { return x; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt [ReturnStmt (Var _ "x")])] ->
            return ()
          _ -> assertFailure $ "Expected variable reference, got: " ++ show contract

  , testCase "Addition expression" $
      parseSuccess "contract Test { storage: { x: int }; @entrypoint test(): int { return 1 + 2; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt [ReturnStmt (Add _ (CInt _ 1) (CInt _ 2))])] ->
            return ()
          _ -> assertFailure $ "Expected addition expression, got: " ++ show contract

  , testCase "Subtraction expression" $
      parseSuccess "contract Test { storage: { x: int }; @entrypoint test(): int { return 5 - 3; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt [ReturnStmt (Sub _ (CInt _ 5) (CInt _ 3))])] ->
            return ()
          _ -> assertFailure $ "Expected subtraction expression, got: " ++ show contract

  , testCase "Chained addition" $
      parseSuccess "contract Test { storage: { x: int }; @entrypoint test(): int { return 1 + 2 + 3; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt [ReturnStmt expr])] -> do
            -- Should parse as (1 + 2) + 3 due to left associativity
            case expr of
              Add _ (Add _ (CInt _ 1) (CInt _ 2)) (CInt _ 3) ->
                return ()
              _ -> assertFailure $ "Expected left-associative addition, got: " ++ show expr
          _ -> assertFailure $ "Unexpected expression structure: " ++ show contract

  , testCase "Mixed addition and subtraction" $
      parseSuccess "contract Test { storage: { x: int }; @entrypoint test(): int { return 10 - 2 + 3; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt [ReturnStmt expr])] -> do
            -- Should parse as (10 - 2) + 3 due to left associativity
            case expr of
              Add _ (Sub _ (CInt _ 10) (CInt _ 2)) (CInt _ 3) ->
                return ()
              _ -> assertFailure $ "Expected left-associative mixed operations, got: " ++ show expr
          _ -> assertFailure $ "Unexpected expression structure: " ++ show contract

  , testCase "Parenthesized expression" $
      parseSuccess "contract Test { storage: { x: int }; @entrypoint test(): int { return (1 + 2); } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt [ReturnStmt (Add _ (CInt _ 1) (CInt _ 2))])] ->
            return ()
          _ -> assertFailure $ "Expected parenthesized addition, got: " ++ show contract

  , testCase "Unit expression" $
      parseSuccess "contract Test { storage: { x: int }; @entrypoint test(): int { return (); } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt [ReturnStmt (Unit _)])] ->
            return ()
          _ -> assertFailure $ "Expected unit expression, got: " ++ show contract

  , testCase "Boolean expression (&&) and boolean type" $
      parseSuccess "contract Test { storage: { x: int }; @entrypoint check(): bool { return true && false; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ "check" [] TBool (SequenceStmt [ReturnStmt (And _ (CBool _ True) (CBool _ False))])] ->
            return ()
          _ -> assertFailure $ "Expected boolean && expression, got: " ++ show contract

  , testCase "Not expression" $
      parseSuccess "contract Test { storage: { x: int }; @entrypoint notit(): bool { return !false; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ "notit" [] TBool (SequenceStmt [ReturnStmt (Not _ (CBool _ False))])] ->
            return ()
          _ -> assertFailure $ "Expected !false, got: " ++ show contract

  , testCase "Relational expression (==)" $
      parseSuccess "contract Test { storage: { x: int }; @entrypoint eq(): bool { return 1 == 2; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ "eq" [] TBool (SequenceStmt [ReturnStmt (Eq _ (CInt _ 1) (CInt _ 2))])] ->
            return ()
          _ -> assertFailure $ "Expected 1 == 2, got: " ++ show contract

  , testCase "Mul/Div/Mod expressions" $
      parseSuccess "contract Test { storage: { x: int }; @entrypoint arith(): int { return 6 * 7; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ "arith" [] TInt (SequenceStmt [ReturnStmt (Mul _ (CInt _ 6) (CInt _ 7))])] ->
            return ()
          _ -> assertFailure $ "Expected 6 * 7, got: " ++ show contract

  , testCase "Record type and record literal" $
      parseSuccess "contract Test { storage: { x: int }; @entrypoint get(): { a: int, b: bool } { return { a: 1, b: true }; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ "get" [] (TRecord [("a", TInt), ("b", TBool)]) (SequenceStmt [ReturnStmt (Record _ [("a", CInt _ 1), ("b", CBool _ True)])])] ->
            return ()
          _ -> assertFailure $ "Expected record type/literal, got: " ++ show contract

  , testCase "Record field access (x.f)" $
      parseSuccess "contract Test { storage: { x: { a: int, b: bool } }; @entrypoint proj(): int { return x.a; } }" $ \contract ->
        case contract of
          Contract _ _
            [ MethodDecl _ "proj" [] TInt
                (SequenceStmt [ReturnStmt (FieldAccess _ (Var _ "x") "a")])
            ] ->
              return ()
          _ -> assertFailure $ "Expected projection x.a, got: " ++ show contract

  , testCase "Chained field access (x.a.b)" $
      parseSuccess "contract Test { storage: { x: { a: { b: int } } }; @entrypoint proj2(): int { return x.a.b; } }" $ \contract ->
        case contract of
          Contract _ _
            [ MethodDecl _ "proj2" [] TInt
                (SequenceStmt
                  [ReturnStmt (FieldAccess _ (FieldAccess _ (Var _ "x") "a") "b")])]
            -> return ()
          _ -> assertFailure $ "Expected chained projection x.a.b, got: " ++ show contract

  , testCase "Chained field access on record literal (..a.b)" $
      parseSuccess "contract Test { storage: { x: int }; @entrypoint litproj2(): int { return { a: { b: 1 } }.a.b; } }" $ \contract ->
        case contract of
          Contract _ _
            [ MethodDecl _ "litproj2" [] TInt
                (SequenceStmt
                  [ReturnStmt
                    (FieldAccess _
                      (FieldAccess _
                        (Record _ [("a", Record _ [("b", CInt _ 1)])])
                        "a")
                      "b")])]
            -> return ()
          _ -> assertFailure $ "Expected chained projection on record literal, got: " ++ show contract

  , testCase "Field access on record literal" $
      parseSuccess "contract Test { storage: { x: int }; @entrypoint litproj(): int { return { a: 1, b: true }.a; } }" $ \contract ->
        case contract of
          Contract _ _
            [ MethodDecl _ "litproj" [] TInt
                (SequenceStmt [ReturnStmt (FieldAccess _ (Record _ [("a", CInt _ 1), ("b", CBool _ True)]) "a")])
            ] ->
              return ()
          _ -> assertFailure $ "Expected projection on record literal, got: " ++ show contract
  ]

statementTests :: TestTree
statementTests = testGroup "Statement Parsing"
  [ testCase "Return statement" $
      parseSuccess "contract Test { storage: { x: int }; @entrypoint test(): int { return 42; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt [ReturnStmt (CInt _ 42)])] ->
            return ()
          _ -> assertFailure $ "Expected return statement, got: " ++ show contract

  , testCase "Assignment statement" $
      parseSuccess "contract Test { storage: { x: int }; @entrypoint test(): int { x = 10; return x; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt [AssignmentStmt (LVar "x") (CInt _ 10), ReturnStmt (Var _ "x")])] ->
            return ()
          _ -> assertFailure "Expected assignment and return statements"

  , testCase "Multiple statements in block" $
      parseSuccess "contract Test { storage: { x: int }; @entrypoint test(): int { x = 1; x = 2; return x; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt stmts)] ->
            assertEqual "Should have 3 statements" 3 (length stmts)
          _ -> assertFailure "Unexpected statement structure"

  , testCase "Assignment with expression" $
      parseSuccess "contract Test { storage: { x: int }; @entrypoint test(): int { x = 1 + 2; return x; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt [AssignmentStmt (LVar "x") (Add _ (CInt _ 1) (CInt _ 2)), ReturnStmt (Var _ "x")])] ->
            return ()
          _ -> assertFailure "Expected assignment with expression"

  , testCase "If statement with else" $
      parseSuccess "contract Test { storage: { x: int }; @entrypoint f(): int { if (true) { return 1; } else { return 2; } } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ "f" [] TInt (SequenceStmt [IfStmt (CBool _ True) (SequenceStmt [ReturnStmt (CInt _ 1)]) (Just (SequenceStmt [ReturnStmt (CInt _ 2)]))])] ->
            return ()
          _ -> assertFailure $ "Expected if/else, got: " ++ show contract

  , testCase "While statement" $
      parseSuccess "contract Test { storage: { x: int }; @entrypoint loop(): int { while (false) { x = 1; } return x; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ "loop" [] TInt (SequenceStmt [WhileStmt (CBool _ False) (SequenceStmt [AssignmentStmt (LVar "x") (CInt _ 1)]) , ReturnStmt (Var _ "x")])] ->
            return ()
          _ -> assertFailure $ "Expected while statement, got: " ++ show contract

  , testCase "Field assignment statement (x.a = ...)" $
      parseSuccess "contract Test { storage: { x: { a: int } }; @entrypoint fa(): int { x.a = 3; return x.a; } }" $ \contract ->
        case contract of
          Contract _ _
            [MethodDecl _ "fa" [] TInt
              (SequenceStmt
                [ AssignmentStmt (LField (LVar "x") "a") (CInt _ 3)
                , ReturnStmt (FieldAccess _ (Var _ "x") "a")
                ])] ->
              return ()
          _ -> assertFailure $ "Expected x.a assignment, got: " ++ show contract

  , testCase "Field assignment statement (x.a.b = ...)" $
      parseSuccess "contract Test { storage: { x: { a: { b: int } } }; @entrypoint fab(): int { x.a.b = 3; return x.a.b; } }" $ \contract ->
        case contract of
          Contract _ _
            [MethodDecl _ "fab" [] TInt
              (SequenceStmt
                [ AssignmentStmt
                    (LField (LField (LVar "x") "a") "b")
                    (CInt _ 3)
                , ReturnStmt
                    (FieldAccess _ (FieldAccess _ (Var _ "x") "a") "b")
                ])] ->
              return ()
          _ -> assertFailure $ "Expected x.a.b assignment, got: " ++ show contract

  , testCase "Storage expression read (storage.x)" $
      parseSuccess "contract Test { storage: { x: int }; @entrypoint sr(): int { return storage.x; } }" $ \contract ->
        case contract of
          Contract _ _
            [ MethodDecl _ "sr" [] TInt
                (SequenceStmt
                  [ReturnStmt (FieldAccess _ (StorageExpr _) "x")])
            ] ->
              return ()
          _ -> assertFailure $ "Expected storage read, got: " ++ show contract

  , testCase "Storage expression write (storage.x = ...)" $
      parseSuccess "contract Test { storage: { x: int }; @entrypoint sw(): int { storage.x = 10; return storage.x; } }" $ \contract ->
        case contract of
          Contract _ _
            [ MethodDecl _ "sw" [] TInt
                (SequenceStmt
                  [ AssignmentStmt (LField LStorage "x") (CInt _ 10)
                  , ReturnStmt (FieldAccess _ (StorageExpr _) "x")
                  ])
            ] ->
              return ()
          _ -> assertFailure $ "Expected storage write, got: " ++ show contract

  , testCase "Var declaration + assignment to local var" $
      parseSuccess "contract Test { storage: { x: int }; @entrypoint v(): int { var y: int = 10; y = 11; return y; } }" $ \contract ->
        case contract of
          Contract _ _
            [ MethodDecl _ "v" [] TInt
                (SequenceStmt
                  [ VarDeclStmt "y" TInt (CInt _ 10)
                  , AssignmentStmt (LVar "y") (CInt _ 11)
                  , ReturnStmt (Var _ "y")
                  ])
            ] ->
              return ()
          _ -> assertFailure $ "Expected var decl + assignment, got: " ++ show contract

  , testCase "Val declaration + returning local val" $
      parseSuccess "contract Test { storage: { x: int }; @entrypoint c(): int { val y: int = 10; return y; } }" $ \contract ->
        case contract of
          Contract _ _
            [ MethodDecl _ "c" [] TInt
                (SequenceStmt
                  [ ValDeclStmt "y" TInt (CInt _ 10)
                  , ReturnStmt (Var _ "y")
                  ])
            ] ->
              return ()
          _ -> assertFailure $ "Expected val decl, got: " ++ show contract

  , testCase "Field assignment to local record (x.a = ... but local var)" $
      parseSuccess "contract Test { storage: { x: { a: int } }; @entrypoint fa2(): int { var t: { a: int } = x; t.a = 7; return t.a; } }" $ \contract ->
        case contract of
          Contract _ _
            [ MethodDecl _ "fa2" [] TInt
                (SequenceStmt
                  [ VarDeclStmt "t" (TRecord [("a", TInt)]) (Var _ "x")
                  , AssignmentStmt (LField (LVar "t") "a") (CInt _ 7)
                  , ReturnStmt (FieldAccess _ (Var _ "t") "a")
                  ])
            ] ->
              return ()
          _ -> assertFailure $ "Expected local record field assignment, got: " ++ show contract
  ]

typeCheckTests :: TestTree
typeCheckTests =
  testGroup
    "Type checker"
    [ testCase "Minimal well-typed contract" $
        typeCheckSuccess
          "contract C { storage: { x: int }; @originate init(): int { storage.x = 0; return 0; } }"
    , testCase "Return type mismatch" $
        typeCheckFailure
          "contract C { storage: { x: int }; @originate init(): int { return true; } }"
    , testCase "Return type mismatch names the expected and inferred types" $
        typeCheckFailureWith "expected int, inferred bool"
          "contract C { storage: { x: int }; @originate init(): int { return true; } }"
    , testCase "Arithmetic requires int" $
        typeCheckFailure
          "contract C { storage: { x: int }; @originate init(): int { return 1 + true; } }"
    , testCase "Cannot assign to val" $
        typeCheckFailure
          "contract C { storage: { x: int }; @originate init(): int { val v: int = 1; v = 2; return 0; } }"
    , testCase "Equality requires same types" $
        typeCheckFailure
          "contract C { storage: { x: int }; @originate init(): bool { return 1 == true; } }"
    , testCase "If condition must be bool" $
        typeCheckFailure
          "contract C { storage: { x: int }; @originate init(): int { if (1) { return 0; } else { return 1; } } }"
    , testCase "Storage field assignment matches storage type" $
        typeCheckSuccess
          "contract C { storage: { n: int }; @originate init(): unit { storage.n = 3; return (); } }"
    , testCase "Unknown storage field" $
        typeCheckFailure
          "contract C { storage: { n: int }; @originate init(): unit { storage.missing = 1; return (); } }"
    , testCase "Persisted storage decodes against contract storage type" $
        parseSuccess
          "contract C { storage: { n: int, b: bool }; @originate init(): unit { return (); } }"
          $ \c ->
            case contractInstanceFromStorageValue c (object ["n" .= (1 :: Int), "b" .= True]) of
              Left err -> assertFailure err
              Right (ContractInstance _ st) -> case st of
                Record _ [("n", CInt _ 1), ("b", CBool _ True)] -> return ()
                _ -> assertFailure $ "unexpected storage expr: " ++ show st
    ]

-- Variants and lists: types of values (N3: equality, printing and well-formedness)
variantAndListValueTests :: TestTree
variantAndListValueTests = testGroup "Type checker: variant and list values"
  [ testGroup "Variant types: equality"
      [ testCase "Two identical variants are the same type" $
          typeCheckSuccess $ withMethod "a: variant { A | B }" "unit" "val b: variant { A | B } = a; return ();"
      , testCase "Equality looks inside payloads" $
          typeCheckSuccess $
            withMethod "a: variant { Ok(int) | Err }" "unit" "val b: variant { Ok(int) | Err } = a; return ();"
      , testCase "Records still work next to variants" $
          typeCheckSuccess $
            withMethod "a: variant { A | B }" "unit" "val c: { n: int } = { n: 1 }; return ();"
      , testCase "The order of the tags is part of the type" $
          typeCheckFailureWith "expected variant { B | A }, inferred variant { A | B }" $
            withMethod "a: variant { A | B }" "unit" "val b: variant { B | A } = a; return ();"
      , testCase "Payload types must match" $
          typeCheckFailureWith "expected variant { Ok(bool) | Err }, inferred variant { Ok(int) | Err }" $
            withMethod "a: variant { Ok(int) | Err }" "unit" "val b: variant { Ok(bool) | Err } = a; return ();"
      , testCase "A variant is not a list" $
          typeCheckFailure $
            withMethod "a: variant { A | B }" "unit" "val b: list<int> = a; return ();"
      ]

  , testGroup "Variant types: printing"
      [ testCase "A tag with payload is written with parentheses, a tag without is bare" $
          typeCheckFailureWith "expected variant { Ok(int) | Err }, inferred list<int>" $
            withMethod "q: list<int>" "unit" "val x: variant { Ok(int) | Err } = q; return ();"
      , testCase "Nested variants and records are printed in full" $
          typeCheckFailureWith "expected variant { Wrap({a: int, b: bool}) | N }, inferred int" $
            withMethod "" "unit" "val x: variant { Wrap({ a: int, b: bool }) | N } = 1; return ();"
      ]

  , testGroup "Conformance (expectType)"
      [ testCase "A list of another element type does not fit" $
          typeCheckFailureWith "expected list<bool>, inferred list<int>" $
            withMethod "q: list<int>" "unit" "val b: list<bool> = q; return ();"
      , testCase "The element type is compared at any depth" $
          typeCheckFailureWith "expected list<list<bool>>, inferred list<list<int>>" $
            withMethod "q: list<list<int>>" "unit" "val b: list<list<bool>> = q; return ();"
      , testCase "A list of the same type still fits" $
          typeCheckSuccess $ withMethod "q: list<int>" "unit" "val b: list<int> = q; return ();"
      , testCase "A record fits when every field fits, in the same order" $
          typeCheckSuccess $
            withMethod "r: { a: int, b: list<bool> }" "unit" "val s: { a: int, b: list<bool> } = r; return ();"
      , testCase "A record with another field type does not fit" $
          typeCheckFailureWith "expected {a: bool}, inferred {a: int}" $
            withMethod "r: { a: int }" "unit" "val s: { a: bool } = r; return ();"
      , testCase "A record with its fields in another order does not fit" $
          typeCheckFailure $
            withMethod "r: { a: int, b: int }" "unit" "val s: { b: int, a: int } = r; return ();"
      , testCase "A record with fewer fields does not fit" $
          typeCheckFailure $
            withMethod "r: { a: int, b: int }" "unit" "val s: { a: int } = r; return ();"
      , testCase "A variant with fewer tags does not fit one with more" $
          typeCheckFailureWith "expected variant { A | B | C }, inferred variant { A | B }" $
            withMethod "a: variant { A | B }" "unit" "val b: variant { A | B | C } = a; return ();"
      , testCase "A variant with more tags does not fit one with fewer" $
          typeCheckFailureWith "expected variant { A | B }, inferred variant { A | B | C }" $
            withMethod "a: variant { A | B | C }" "unit" "val b: variant { A | B } = a; return ();"
      , testCase "The tags must keep their relative order" $
          typeCheckFailure $
            withMethod "a: variant { B | A }" "unit" "val b: variant { A | B | C } = a; return ();"
      , testCase "The payload of a tag must fit too" $
          typeCheckFailure $
            withMethod "a: variant { A(int) | B }" "unit" "val b: variant { A(bool) | B | C } = a; return ();"
      , testCase "A list of narrower variants does not fit a list of wider ones" $
          typeCheckFailureWith "expected list<variant { A | B | C }>, inferred list<variant { A | B }>" $
            withMethod "q: list<variant { A | B }>" "unit" "val b: list<variant { A | B | C }> = q; return ();"
      , testCase "A record holding a narrower variant does not fit a wider one" $
          typeCheckFailureWith "expected {s: variant { A | B | C }}, inferred {s: variant { A | B }}" $
            withMethod "r: { s: variant { A | B } }" "unit" "val t: { s: variant { A | B | C } } = r; return ();"
      , testCase "Every use of a declared type goes through the same rule: return" $
          typeCheckFailureWith "return value has wrong type: expected list<bool>, inferred list<int>" $
            withMethod "q: list<int>" "list<bool>" "return q;"
      , testCase "Every use of a declared type goes through the same rule: assignment" $
          typeCheckFailureWith "assignment has wrong type" $
            withMethod "q: list<int>, p: list<bool>" "unit" "var b: list<bool> = p; b = q; return ();"
      ]

  , testGroup "Constructors #Tag(e)"
      [ testCase "A constructor with payload fits the variant that has the tag" $
          typeCheckSuccess $ withMethod "" "unit" "val r: variant { Ok(int) | Err } = #Ok(1); return ();"
      , testCase "A constructor without payload fits too" $
          typeCheckSuccess $ withMethod "" "unit" "val r: variant { Ok(int) | Err } = #Err; return ();"
      , testCase "#Err() is the same as #Err" $
          typeCheckSuccess $ withMethod "" "unit" "val r: variant { Ok(int) | Err } = #Err(); return ();"
      , testCase "The same constructor fits two variants that share the tag" $
          typeCheckSuccess $
            withMethod "" "unit"
              "val a: variant { Ok(int) | Err } = #Ok(1); val b: variant { Ok(int) | Pending } = #Ok(2); return ();"
      , testCase "A nested constructor" $
          typeCheckSuccess $
            withMethod "" "unit" "val o: variant { Wrap(variant { A | B }) | N } = #Wrap(#A); return ();"
      , testCase "The payload is any expression" $
          typeCheckSuccess $
            withMethod "n: int" "unit" "val r: variant { Ok(int) | Err } = #Ok(n * 2 + 1); return ();"
      , testCase "A constructor in a record literal" $
          typeCheckSuccess $
            withMethod "" "unit" "val r: { s: variant { A | B } } = { s: #A }; return ();"
      , testCase "A constructor as a return value" $
          typeCheckSuccess $ withMethod "" "variant { Some(int) | None }" "return #None;"
      , testCase "A constructor as an argument of a private method" $
          typeCheckSuccess $
            "contract C { storage: { x: int }; g(v: variant { Some(int) | None }): unit { return (); } "
              ++ "@entrypoint f(): unit { return g(#Some(1)); } }"
      , testCase "A constructor assigned to the storage" $
          typeCheckSuccess $
            "contract C { storage: { v: variant { Some(int) | None } }; "
              ++ "@originate init(): unit { storage.v = #None; return (); } }"
      , testCase "The tag is not in the variant" $
          typeCheckFailureWith "initializer of val `o` uses tag `Other`, which is not part of variant { Some(int) | None }" $
            withMethod "" "unit" "val o: variant { Some(int) | None } = #Other(1); return ();"
      , testCase "The payload has the wrong type" $
          typeCheckFailureWith "payload of `#Some` has wrong type: expected int, inferred bool" $
            withMethod "" "unit" "val x: variant { Some(int) | None } = #Some(true); return ();"
      , testCase "The payload is missing" $
          typeCheckFailureWith "payload of `#Some` has wrong type: expected int, inferred unit" $
            withMethod "" "unit" "val x: variant { Some(int) | None } = #Some; return ();"
      , testCase "A payload where none is expected" $
          typeCheckFailureWith "payload of `#None` has wrong type: expected unit, inferred int" $
            withMethod "" "unit" "val x: variant { Some(int) | None } = #None(1); return ();"
      , testCase "A constructor where an int is expected" $
          typeCheckFailureWith "return value has wrong type: expected int, found the constructor `#A`" $
            withMethod "" "int" "return #A;"
      , testCase "A wrong tag in a nested constructor" $
          typeCheckFailure $
            withMethod "" "unit" "val o: variant { Wrap(variant { A | B }) | N } = #Wrap(#C); return ();"
      , testCase "A wrong tag as an argument names the argument" $
          typeCheckFailureWith "argument to `g` uses tag `Other`" $
            "contract C { storage: { x: int }; g(v: variant { Some(int) | None }): unit { return (); } "
              ++ "@entrypoint f(): unit { return g(#Other); } }"
      , testCase "A wrong constructor assigned to the storage" $
          typeCheckFailureWith "assignment uses tag `Ok`" $
            "contract C { storage: { v: variant { Some(int) | None } }; "
              ++ "@originate init(): unit { storage.v = #Ok(1); return (); } }"
      , testCase "The tags keep their order: a constructor does not reorder them" $
          typeCheckFailure $
            withMethod "a: variant { B | A }" "unit" "val b: variant { A | B } = a; return ();"
      ]

  , testGroup "List literal types"
      [ testCase "A literal fits the list type" $
          typeCheckSuccess $ withMethod "" "unit" "val xs: list<int> = [1, 2, 3]; return ();"
      , testCase "One element" $
          typeCheckSuccess $ withMethod "" "unit" "val xs: list<int> = [1]; return ();"
      , testCase "The empty list fits any list type" $
          typeCheckSuccess $ withMethod "" "unit" "val e: list<int> = []; return ();"
      , testCase "The empty list fits a list of lists, and so does a literal with [] inside" $
          typeCheckSuccess $ withMethod "" "unit" "val n: list<list<int>> = [[1], []]; return ();"
      , testCase "The empty list assigned to the storage" $
          typeCheckSuccess $
            "contract C { storage: { xs: list<int> }; @originate init(): unit { storage.xs = []; return (); } }"
      , testCase "The empty list inside a record literal" $
          typeCheckSuccess $
            "contract C { storage: { r: { a: list<int>, n: int } }; "
              ++ "@originate init(): unit { storage.r = { a: [], n: 1 }; return (); } }"
      , testCase "The empty list as the payload of a constructor" $
          typeCheckSuccess $
            withMethod "" "unit" "val o: variant { Some(list<int>) | None } = #Some([]); return ();"
      , testCase "The empty list as an argument and as a return value" $
          typeCheckSuccess $
            "contract C { storage: { x: int }; g(xs: list<int>): list<int> { return []; } "
              ++ "@entrypoint f(): list<int> { return g([]); } }"
      , testCase "Elements are arbitrary expressions" $
          typeCheckSuccess $
            withMethod "n: int" "unit" "val xs: list<int> = [n, n + 1, n * 2]; return ();"
      , testCase "Constructors of the same tag in a list" $
          typeCheckSuccess $
            withMethod "" "unit" "val xs: list<variant { Ok(int) | Err }> = [#Ok(1), #Ok(2)]; return ();"
      , testCase "A list of lists with the same type" $
          typeCheckSuccess $ withMethod "" "unit" "val n: list<list<int>> = [[1, 2], [3]]; return ();"
      , testCase "The element type does not match the annotation" $
          typeCheckFailureWith "element 1 of the list literal has wrong type: expected bool, inferred int" $
            withMethod "" "unit" "val b: list<bool> = [1]; return ();"
      , testCase "Mixed element types name the position" $
          typeCheckFailureWith "element 2 of the list literal has wrong type: expected int, inferred bool" $
            withMethod "" "unit" "val y: list<int> = [1, true]; return ();"
      , testCase "An error in a later position names that position" $
          typeCheckFailureWith "element 3 of the list literal has wrong type: expected int, inferred bool" $
            withMethod "" "unit" "val y: list<int> = [1, 2, true]; return ();"
      , testCase "A list where a non-list is expected" $
          typeCheckFailureWith "expected int, found the empty list `[]`" $
            withMethod "" "unit" "val n: int = []; return ();"
      , testCase "Different constructors of the declared variant mix in a list" $
          typeCheckSuccess $
            withMethod "" "unit" "val xs: list<variant { A | B }> = [#A, #B]; return ();"
      , testCase "Under a declared type, [] may come before a list" $
          typeCheckSuccess $
            withMethod "" "unit" "val xs: list<list<int>> = [[], [1]]; return ();"
      ]

  , testGroup "Declared type (checkExpr)"
      [ testCase "[] inside a record element takes the field type, in any position" $
          typeCheckSuccess $
            "contract C { storage: { r: list<{ a: list<int> }> }; "
              ++ "@entrypoint f(): unit { storage.r = [{ a: [] }, { a: [1] }]; return (); } }"
      , testCase "[] as a payload takes the payload type from the storage field" $
          typeCheckSuccess $
            "contract C { storage: { r: variant { Some(list<int>) | None } }; "
              ++ "@entrypoint f(): unit { storage.r = #Some([]); return (); } }"
      , testCase "A declared empty list is a valid comprehension source" $
          typeCheckSuccess $
            "contract C { storage: { r: list<int> }; "
              ++ "@entrypoint f(): unit { val e: list<int> = []; storage.r = [x + 1 for x in e]; return (); } }"
      , testCase "[] with no declared type is an error" $
          typeCheckFailureWith "Cannot infer the element type of `[]`" $
            "contract C { storage: { r: bool }; "
              ++ "@entrypoint f(): unit { storage.r = [] == []; return (); } }"
      , testCase "A record checked against a declared type rejects a repeated field" $
          typeCheckFailureWith "Duplicate field `x` in record literal" $
            withMethod "" "unit" "val q: { x: int } = { x: 1, x: 2 }; return ();"
      , testCase "The typed tree: [] is annotated with the declared list type" $
          firstValInitType "val e: list<int> = []; return ();" @?= Right (TList TInt)
      ]

  , testGroup "Full variant types (no partial types)"
      [ testCase "The typed tree: a constructor is annotated with the whole declared variant" $
          firstValInitType "val v: variant { Ok(int) | Err } = #Ok(1); return ();"
            @?= Right (TVariant [("Ok", TInt), ("Err", TUnit)])
      , testCase "The LLTZ type of a constructor is an or with every branch" $
          fmap translateType (firstValInitType "val v: variant { Ok(int) | Err } = #Ok(1); return ();")
            @?= Right
              ( L.TOr
                  (L.RowNode [L.RowLeaf (Just (L.Label "Ok")) L.TInt, L.RowLeaf (Just (L.Label "Err")) L.TUnit])
              )
      , testCase "A list of narrower variants is not assignable to a list of wider ones" $
          typeCheckFailureWith "assignment has wrong type: expected list<variant { A | B }>, inferred list<variant { A }>" $
            "contract C { storage: { r: list<variant { A | B }> }; "
              ++ "@entrypoint f(): unit { val x: list<variant { A }> = [#A]; storage.r = x; return (); } }"
      , testCase "A variant on the left of == is rejected before the right side is looked at" $
          typeCheckFailureWith "variants are not comparable" $
            "contract C { storage: { v: variant { A | B } }; "
              ++ "@entrypoint f(): bool { return storage.v == #B; } }"
      , testCase "A constructor with no declared type is an error" $
          typeCheckFailureWith "Cannot infer the variant type of `#A`" $
            withMethod "" "bool" "return #A == #B;"
      ]

  , testGroup "Equality (== and !=)"
      [ testCase "Ints" $
          typeCheckSuccess $ withMethod "" "bool" "return 1 == 1;"
      , testCase "!= on ints" $
          typeCheckSuccess $ withMethod "" "bool" "return 1 != 2;"
      , testCase "Bools" $
          typeCheckSuccess $ withMethod "n: int" "bool" "return (n > 0) == true;"
      , testCase "Unit" $
          typeCheckSuccess $ withMethod "" "bool" "return () == ();"
      , testCase "Records of basic types" $
          typeCheckSuccess $ withMethod "" "bool" "return { a: 1 } == { a: 2 };"
      , testCase "Records with several fields and !=" $
          typeCheckSuccess $ withMethod "" "bool" "return { a: 1, b: true } != { a: 2, b: false };"
      , testCase "Nested records" $
          typeCheckSuccess $ withMethod "" "bool" "return { r: { a: 1 } } == { r: { a: 2 } };"
      , testCase "The result is a bool and can be combined" $
          typeCheckSuccess $ withMethod "n: int" "bool" "return n == 1 && n != 2;"
      , testCase "Two different basic types are still rejected" $
          typeCheckFailureWith "Equality requires operands of the same type (got int and bool)" $
            withMethod "" "bool" "return 1 == true;"
      , testCase "Two records of different types are still rejected" $
          typeCheckFailureWith "Equality requires operands of the same type" $
            withMethod "" "bool" "return { a: 1 } == { a: true };"
      , testCase "Lists are not comparable" $
          typeCheckFailureWith "Cannot compare values of type list<int> with ==; lists and variants are not comparable" $
            withMethod "q: list<int>" "bool" "return q == q;"
      , testCase "!= on lists is refused too" $
          typeCheckFailureWith "Cannot compare values of type list<int>" $
            withMethod "q: list<int>" "bool" "return q != q;"
      , testCase "A list literal is not comparable" $
          typeCheckFailureWith "Cannot compare values of type list<int>" $
            withMethod "" "bool" "return [1] == [1];"
      , testCase "The empty list is not comparable either" $
          typeCheckFailureWith "Cannot infer the element type of `[]`" $
            withMethod "q: list<int>" "bool" "return [] == q;"
      , testCase "A list on the right side is refused" $
          typeCheckFailureWith "Cannot compare values of type list<int>" $
            withMethod "q: list<int>" "bool" "return 1 == q;"
      , testCase "Variants are not comparable: use match" $
          typeCheckFailureWith "Cannot compare values of type variant { Some(int) | None } with ==; lists and variants are not comparable (use match for variants)" $
            withMethod "p: variant { Some(int) | None }" "bool" "return p == p;"
      , testCase "!= on variants is refused too" $
          typeCheckFailureWith "variants are not comparable" $
            withMethod "p: variant { A | B }" "bool" "return p != p;"
      , testCase "A constructor on each side: each side has a type, but a variant is not comparable" $
          typeCheckFailureWith "Cannot infer the variant type of `#Ok`" $
            withMethod "" "bool" "return #Ok(1) == #Ok(1);"
      , testCase "A variable against a constructor says variants are not comparable" $
          typeCheckFailureWith "variants are not comparable" $
            withMethod "p: variant { Some(int) | None }" "bool" "return p == #None;"
      , testCase "A record that holds a list is not comparable" $
          typeCheckFailureWith "Cannot compare values of type {xs: list<int>}" $
            withMethod "r: { xs: list<int> }" "bool" "return r == r;"
      , testCase "A record that holds a variant is not comparable" $
          typeCheckFailureWith "Cannot compare values of type {s: variant { A | B }}" $
            withMethod "r: { s: variant { A | B } }" "bool" "return r == r;"
      ]

  , testGroup "Well-formedness"
      [ testCase "A repeated tag in a local is rejected" $
          typeCheckFailureWith "duplicate tag `A` in variant { A | A }" $
            withMethod "a: variant { A | B }" "unit" "val x: variant { A | A } = a; return ();"
      , testCase "The message says where the type was written" $
          typeCheckFailureWith "Local `x` has an ill-formed type" $
            withMethod "a: variant { A | B }" "unit" "var x: variant { A | A } = a; return ();"
      , testCase "A repeated tag in a parameter is rejected" $
          typeCheckFailureWith "Parameter `a` has an ill-formed type: duplicate tag `A`" $
            withMethod "a: variant { A | A }" "unit" "return ();"
      , testCase "A repeated tag in the return type is rejected" $
          typeCheckFailureWith "Return type of method `f` has an ill-formed type" $
            withMethod "a: variant { A | B }" "variant { A | A }" "return a;"
      , testCase "A repeated tag in a storage field is rejected, at any depth" $
          typeCheckFailureWith "Storage field `xs` has an ill-formed type: duplicate tag `A`" $
            "contract C { storage: { xs: list<{ v: variant { A | A } }> }; @originate init(): unit { return (); } }"
      , testCase "A repeated field in a record is rejected too" $
          typeCheckFailureWith "duplicate field `a` in {a: int, a: bool}" $
            withMethod "" "unit" "val r: { a: int, a: bool } = { a: 1, a: true }; return ();"
      , testCase "A well-formed nested type is accepted" $
          typeCheckSuccess $
            "contract C { storage: { xs: list<{ v: variant { A | B } }> }; @originate init(): unit { storage.xs = []; return (); } }"
      ]
  ]

-- Variants: the type rules of `match` (N8)
matchTypeTests :: TestTree
matchTypeTests = testGroup "Type checker: match"
  [ testGroup "Accepted"
      [ testCase "A case for every tag, with and without a binder" $
          typeCheckSuccess $
            withMethod "v: variant { A(int) | B }" "int"
              "match (v) { A(n) => { return n; } B => { return 0; } } return 0;"
      , testCase "A wildcard covers the tags that are not named" $
          typeCheckSuccess $
            withMethod "v: variant { A(int) | B | C }" "int"
              "match (v) { A(n) => { return n; } _ => { return 0; } } return 0;"
      , testCase "A wildcard alone is exhaustive" $
          typeCheckSuccess $
            withMethod "v: variant { A | B }" "int" "match (v) { _ => { return 1; } } return 0;"
      , testCase "The cases may come in any order" $
          typeCheckSuccess $
            withMethod "v: variant { A | B }" "int" "match (v) { B => { return 2; } A => { return 1; } } return 0;"
      , testCase "The payload keeps its type: a record payload can be read by field" $
          typeCheckSuccess $
            withMethod "v: variant { Rect({ w: int, h: int }) | Empty }" "int"
              "match (v) { Rect(d) => { return d.w * d.h; } Empty => { return 0; } } return 0;"
      , testCase "The binder has the type of the payload" $
          typeCheckSuccess $
            withMethod "v: variant { A(int) | B }" "int"
              "match (v) { A(n) => { val m: int = n + 1; return m; } B => { return 0; } } return 0;"
      , testCase "A tag without payload may still be given a name: it has type unit" $
          typeCheckSuccess $
            withMethod "v: variant { A | B }" "unit"
              "match (v) { A(u) => { val w: unit = u; } B => { return (); } } return ();"
      , testCase "The binder shadows a parameter only inside the case" $
          typeCheckSuccess $
            withMethod "n: bool, v: variant { A(int) | B }" "bool"
              "match (v) { A(n) => { val k: int = n; } B => { return true; } } val b: bool = n; return b;"
      , testCase "The scrutinee may be a storage field, as in samples/Variants.smartts" $
          typeCheckSuccess $
            "contract C { storage: { s: variant { A(int) | B } }; @originate init(): unit { storage.s = #B; return (); } "
              ++ "@entrypoint f(): int { match (storage.s) { A(n) => { return n; } B => { return 0; } } return 0; } }"
      , testCase "A constructor as scrutinee needs a declared type" $
          typeCheckFailureWith "Cannot infer the variant type of `#A`" $
            withMethod "" "int" "match (#A(1)) { A(n) => { return n; } } return 0;"
      , testCase "A case after the wildcard is accepted: it never runs, but it is not a type error" $
          typeCheckSuccess $
            withMethod "v: variant { A | B }" "int" "match (v) { _ => { return 1; } A => { return 2; } } return 0;"
      , testCase "The typed tree annotates the scrutinee with the whole variant type" $
          case parseContractFromString (withMethod "v: variant { A(int) | B }" "int" "match (v) { A(n) => { return n; } B => { return 0; } } return 0;") of
            Left err -> assertFailure (show err)
            Right c -> case typeCheckContract c of
              Left err -> assertFailure err
              Right (Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt (MatchStmt scrutinee [MatchCase _ (SequenceStmt [ReturnStmt n]), _] : _))]) -> do
                exprAnn scrutinee @?= TVariant [("A", TInt), ("B", TUnit)]
                exprAnn n @?= TInt
              Right other -> assertFailure ("unexpected typed tree: " ++ show other)
      ]

  , testGroup "Rejected"
      [ testCase "A tag that is not handled" $
          typeCheckFailureWith "match is not exhaustive: missing `B`; add those cases or a `_` case." $
            withMethod "v: variant { A | B }" "int" "match (v) { A => { return 1; } } return 0;"
      , testCase "Every missing tag is listed, in the order of the type" $
          typeCheckFailureWith "missing `B`, `C`" $
            withMethod "v: variant { A | B | C }" "int" "match (v) { A => { return 1; } } return 0;"
      , testCase "A match with no cases misses every tag" $
          typeCheckFailureWith "missing `A`" $
            withMethod "v: variant { A }" "int" "match (v) { } return 0;"
      , testCase "A tag handled twice" $
          typeCheckFailureWith "Tag `A` is handled more than once in this match." $
            withMethod "v: variant { A | B }" "int" "match (v) { A => { return 1; } A => { return 2; } B => { return 3; } } return 0;"
      , testCase "A tag handled twice is an error even with a wildcard" $
          typeCheckFailureWith "Tag `A` is handled more than once in this match." $
            withMethod "v: variant { A | B }" "int" "match (v) { A => { return 1; } A => { return 2; } _ => { return 3; } } return 0;"
      , testCase "A tag that is not in the variant" $
          typeCheckFailureWith "Tag `Z` is not part of variant { A | B }." $
            withMethod "v: variant { A | B }" "int" "match (v) { A => { return 1; } Z => { return 2; } _ => { return 3; } } return 0;"
      , testCase "The scrutinee must be a variant: int" $
          typeCheckFailureWith "match scrutinee must be a variant, but it has type int." $
            withMethod "n: int" "int" "match (n) { _ => { return 1; } } return 0;"
      , testCase "The scrutinee must be a variant: list" $
          typeCheckFailureWith "match scrutinee must be a variant, but it has type list<int>." $
            withMethod "q: list<int>" "int" "match (q) { _ => { return 1; } } return 0;"
      , testCase "The scrutinee is checked before the cases" $
          typeCheckFailureWith "Unknown variable `nope`" $
            withMethod "" "int" "match (nope) { _ => { return 1; } } return 0;"
      , testCase "The binder is not visible after the match" $
          typeCheckFailureWith "Unknown variable `n`" $
            withMethod "v: variant { A(int) | B }" "int"
              "match (v) { A(n) => { return n; } B => { return 0; } } return n;"
      , testCase "A binder from one case is not visible in the next" $
          typeCheckFailureWith "Unknown variable `n`" $
            withMethod "v: variant { A(int) | B }" "int"
              "match (v) { A(n) => { return n; } B => { return n; } } return 0;"
      , testCase "A local declared inside a case does not escape" $
          typeCheckFailureWith "Unknown variable `k`" $
            withMethod "v: variant { A(int) | B }" "int"
              "match (v) { A(n) => { val k: int = n; } B => { return 0; } } return k;"
      , testCase "The binder is immutable" $
          typeCheckFailureWith "Cannot assign to immutable val `n`" $
            withMethod "v: variant { A(int) | B }" "int"
              "match (v) { A(n) => { n = 2; } B => { return 0; } } return 0;"
      , testCase "The binder is typed with the payload, not with the whole variant" $
          typeCheckFailureWith "initializer of val `b` has wrong type: expected bool, inferred int" $
            withMethod "v: variant { A(int) | B }" "int"
              "match (v) { A(n) => { val b: bool = n; } B => { return 0; } } return 0;"
      , testCase "The body of a case is type checked" $
          typeCheckFailureWith "return value has wrong type: expected int, inferred bool" $
            withMethod "v: variant { A | B }" "int" "match (v) { A => { return true; } B => { return 0; } } return 0;"
      , testCase "The body of the wildcard case is type checked" $
          typeCheckFailureWith "return value has wrong type: expected int, inferred bool" $
            withMethod "v: variant { A | B }" "int" "match (v) { _ => { return true; } } return 0;"
      ]
  ]

-- Lists: the type rules of list comprehensions (N13)
comprehensionTypeTests :: TestTree
comprehensionTypeTests = testGroup "Type checker: list comprehension"
  [ testGroup "Accepted"
      [ testCase "One generator: the result is a list of the body type" $
          typeCheckSuccess $
            withMethod "q: list<int>" "unit" "val r: list<int> = [x * 2 for x in q]; return ();"
      , testCase "The element type comes from the body, not from the source" $
          typeCheckSuccess $
            withMethod "q: list<int>" "unit" "val r: list<bool> = [x > 0 for x in q]; return ();"
      , testCase "A guard filters and keeps the element type" $
          typeCheckSuccess $
            withMethod "q: list<int>" "unit" "val r: list<int> = [x for x in q if x > 0]; return ();"
      , testCase "Two generators: the second is checked with the first in scope" $
          typeCheckSuccess $
            withMethod "q: list<int>, p: list<int>" "unit" "val r: list<int> = [x + y for x in q for y in p]; return ();"
      , testCase "A later generator may iterate over an earlier name" $
          typeCheckSuccess $
            withMethod "qq: list<list<int>>" "unit" "val r: list<int> = [y for x in qq for y in x]; return ();"
      , testCase "Guards between generators see the names bound before them" $
          typeCheckSuccess $
            withMethod "q: list<int>" "unit" "val r: list<int> = [x + y for x in q if x > 0 for y in q if y > x]; return ();"
      , testCase "A comprehension inside a comprehension" $
          typeCheckSuccess $
            withMethod "q: list<int>" "unit" "val r: list<list<int>> = [[y for y in q] for x in q]; return ();"
      , testCase "The source may be a literal, a storage field or a call" $
          typeCheckSuccess $
            "contract C { storage: { xs: list<int> }; @originate init(): unit { storage.xs = []; return (); } "
              ++ "@private pick(): list<int> { return [1, 2]; } "
              ++ "@entrypoint f(): unit { val a: list<int> = [x for x in [1, 2, 3]]; "
              ++ "val b: list<int> = [x for x in storage.xs]; val c: list<int> = [x for x in pick()]; return (); } }"
      , testCase "The body may be a constructor: its partial type fits the declared variant" $
          typeCheckSuccess $
            withMethod "q: list<int>" "unit" "val r: list<variant { Ok(int) | Err }> = [#Ok(x) for x in q]; return ();"
      , testCase "An empty literal source needs a declared type" $
          typeCheckFailureWith "Cannot infer the element type of `[]`" $
            withMethod "" "unit" "val r: list<int> = [x + 1 for x in []]; return ();"
      , testCase "The generator name shadows a parameter only inside the comprehension" $
          typeCheckSuccess $
            withMethod "x: bool, q: list<int>" "bool" "val r: list<int> = [x + 1 for x in q]; val b: bool = x; return b;"
      , testCase "The result type can be returned" $
          typeCheckSuccess $
            withMethod "q: list<int>" "list<int>" "return [x for x in q];"
      , testCase "The typed tree: list of the body type, and the name with the element type" $
          case parseContractFromString (withMethod "q: list<int>" "list<bool>" "return [x > 0 for x in q];") of
            Left err -> assertFailure (show err)
            Right c -> case typeCheckContract c of
              Left err -> assertFailure err
              Right (Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt [ReturnStmt comp])]) ->
                case comp of
                  ListComp ty (Gt _ (Var xTy _) _) [CompGen "x" src] -> do
                    ty @?= TList TBool
                    xTy @?= TInt
                    exprAnn src @?= TList TInt
                  _ -> assertFailure ("unexpected typed comprehension: " ++ show comp)
              Right other -> assertFailure ("unexpected typed tree: " ++ show other)
      ]

  , testGroup "Rejected"
      [ testCase "The source of a generator must be a list: int" $
          typeCheckFailureWith "generator `for x in ...` needs a list, but the expression has type int." $
            withMethod "n: int" "unit" "val r: list<int> = [x for x in n]; return ();"
      , testCase "The source of a generator must be a list: variant" $
          typeCheckFailureWith "needs a list, but the expression has type variant { A | B }." $
            withMethod "v: variant { A | B }" "unit" "val r: list<int> = [1 for x in v]; return ();"
      , testCase "The guard must be bool" $
          typeCheckFailureWith "guard of the list comprehension has wrong type: expected bool, inferred int." $
            withMethod "q: list<int>" "unit" "val r: list<int> = [x for x in q if x + 1]; return ();"
      , testCase "The generator name is not visible after the comprehension" $
          typeCheckFailureWith "Unknown variable `x`" $
            withMethod "q: list<int>" "int" "val r: list<int> = [x for x in q]; return x;"
      , testCase "A generator does not see its own name in its source" $
          typeCheckFailureWith "Unknown variable `x`" $
            withMethod "q: list<int>" "unit" "val r: list<int> = [x for x in x]; return ();"
      , testCase "A clause does not see the generators that come after it" $
          typeCheckFailureWith "Unknown variable `y`" $
            withMethod "q: list<int>" "unit" "val r: list<int> = [x for x in q if y > 0 for y in q]; return ();"
      , testCase "A generator name may not repeat a local of the method" $
          typeCheckFailureWith "Duplicate local `x`" $
            withMethod "q: list<int>" "unit" "val x: int = 1; val r: list<int> = [x for x in q]; return ();"
      , testCase "Two generators may not use the same name" $
          typeCheckFailureWith "Duplicate local `x`" $
            withMethod "q: list<int>" "unit" "val r: list<int> = [x for x in q for x in q]; return ();"
      , testCase "The body is type checked" $
          typeCheckFailureWith "right operand of arithmetic operator has wrong type: expected int, inferred bool." $
            withMethod "q: list<int>" "unit" "val r: list<int> = [x + true for x in q]; return ();"
      , testCase "The body can only use known names" $
          typeCheckFailureWith "Unknown variable `z`" $
            withMethod "q: list<int>" "unit" "val r: list<int> = [z for x in q]; return ();"
      , testCase "The source is type checked" $
          typeCheckFailureWith "Unknown variable `nope`" $
            withMethod "" "unit" "val r: list<int> = [x for x in nope]; return ();"
      , testCase "A source literal with mixed elements is rejected" $
          typeCheckFailureWith "element 2 of the list literal has wrong type: expected int, inferred bool." $
            withMethod "" "unit" "val r: list<int> = [x for x in [1, true]]; return ();"
      , testCase "The result must fit the declared type" $
          typeCheckFailureWith "element of the list comprehension has wrong type: expected bool, inferred int." $
            withMethod "q: list<int>" "unit" "val r: list<bool> = [x for x in q]; return ();"
      , testCase "A constructor in the body must still fit the declared variant" $
          typeCheckFailureWith "element of the list comprehension uses tag `Ok`, which is not part of variant { Err }" $
            withMethod "q: list<int>" "unit" "val r: list<variant { Err }> = [#Ok(x) for x in q]; return ();"
      ]
  ]

errorTests :: TestTree
errorTests = testGroup "Error Cases"
  [ testCase "Missing contract keyword" $
      parseFailure "MyContract { storage: { x: int }; @originate init(): int { return 0; } }"

  , testCase "Missing storage declaration" $
      parseFailure "contract Test { @originate init(): int { return 0; } }"

  , testCase "Invalid storage syntax" $
      parseFailure "contract Test { storage x: int; @originate init(): int { return 0; } }"

  , testCase "Missing method decorator (defaults to Private)" $
      parseSuccess "contract Test { storage: { x: int }; init(): int { return 0; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl Private "init" [] TInt _] ->
            return ()
          _ -> assertFailure "Expected method without decorator to default to Private"

  , testCase "Missing return type" $
      parseFailure "contract Test { storage: { x: int }; @entrypoint test() { return 0; } }"

  , testCase "Missing semicolon after statement" $
      parseFailure "contract Test { storage: { x: int }; @entrypoint test(): int { return 0 } }"

  , testCase "Invalid expression syntax" $
      parseFailure "contract Test { storage: { x: int }; @entrypoint test(): int { return +; } }"
  ]

listTests :: TestTree
listTests = testGroup "List Parsing"
  [ testCase "List type: list<int>" $
      parseSuccess "contract T { storage: { xs: list<int> }; @originate init(): unit { return (); } }" $ \contract ->
        case contract of
          Contract _ [("xs", TList TInt)] _ -> return ()
          _ -> assertFailure "Expected storage field xs of type TList TInt"

  , testCase "List type: list<list<int>>" $
      parseSuccess "contract T { storage: { xs: list<list<int>>}; @originate init(): unit {return (); } }" $ \contract ->
        case contract of
          Contract _ [("xs", TList( TList TInt))] _ -> return ()
          _ -> assertFailure "Expected storage field xs of type TList (TList TInt)"

  , testCase "List literal: empty" $
      parseSuccess "contract T { storage: { x: int }; @entrypoint t(): unit { return []; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt [ReturnStmt (ListLit _ [])])] -> return ()
          _ -> assertFailure "Expected empty ListLit"
  
  , testCase "List literal: one element" $
      parseSuccess "contract T { storage: { x: int }; @entrypoint t(): unit { return [1]; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt [ReturnStmt (ListLit _ [CInt _ 1])])] -> return ()
          _ -> assertFailure "Expected ListLit with one element"

  , testCase "List literal: three elements" $
      parseSuccess "contract T { storage: { x: int }; @entrypoint t(): unit { return [1, 2, 3]; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt [ReturnStmt (ListLit _ [(CInt _ 1), (CInt _ 2), (CInt _ 3)])])] -> return ()
          _ -> assertFailure "Expected ListLit with three elements"

  , testCase "List comprehension: single generator" $
      parseSuccess "contract T { storage: { x: int }; @entrypoint t(): unit { return [x for x in xs]; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt [ReturnStmt (ListComp _ (Var _ "x") [CompGen "x" (Var _ "xs")])])] -> return ()
          _ -> assertFailure "Expected ListComp with one generator"

  , testCase "List comprehension: two generators" $
      parseSuccess "contract T { storage: { x: int }; @entrypoint t(): unit { return [x + y for x in xs for y in ys]; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt [ReturnStmt (ListComp _ (Add _ (Var _ "x") (Var _ "y")) [CompGen "x" (Var _ "xs"), CompGen "y" (Var _ "ys")])])] -> return ()
          _ -> assertFailure "Expected ListComp with two generators"

  , testCase "List comprehension: generator and guard" $
      parseSuccess "contract T { storage: { x: int }; @entrypoint t(): unit { return [x for x in xs if x > 0]; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt [ReturnStmt (ListComp _ (Var _ "x") [CompGen "x" (Var _ "xs"), CompGuard (Gt _ (Var _ "x") (CInt _ 0))])])] -> return ()
          _ -> assertFailure "Expected ListComp with a generator and a guard"

  , testCase "List comprehension: generator, guard, generator" $
      parseSuccess "contract T { storage: { x: int }; @entrypoint t(): unit { return [x for x in xs if x > 0 for y in ys]; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt [ReturnStmt (ListComp _ (Var _ "x") [CompGen "x" (Var _ "xs"), CompGuard (Gt _ (Var _ "x") (CInt _ 0)), CompGen "y" (Var _ "ys")])])] -> return ()
          _ -> assertFailure "Expected clauses in written order: generator, guard, generator"

  , testCase "List literal: nested lists" $
      parseSuccess "contract T { storage: { x: int }; @entrypoint t(): unit { return [[1, 2], [3]]; } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt [ReturnStmt (ListLit _ [ListLit _ [CInt _ 1, CInt _ 2], ListLit _ [CInt _ 3]])])] -> return ()
          _ -> assertFailure "Expected ListLit of two ListLits"

  , testCase "Cons and concat: + binds tighter than ::" $
      parsesReturn "1 + 2 :: xs" $ \e -> case e of
        Cons _ (Add _ (CInt _ 1) (CInt _ 2)) (Var _ "xs") -> return ()
        _ -> assertFailure ("unexpected tree: " ++ show e)

  , testCase "Cons and concat: :: groups to the right" $
      parsesReturn "a :: b :: c" $ \e -> case e of
        Cons _ (Var _ "a") (Cons _ (Var _ "b") (Var _ "c")) -> return ()
        _ -> assertFailure ("unexpected tree: " ++ show e)

  , testCase "Cons and concat: ++ groups to the right" $
      parsesReturn "a ++ b ++ c" $ \e -> case e of
        Concat _ (Var _ "a") (Concat _ (Var _ "b") (Var _ "c")) -> return ()
        _ -> assertFailure ("unexpected tree: " ++ show e)

  , testCase "Cons and concat: :: and ++ share a level" $
      parsesReturn "a :: b ++ c" $ \e -> case e of
        Cons _ (Var _ "a") (Concat _ (Var _ "b") (Var _ "c")) -> return ()
        _ -> assertFailure ("unexpected tree: " ++ show e)

  , testCase "Cons and concat: ++ binds tighter than ==" $
      parsesReturn "a ++ b == c" $ \e -> case e of
        Eq _ (Concat _ (Var _ "a") (Var _ "b")) (Var _ "c") -> return ()
        _ -> assertFailure ("unexpected tree: " ++ show e)

  , testCase "Cons and concat: without spaces, ++ is concat and + is add" $
      parsesReturn "a++b+c" $ \e -> case e of
        Concat _ (Var _ "a") (Add _ (Var _ "b") (Var _ "c")) -> return ()
        _ -> assertFailure ("unexpected tree: " ++ show e)

  , testCase "Comparisons do not chain" $
      parseFailure "contract T { storage: { x: int }; @entrypoint t(): bool { return 1 == 1 == true; } }"

  , testCase "List comprehension: guard before generator is rejected" $
      parseFailure "contract T { storage: { x: int }; @entrypoint t(): unit { return [x if x > 0 for x in xs]; } }"

  , testCase "List comprehension: generator without `in` is rejected" $
      parseFailure "contract T { storage: { x: int }; @entrypoint t(): unit { return [x for x xs]; } }"

  , testCase "Reserved words: `for` is not a valid variable name" $
      parseFailure "contract T { storage: { x: int }; @entrypoint t(): unit { val for: int = 1; return (); } }"

  , testCase "Reserved words: `in` is not a valid variable name" $
      parseFailure "contract T { storage: { x: int }; @entrypoint t(): unit { val in: int = 1; return (); } }"

  , testCase "Reserved words: names that only start with `for` or `in` stay valid" $
      parseSuccess "contract T { storage: { x: int }; @entrypoint t(): unit { val index: int = 1; val format: int = 2; return (); } }" $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt [ValDeclStmt "index" _ _, ValDeclStmt "format" _ _, _])] -> return ()
          _ -> assertFailure "Expected two val declarations named index and format"
  ]

variantParsingTests :: TestTree
variantParsingTests = testGroup "Variant Parsing"
  [ testCase "Variant type: tags with and without payload" $
      parseSuccess (withMethod "v: variant { A(int) | B }" "unit" "return ();") $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ [FormalParameter "v" (TVariant [("A", TInt), ("B", TUnit)])] _ _] -> return ()
          _ -> assertFailure "Expected parameter v of type TVariant [(A, TInt), (B, TUnit)]"

  , testCase "Variant type: no tags is rejected" $
      parseFailure (withMethod "v: variant { }" "unit" "return ();")

  , testCase "Constructor: payload expression" $
      parseSuccess (withMethod "" "unit" "return #A(1 + 2);") $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt [ReturnStmt (VariantCons _ "A" (Add _ (CInt _ 1) (CInt _ 2)))])] -> return ()
          _ -> assertFailure "Expected VariantCons A with an Add payload"

  , testCase "Constructor: #B and #B() carry a Unit payload" $
      mapM_
        (\src -> parseSuccess (withMethod "" "unit" src) $ \contract ->
          case contract of
            Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt [ReturnStmt (VariantCons _ "B" (Unit _))])] -> return ()
            _ -> assertFailure $ "Expected VariantCons B with a Unit payload for " ++ src)
        ["return #B;", "return #B();"]

  , testCase "Match: tag with binder and tag without binder" $
      parseSuccess (withMethod "v: variant { A(int) | B }" "int" "match (v) { A(n) => { return n; } B => { return 0; } }") $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt [MatchStmt (Var _ "v") [MatchCase (PTag "A" (Just "n")) _, MatchCase (PTag "B" Nothing) _]])] -> return ()
          _ -> assertFailure "Expected cases A(n) and B"

  , testCase "Match: `_` is the wildcard, `_x` is a tag" $
      parseSuccess (withMethod "v: variant { A | B }" "int" "match (v) { _x => { return 1; } _ => { return 0; } }") $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt [MatchStmt _ [MatchCase (PTag "_x" Nothing) _, MatchCase PWildcard _]])] -> return ()
          _ -> assertFailure "Expected a tag _x followed by the wildcard"

  , testCase "Match: Err() is the same pattern as Err" $
      parseSuccess (withMethod "v: variant { Err }" "int" "match (v) { Err() => { return 0; } }") $ \contract ->
        case contract of
          Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt [MatchStmt _ [MatchCase (PTag "Err" Nothing) _]])] -> return ()
          _ -> assertFailure "Expected pattern Err without binder"

  , testCase "Match: a literal in the pattern is rejected" $
      parseFailure (withMethod "v: variant { A(int) }" "int" "match (v) { A(1) => { return 1; } }")
  ]

-- Parse, type-check and originate @src@ with @initArgs@, then call each entrypoint in order.
-- Returns the value returned by the last call and the final storage.
runContract :: String -> Value -> [(String, Value)] -> Either String (Maybe TypedExpr, TypedExpr)
runContract src initArgs calls = do
  c <- either (Left . show) typeCheckContract (parseContractFromString src)
  (addr, repo0) <- originateWithJsonArgs M.empty c src initArgs
  (ret, repo) <- foldM (\(_, r) (ep, args) -> callEntrypointWithJsonArgs r c addr ep src args) (Nothing, repo0) calls
  maybe (Left "contract instance not found") (\ci -> Right (ret, instanceStorage ci)) (M.lookup addr repo)

-- f binds the payload of Ok to n, the same name as its parameter.
matchContract :: String
matchContract =
  "contract M { storage: { out: int }; "
    ++ "@originate init(): unit { storage.out = 0; return (); } "
    ++ "@entrypoint f(n: int, r: variant { Ok(int) | Err }): int { "
    ++ "match (r) { Ok(n) => { storage.out = n; } _ => { return 0; } } return n; } }"

interpreterTests :: TestTree
interpreterTests = testGroup "Interpreter"
  [ testCase "Counter: originate and increment update the storage" $ do
      src <- readFile "samples/Counter.smartts"
      case runContract src (object ["initialCount" .= (10 :: Int)]) [("increment", object ["by" .= (5 :: Int)])] of
        Left err -> assertFailure err
        Right (_, storage) -> exprToJson storage @?= object ["count" .= (15 :: Int), "enabled" .= True]

  , testCase "Match: binds the payload, then restores the shadowed parameter" $
      case runContract matchContract (object []) [("f", object ["n" .= (1 :: Int), "r" .= object ["Ok" .= (41 :: Int)]])] of
        Left err -> assertFailure err
        Right (ret, storage) -> do
          ret @?= Just (CInt TInt 1)
          exprToJson storage @?= object ["out" .= (41 :: Int)]

  , testCase "Match: wildcard case, and return inside a case leaves the method" $
      case runContract matchContract (object []) [("f", object ["n" .= (1 :: Int), "r" .= object ["Err" .= Null]])] of
        Left err -> assertFailure err
        Right (ret, storage) -> do
          ret @?= Just (CInt TInt 0)
          exprToJson storage @?= object ["out" .= (0 :: Int)]

  , testCase "Variants sample: setCircle then computeArea" $ do
      src <- readFile "samples/Variants.smartts"
      fmap fst (runContract src (object []) [("setCircle", object ["r" .= (2 :: Int)]), ("computeArea", object [])])
        @?= Right (Just (CInt TInt 12))

  , testCase "Variants sample: a variant argument from JSON, then computeArea" $ do
      src <- readFile "samples/Variants.smartts"
      let rect = object ["Rect" .= object ["w" .= (2 :: Int), "h" .= (3 :: Int)]]
      fmap fst (runContract src (object []) [("setShape", object ["s" .= rect]), ("computeArea", object [])])
        @?= Right (Just (CInt TInt 6))

  , testCase "Variants sample: isEmpty right after originate" $ do
      src <- readFile "samples/Variants.smartts"
      fmap fst (runContract src (object []) [("isEmpty", object [])]) @?= Right (Just (CBool TBool True))

  , testCase "JSON: variant values go to JSON and back" $ do
      let t = TVariant [("Ok", TInt), ("Err", TUnit)]
          ok = VariantCons t "Ok" (CInt TInt 42)
          bad = VariantCons t "Err" (Unit TUnit)
      exprToJson ok @?= object ["Ok" .= (42 :: Int)]
      exprToJson bad @?= object ["Err" .= Null]
      jsonToExprByType t (exprToJson ok) @?= Right ok
      jsonToExprByType t (exprToJson bad) @?= Right bad

  , testCase "JSON: an unknown tag is rejected" $
      assertBool "expected a decoding error" $
        isLeft (jsonToExprByType (TVariant [("Ok", TInt)]) (object ["Nope" .= (1 :: Int)]))
  ]

-- Runs the body of `f(n: int)` once and returns the final storage as JSON.
runBlockScope :: Int -> String -> Either String Value
runBlockScope n body =
  fmap (exprToJson . snd) (runContract src (object []) [("f", object ["n" .= n])])
  where
    src =
      "contract S { storage: { out: int }; "
        ++ "@originate init(): unit { storage.out = 0; return (); } "
        ++ "@entrypoint f(n: int): unit { " ++ body ++ " return (); } }"

-- A local declared inside a block may shadow the parameter `n`, but only until the block ends.
blockScopeTests :: TestTree
blockScopeTests = testGroup "Interpreter: block scope"
  [ testCase "a val in an if branch does not hide the parameter afterwards" $
      runBlockScope 7 "if (true) { val n: bool = false; } storage.out = n;"
        @?= Right (object ["out" .= (7 :: Int)])

  , testCase "a var in an else branch does not hide the parameter afterwards" $
      runBlockScope 7 "if (false) { } else { var n: int = 99; } storage.out = n;"
        @?= Right (object ["out" .= (7 :: Int)])

  , testCase "a branch that is a single declaration is also a block" $
      runBlockScope 7 "if (true) val n: int = 99; storage.out = n;"
        @?= Right (object ["out" .= (7 :: Int)])

  , testCase "the while condition reads the parameter again on every iteration" $
      runBlockScope 3 "var i: int = 0; while (i < n) { val n: int = 0; i = i + 1; } storage.out = i;"
        @?= Right (object ["out" .= (3 :: Int)])

  , testCase "a val in a match case does not hide the parameter afterwards" $
      runBlockScope 7 "val v: variant { A } = #A; match (v) { A => { val n: bool = false; } } storage.out = n;"
        @?= Right (object ["out" .= (7 :: Int)])

  , testCase "a val in a wildcard case does not hide the parameter afterwards" $
      runBlockScope 7 "val v: variant { A } = #A; match (v) { _ => { val n: int = 99; } } storage.out = n;"
        @?= Right (object ["out" .= (7 :: Int)])

  , testCase "a val in a case with a binder does not hide the parameter afterwards" $
      runBlockScope 7 "val v: variant { A(int) } = #A(1); match (v) { A(x) => { val n: int = x; } } storage.out = n;"
        @?= Right (object ["out" .= (7 :: Int)])

  , testCase "the local shadows the parameter inside its block" $
      runBlockScope 7 "if (true) { val n: int = 99; storage.out = n; }"
        @?= Right (object ["out" .= (99 :: Int)])

  , testCase "assignments to outer variables survive if, while and match blocks" $
      runBlockScope 3
        ( "var s: int = 0; var i: int = 0; "
            ++ "if (true) { s = s + 1; } "
            ++ "while (i < n) { val step: int = 10; s = s + step; i = i + 1; } "
            ++ "val v: variant { A(int) } = #A(100); match (v) { A(x) => { s = s + x; } } "
            ++ "storage.out = s;"
        )
        @?= Right (object ["out" .= (131 :: Int)])
  ]

-- Writes the whole storage one field at a time, some records in reverse order,
-- then runs `body` and returns what it left in storage.out.
-- The storage is read straight from memory, before any trip through JSON.
runOriginateEquality :: String -> Either String (Maybe TypedExpr)
runOriginateEquality body = do
  (_, storage) <- runContract src (object []) []
  case storage of
    Record _ fields -> Right (lookup "out" fields)
    _ -> Left "storage is not a record"
  where
    src =
      "contract E { storage: { p: { x: int, y: int }, q: { x: int, y: int }, "
        ++ "deep: { inner: { a: int, b: bool }, k: int }, out: bool }; "
        ++ "@originate init(): unit { "
        ++ "storage.p.y = 2; storage.p.x = 1; storage.q.x = 1; storage.q.y = 2; "
        ++ "storage.deep.k = 3; storage.deep.inner.b = true; storage.deep.inner.a = 1; "
        ++ "storage.out = false; "
        ++ body
        ++ " return (); } }"

-- Records assigned one field at a time compare by their values, whatever the order of the writes.
recordEqualityTests :: TestTree
recordEqualityTests = testGroup "Interpreter: record equality"
  [ equalityCase "a record written in the declared order equals a literal" True
      "storage.out = storage.q == { x: 1, y: 2 };"

  , equalityCase "a record written in reverse order equals a literal" True
      "storage.out = storage.p == { x: 1, y: 2 };"

  , equalityCase "the literal may be on the left" True
      "storage.out = { x: 1, y: 2 } == storage.p;"

  , equalityCase "a nested record built field by field equals a literal" True
      "storage.out = storage.deep == { inner: { a: 1, b: true }, k: 3 };"

  , equalityCase "two records built in different orders are equal" True
      "storage.out = storage.p == storage.q;"

  , equalityCase "an updated local var equals a record built in storage" True
      "var r: { x: int, y: int } = { x: 0, y: 0 }; r.y = 2; r.x = 1; storage.out = r == storage.p;"

  , equalityCase "!= is false for equal records" False
      "storage.out = storage.p != { x: 1, y: 2 };"

  , equalityCase "a different value makes == false" False
      "storage.out = storage.p == { x: 1, y: 9 };"

  , equalityCase "a different value makes != true" True
      "storage.out = storage.p != { x: 1, y: 9 };"

  , equalityCase "a different value deep inside is found" False
      "storage.out = storage.deep == { inner: { a: 1, b: false }, k: 3 };"
  ]
  where
    equalityCase name expected body =
      testCase name $ runOriginateEquality body @?= Right (Just (CBool TBool expected))

-- A contract whose @originate has the given parameters and body, followed by other methods.
withOriginate :: String -> String -> String -> String
withOriginate params body methods =
  "contract C { storage: { a: int, pos: { x: int, y: int } }; "
    ++ "@originate init(" ++ params ++ "): unit { " ++ body ++ " } "
    ++ methods ++ " }"

-- The @originate method must write the whole storage, and each part before reading it.
storageInitTests :: TestTree
storageInitTests = testGroup "Type checker: storage initialization"
  [ testGroup "Accepted"
      [ accepts "every field at every depth, one at a time" "" (writeA ++ writePos) ""
      , accepts "the whole storage at once" "" "storage = { a: 1, pos: { x: 1, y: 2 } };" ""
      , accepts "a whole nested record" "" (writeA ++ "storage.pos = { x: 1, y: 2 };") ""
      , accepts "a part may be read after it is written" ""
          ( writeA ++ "storage.pos.x = storage.a; storage.pos.y = storage.pos.x; "
              ++ "val s: { a: int, pos: { x: int, y: int } } = storage;"
          )
          ""
      , accepts "a record written field by field may be read whole" ""
          (writePos ++ "val q: { x: int, y: int } = storage.pos; " ++ writeA)
          ""
      , accepts "both branches of an if write it" "on: bool"
          ("if (on) { storage.a = 1; } else { storage.a = 2; } " ++ writePos)
          ""
      , accepts "a branch may return once everything is written" "on: bool"
          ("if (on) { " ++ writeA ++ writePos ++ "return (); } " ++ writeA ++ writePos)
          ""
      , accepts "every case of a match writes it" "v: variant { L | R }"
          ("match (v) { L => { storage.a = 1; } R => { storage.a = 2; } } " ++ writePos)
          ""
      , accepts "cases after the wildcard never run" "v: variant { L | R }"
          ("match (v) { _ => { storage.a = 1; } L => { } } " ++ writePos)
          ""
      , accepts "writes made by a private method count" "" "val u: unit = fill();"
          ("@private fill(): unit { " ++ writeA ++ writePos ++ "return (); }")
      , accepts "an expression is checked in evaluation order" ""
          ("val r: { u: unit, n: int } = { u: setA(), n: storage.a }; " ++ writePos)
          "@private setA(): unit { storage.a = 1; return (); }"
      , accepts "a recursive private method may read what was written before the call" ""
          (writeA ++ "val u: unit = walk(3); " ++ writePos)
          "@private walk(n: int): unit { if (n > storage.a) { val u: unit = walk(n - 1); } return (); }"
      , accepts "methods the originate does not call are not restricted" "" (writeA ++ writePos)
          "@private peek(): int { return storage.a; } @entrypoint f(): int { return storage.pos.x; }"
      , testCase "an empty storage is assigned as a whole" $
          typeCheckSuccess "contract C { storage: {}; @originate init(): unit { storage = {}; return (); } }"
      ]
  , testGroup "Rejected: not everything is written"
      [ rejects "a field never written" (unset "`storage.pos`") "" writeA ""
      , rejects "a nested field never written" (unset "`storage.pos.y`") ""
          (writeA ++ "storage.pos.x = 1;")
          ""
      , rejects "every missing part is listed" (unset "`storage.a`, `storage.pos`") "" "" ""
      , rejects "an if without else" (unset "`storage.a`") "on: bool"
          ("if (on) { storage.a = 1; } " ++ writePos)
          ""
      , rejects "an early return" (unset "`storage.a`, `storage.pos`") "on: bool"
          ("if (on) { return (); } " ++ writeA ++ writePos)
          ""
      , rejects "one match case does not write it" (unset "`storage.a`") "v: variant { L | R }"
          ("match (v) { L => { storage.a = 1; } R => { } } " ++ writePos)
          ""
      , rejects "a private method that may return early" (unset "`storage.pos`") "on: bool"
          "val u: unit = fill(on);"
          ("@private fill(on: bool): unit { " ++ writeA ++ "if (on) { return (); } " ++ writePos ++ "return (); }")
      , rejects "writes inside a while do not count (it may not run)" (unset "`storage.a`") ""
          ("var i: int = 0; while (i < 1) { storage.a = 1; i = i + 1; } " ++ writePos)
          ""
      , rejects "writes inside a comprehension do not count (limitation)" (unset "`storage.a`") ""
          ("val l: list<unit> = [setA() for x in [1]]; " ++ writePos)
          "@private setA(): unit { storage.a = 1; return (); }"
      , rejects "two complementary ifs are not combined (limitation)" (unset "`storage.a`") "on: bool"
          ("if (on) { storage.a = 1; } if (!on) { storage.a = 2; } " ++ writePos)
          ""
      , rejects "a write at the bottom of a recursion is not seen (limitation)" (unset "`storage.a`") ""
          (writePos ++ "val u: unit = walk(3);")
          ( "@private walk(n: int): unit { if (n > 0) { val u: unit = walk(n - 1); return (); } "
              ++ "storage.a = 1; return (); }"
          )
      , testCase "an empty storage still has to be assigned" $
          typeCheckFailureWith (unset "`storage`")
            "contract C { storage: {}; @originate init(): unit { return (); } }"
      ]
  , testGroup "Rejected: read before it is written"
      [ rejects "a field" (early "`storage.a`") "" ("storage.pos.x = storage.a; " ++ writeA) ""
      , rejects "the right side of an assignment" (early "`storage.a`") ""
          "storage.a = storage.a + 1;"
          ""
      , rejects "a record written only in part" (early "`storage.pos`") ""
          "storage.pos.x = 1; val q: { x: int, y: int } = storage.pos;"
          ""
      , rejects "the whole storage" (early "`storage`") ""
          (writeA ++ "val s: { a: int, pos: { x: int, y: int } } = storage;")
          ""
      , rejects "an if condition" (early "`storage.a`") "" "if (storage.a > 0) { }" ""
      , rejects "a while condition" (early "`storage.a`") "" "while (storage.a > 0) { }" ""
      , rejects "the body of a comprehension" (early "`storage.a`") ""
          "val l: list<int> = [storage.a for x in [1]];"
          ""
      , rejects "an argument of a call" (early "`storage.a`") "" "val n: int = same(storage.a);"
          "@private same(n: int): int { return n; }"
      , rejects "inside a private method, which is named"
          "`storage.a` is read before it is initialized, in `@originate` method `init` (through `peek`)."
          "" "val n: int = peek();"
          "@private peek(): int { return storage.a; }"
      ]
  ]
  where
    writeA = "storage.a = 1; "
    writePos = "storage.pos.x = 1; storage.pos.y = 2; "
    unset paths = "`@originate` method `init` can finish without initializing " ++ paths ++ "."
    early path = path ++ " is read before it is initialized, in `@originate` method `init`."
    accepts name params body methods =
      testCase name $ typeCheckSuccess $ withOriginate params (body ++ " return ();") methods
    rejects name message params body methods =
      testCase name $ typeCheckFailureWith message $ withOriginate params (body ++ " return ();") methods

-- A method whose return type is not unit must reach a `return` on every path.
returnPathTests :: TestTree
returnPathTests = testGroup "Return on every path"
  [ testGroup "Accepted"
      [ accepts "a return at the end" "int" "return 1;"
      , accepts "a return in both branches of an if" "int"
          "if (x > 0) { return 1; } else { return 2; }"
      , accepts "a return in every case of a match" "int"
          "match (v) { L => { return 1; } R => { return 2; } }"
      , accepts "cases after the wildcard never run" "int"
          "match (v) { _ => { return 1; } L => { } }"
      , accepts "a return inside a nested block" "int" "{ val y: int = 1; return y; }"
      , accepts "a return after a loop" "int" "while (x > 0) { return 1; } return 0;"
      , accepts "a unit method needs no return" "unit" "val y: int = 1;"
      , accepts "a unit method with an empty body" "unit" ""
      ]
  , testGroup "Rejected"
      [ rejects "an empty body" ""
      , rejects "an if without else" "if (x > 0) { return 1; }"
      , rejects "an else branch without return" "if (x > 0) { return 1; } else { }"
      , rejects "one match case without return" "match (v) { L => { return 1; } R => { } }"
      , rejects "a return only inside a while, even while (true)" "while (true) { return 1; }"
      , testCase "a private method is checked too" $
          typeCheckFailureWith (noReturn "g")
            "contract C { storage: { a: int }; @private g(): int { if (false) { return 1; } } }"
      , testCase "the originate method is checked too" $
          typeCheckFailureWith (noReturn "init")
            "contract C { storage: { a: int }; @originate init(): int { storage.a = 0; } }"
      ]
  , testCase "a unit private method that reaches its end returns () and keeps its writes" $
      fmap (exprToJson . snd)
        ( runContract
            ( "contract U { storage: { a: int, u: unit }; "
                ++ "@originate init(): unit { storage.a = 0; storage.u = touch(); } "
                ++ "@private touch(): unit { storage.a = 5; } }"
            )
            (object [])
            []
        )
        @?= Right (object ["a" .= (5 :: Int), "u" .= Null])
  ]
  where
    noReturn name =
      "Method `" ++ name ++ "` can finish without a `return`, but its return type is int."
    method ret body =
      "contract C { storage: { a: int }; "
        ++ "@entrypoint f(x: int, v: variant { L | R }): " ++ ret ++ " { " ++ body ++ " } }"
    accepts name ret body = testCase name $ typeCheckSuccess $ method ret body
    rejects name body = testCase name $ typeCheckFailureWith (noReturn "f") $ method "int" body

recordLiteralTests :: TestTree
recordLiteralTests = testGroup "Type checker: record literals"
  [ rejects "a repeated field" "val r: bool = { x: 1, x: 2 } == { x: 1, x: 2 };"
  , rejects "a repeated field with another type" "val n: int = { x: 1, x: true }.x;"
  , rejects "a repeated field deep inside" "val n: int = { a: { x: 1, x: 2 } }.a.x;"
  , testCase "the same name at different depths is accepted" $
      typeCheckSuccess $ withMethod "" "unit" "val n: int = { x: { x: 1 } }.x.x; return ();"
  ]
  where
    rejects name body =
      testCase name $
        typeCheckFailureWith "Duplicate field `x` in record literal." $
          withMethod "" "unit" (body ++ " return ();")

-- Wraps one entrypoint into a contract, so type-check tests only show what matters.
withMethod :: String -> String -> String -> String
withMethod params ret body =
  "contract C { storage: { x: int }; @entrypoint f(" ++ params ++ "): " ++ ret ++ " { " ++ body ++ " } }"

-- | The annotated type of the initializer of the first statement, a val, of a 'withMethod' body.
firstValInitType :: String -> Either String Type
firstValInitType body =
  case parseContractFromString (withMethod "" "unit" body) of
    Left err -> Left (show err)
    Right c -> case typeCheckContract c of
      Left err -> Left err
      Right (Contract _ _ [MethodDecl _ _ _ _ (SequenceStmt (ValDeclStmt _ _ e : _))]) -> Right (exprAnn e)
      Right other -> Left ("unexpected typed tree: " ++ show other)

runtimeWithLocals :: [(Name, Binding)] -> Runtime
runtimeWithLocals ls = Runtime
  { rtStorage = Nothing
  , rtParams  = M.empty
  , rtLocals  = M.fromList ls
  , rtMethods = M.empty
  }

runEval :: Runtime -> EvalM a -> IO (a, Runtime)
runEval rt action = case runStateT action rt of
  Left err -> assertFailure ("evaluation failed: " ++ err) >> error "unreachable"
  Right r  -> return r

listInterpreterTests :: TestTree
listInterpreterTests = testGroup "Interpreter: lists"
  [ testGroup "withLocal"
    [ testCase "binds the name inside the block" $ do
        (v, _) <- runEval (runtimeWithLocals []) $
          withLocal "x" (CInt TInt 1) (evalExpr (Var TInt "x"))
        v @?= CInt TInt 1

    , testCase "restores the previous value after the block (shadowing)" $ do
        let rt0 = runtimeWithLocals [("x", Binding True (CInt TInt 5))]
        (inside, rt1) <- runEval rt0 $
          withLocal "x" (CInt TInt 1) (evalExpr (Var TInt "x"))
        inside @?= CInt TInt 1
        M.lookup "x" (rtLocals rt1) @?= Just (Binding True (CInt TInt 5))

    , testCase "removes the name if it did not exist before" $ do
        (_, rt1) <- runEval (runtimeWithLocals []) $
          withLocal "x" (CInt TInt 1) (return ())
        M.member "x" (rtLocals rt1) @?= False

    , testCase "keeps assignments to outer variables made inside the block" $ do
        let rt0 = runtimeWithLocals [("total", Binding True (CInt TInt 0))]
        (_, rt1) <- runEval rt0 $
          withLocal "v" (CInt TInt 7) $ do
            v <- evalExpr (Var TInt "v")
            modify $ \rt -> rt {rtLocals = M.insert "total" (Binding True v) (rtLocals rt)}
        M.lookup "total" (rtLocals rt1) @?= Just (Binding True (CInt TInt 7))
        M.member "v" (rtLocals rt1) @?= False

    , testCase "nested withLocal on the same name restores each level" $ do
        (vals, rt1) <- runEval (runtimeWithLocals []) $
          withLocal "x" (CInt TInt 1) $ do
            a <- withLocal "x" (CInt TInt 2) (evalExpr (Var TInt "x"))
            b <- evalExpr (Var TInt "x")
            return (a, b)
        vals @?= (CInt TInt 2, CInt TInt 1)
        M.member "x" (rtLocals rt1) @?= False
    ]

  , testGroup "List literals"
    [ testCase "evaluates each element" $ do
        let tl = TList TInt
        (v, _) <- runEval (runtimeWithLocals []) $
          evalExpr (ListLit tl [Add TInt (CInt TInt 1) (CInt TInt 1), CInt TInt 3])
        v @?= ListLit tl [CInt TInt 2, CInt TInt 3]

    , testCase "empty list keeps its type" $ do
        let tl = TList TBool
        (v, _) <- runEval (runtimeWithLocals []) $ evalExpr (ListLit tl [])
        v @?= ListLit tl []

    , testCase "elements can read local variables" $ do
        let tl = TList TInt
            rt0 = runtimeWithLocals [("x", Binding False (CInt TInt 5))]
        (v, _) <- runEval rt0 $
          evalExpr (ListLit tl [Var TInt "x", Mul TInt (Var TInt "x") (CInt TInt 2)])
        v @?= ListLit tl [CInt TInt 5, CInt TInt 10]

    , testCase "nested lists are evaluated recursively" $ do
        let inner = TList TInt
            outer = TList inner
        (v, _) <- runEval (runtimeWithLocals []) $
          evalExpr (ListLit outer [ListLit inner [Sub TInt (CInt TInt 3) (CInt TInt 1)], ListLit inner []])
        v @?= ListLit outer [ListLit inner [CInt TInt 2], ListLit inner []]

    , testCase "an error in one element fails the whole list" $
        case runStateT (evalExpr (ListLit (TList TInt) [CInt TInt 1, Div TInt (CInt TInt 1) (CInt TInt 0)])) (runtimeWithLocals []) of
          Left err -> err @?= "Division by zero."
          Right _  -> assertFailure "expected division by zero"
    ]
    , testGroup "List comprehensions"
      [ testCase "single generator keeps the order" $ do
          -- [x * 2 for x in [1, 2, 3]]
          (v, _) <- runEval (runtimeWithLocals []) $
            evalExpr (ListComp tInts (Mul TInt (Var TInt "x") (int 2)) [CompGen "x" (ints [1, 2, 3])])
          v @?= ints [2, 4, 6]

      , testCase "guard filters elements" $ do
          -- [x for x in [1, 2, 3, 4] if x > 2]
          (v, _) <- runEval (runtimeWithLocals []) $
            evalExpr (ListComp tInts (Var TInt "x")
              [CompGen "x" (ints [1, 2, 3, 4]), CompGuard (Gt TBool (Var TInt "x") (int 2))])
          v @?= ints [3, 4]

      , testCase "two generators give the cartesian product, first generator outermost" $ do
          -- [x + y for x in [1, 2] for y in [10, 20]]
          (v, _) <- runEval (runtimeWithLocals []) $
            evalExpr (ListComp tInts (Add TInt (Var TInt "x") (Var TInt "y"))
              [CompGen "x" (ints [1, 2]), CompGen "y" (ints [10, 20])])
          v @?= ints [11, 21, 12, 22]

      , testCase "a later generator can use an earlier name" $ do
          -- [y for xs in [[1], [2, 3]] for y in xs]
          let tNested = TList tInts
          (v, _) <- runEval (runtimeWithLocals []) $
            evalExpr (ListComp tInts (Var TInt "y")
              [ CompGen "xs" (ListLit tNested [ints [1], ints [2, 3]])
              , CompGen "y" (Var tInts "xs") ])
          v @?= ints [1, 2, 3]

      , testCase "empty source or a guard that never holds gives an empty list" $ do
          (v1, _) <- runEval (runtimeWithLocals []) $
            evalExpr (ListComp tInts (Var TInt "x") [CompGen "x" (ints [])])
          v1 @?= ints []
          (v2, _) <- runEval (runtimeWithLocals []) $
            evalExpr (ListComp tInts (Var TInt "x") [CompGen "x" (ints [1, 2]), CompGuard (CBool TBool False)])
          v2 @?= ints []

      , testCase "generator names do not leak, outer values come back" $ do
          let rt0 = runtimeWithLocals [("x", Binding True (int 5))]
          (_, rt1) <- runEval rt0 $
            evalExpr (ListComp tInts (Add TInt (Var TInt "x") (Var TInt "y"))
              [CompGen "x" (ints [1, 2]), CompGen "y" (ints [10])])
          M.lookup "x" (rtLocals rt1) @?= Just (Binding True (int 5))
          M.member "y" (rtLocals rt1) @?= False
      ]
  
  , testGroup "JSON"
      [ testCase "a list is written as a JSON array" $
          exprToJson (ints [1, 2, 3]) @?= toJSON [1, 2, 3 :: Int]

      , testCase "a list of ints survives the round trip" $
          jsonToExprByType tInts (exprToJson (ints [11, 21, 12, 22])) @?= Right (ints [11, 21, 12, 22])

      , testCase "an empty array is read back with the declared type" $
          jsonToExprByType (TList TBool) (toJSON ([] :: [Bool])) @?= Right (ListLit (TList TBool) [])

      , testCase "nested lists survive the round trip" $ do
          let v = ListLit (TList tInts) [ints [1], ints [], ints [2, 3]]
          jsonToExprByType (TList tInts) (exprToJson v) @?= Right v

      , testCase "a list of variants survives the round trip" $ do
          let tv = TVariant [("Ok", TInt), ("Err", TUnit)]
              v  = ListLit (TList tv) [VariantCons tv "Ok" (int 1), VariantCons tv "Err" (Unit TUnit)]
          exprToJson v @?= toJSON [object ["Ok" .= (1 :: Int)], object ["Err" .= Null]]
          jsonToExprByType (TList tv) (exprToJson v) @?= Right v

      , testCase "a storage record with a list field survives the round trip" $ do
          let ty = TRecord [("xs", tInts), ("n", TInt)]
              v  = Record ty [("xs", ints [4, 5]), ("n", int 2)]
          jsonToExprByType ty (exprToJson v) @?= Right v

      , testCase "an element of the wrong type is rejected" $
          assertBool "expected a decoding error" $
            isLeft (jsonToExprByType tInts (toJSON [toJSON (1 :: Int), toJSON True]))

      , testCase "a non-array is rejected for a list type" $
          assertBool "expected a decoding error" $
            isLeft (jsonToExprByType tInts (toJSON (1 :: Int)))
      ]
  
  , testGroup "Lists sample (end to end)"
      [ testCase "doubled right after originate" $ do
          src <- readFile "samples/Lists.smartts"
          fmap fst (runContract src listsInit [("doubled", object [])])
            @?= Right (Just (ints [2, 4, 6, 8]))

      , testCase "sums is the cartesian product with the argument list" $ do
          src <- readFile "samples/Lists.smartts"
          fmap fst (runContract src listsInit [("sums", object ["ys" .= [10, 20 :: Int]])])
            @?= Right (Just (ints [11, 21, 12, 22, 13, 23, 14, 24]))

      , testCase "keepAbove filters the storage, and the next call sees it" $ do
          src <- readFile "samples/Lists.smartts"
          case runContract src listsInit [("keepAbove", object ["min" .= (1 :: Int)]), ("doubled", object [])] of
            Left err -> assertFailure err
            Right (ret, storage) -> do
              ret @?= Just (ints [4, 6, 8])
              exprToJson storage @?= object ["xs" .= [2, 3, 4 :: Int], "grid" .= ([] :: [[Int]])]

      , testCase "buildGrid stores a nested comprehension" $ do
          src <- readFile "samples/Lists.smartts"
          case runContract src listsInit [("buildGrid", object [])] of
            Left err -> assertFailure err
            Right (_, storage) ->
              exprToJson storage @?= object ["xs" .= [1, 2, 3, 4 :: Int], "grid" .= [[1], [1, 2], [1, 2, 3], [1, 2, 3, 4 :: Int]]]
      ]
  ]

-- | An @originate@ that writes @storage.r@ (of type @ty@) with @expr@.
-- @mark(d)@ appends the digit @d@ to @storage.s@ and returns it, to observe evaluation order.
listOperatorContract :: String -> String -> String
listOperatorContract ty expr =
  "contract L { storage: { r: " ++ ty ++ ", s: int }; "
    ++ "@originate init(): unit { storage.s = 0; storage.r = " ++ expr ++ "; return (); } "
    ++ "@private mark(d: int): int { storage.s = storage.s * 10 + d; return d; } }"

-- | The storage, as JSON, after originating 'listOperatorContract'.
runListOperator :: String -> String -> Either String Value
runListOperator ty expr = exprToJson . snd <$> runContract (listOperatorContract ty expr) (object []) []

listOperatorTests :: TestTree
listOperatorTests = testGroup "Lists: :: and ++"
  [ testGroup "Values"
      [ evaluatesTo "cons onto a literal" "list<int>" "1 :: [2, 3]" [1, 2, 3]
      , evaluatesTo ":: groups to the right, down to a declared []" "list<int>" "1 :: 2 :: []" [1, 2]
      , evaluatesTo "++ chains" "list<int>" "[1, 2] ++ [3] ++ []" [1, 2, 3]
      , evaluatesTo "[] on the left of ++" "list<int>" "[] ++ [1]" [1]
      , evaluatesTo ":: and ++ at the same level, to the right" "list<int>" "0 :: [1] ++ [2]" [0, 1, 2]
      , evaluatesTo "+ and - bind tighter than ::" "list<int>" "1 + 2 :: [3 - 1]" [3, 2]
      , evaluatesTo "no spaces: ++ is one operator and + is still +" "list<int>" "1+1 :: [2]++[3]" [2, 2, 3]
      , testCase "[] as the head of a list of lists" $
          runListOperator "list<list<int>>" "[] :: [[1]]"
            @?= Right (object ["r" .= [[] :: [Int], [1]], "s" .= (0 :: Int)])
      , testCase "constructors take the declared variant on both operators" $
          runListOperator "list<variant { A | B }>" "#A :: [#B] ++ [#A]"
            @?= Right
              ( object
                  [ "r" .= [object ["A" .= Null], object ["B" .= Null], object ["A" .= Null]]
                  , "s" .= (0 :: Int)
                  ]
              )
      , evaluatesTo ":: without a declared type, as a generator source" "list<int>" "[x for x in 1 :: [2]]" [1, 2]
      , evaluatesTo "++ without a declared type, as a generator source" "list<int>" "[x for x in [1] ++ [2]]" [1, 2]
      , evaluatesTo "without a declared type, the head decides, so [] may be the tail" "list<int>" "[x for x in 1 :: []]" [1]
      ]
  , testGroup "Evaluation order: left operand first"
      [ testCase "::" $
          runListOperator "list<int>" "mark(1) :: [mark(2)]"
            @?= Right (object ["r" .= [1, 2 :: Int], "s" .= (12 :: Int)])
      , testCase "++" $
          runListOperator "list<int>" "[mark(1)] ++ [mark(2)]"
            @?= Right (object ["r" .= [1, 2 :: Int], "s" .= (12 :: Int)])
      ]
  , testGroup "Type errors"
      [ rejected "a non-list on the right of ++" "[1] ++ 2"
          "right operand of ++ has wrong type: expected list<int>, inferred int"
      , rejected "a non-list on the right of ::" "1 :: 2"
          "right operand of :: has wrong type: expected list<int>, inferred int"
      , rejected "a head of the wrong type" "true :: [1]"
          "left operand of :: has wrong type: expected int, inferred bool"
      , rejected "a list as the head of a list of ints" "[1] :: [2]"
          "left operand of :: has wrong type: expected int, found a list literal"
      , rejected "without a declared type, the head decides, so the tail is the one reported" "[x for x in true :: [1]]"
          "element 1 of the list literal has wrong type: expected bool, inferred int"
      , rejected "a non-list on the left of ++, without a declared type" "[x for x in 1 ++ [2]]"
          "left operand of ++ must be a list, but it has type int."
      , rejected "without a declared type, the left operand of ++ decides the type, so it cannot be []"
          "[x for x in [] ++ [1]]"
          "Cannot infer the element type of `[]`"
      , testCase "++ binds tighter than ==, and lists are not comparable" $
          typeCheckFailureWith "lists and variants are not comparable" $
            listOperatorContract "bool" "[1] ++ [] == [1]"
      ]
  , testGroup "Storage initialization"
      [ testCase ":: reads the field it is about to write" $
          typeCheckFailureWith "`storage.r` is read before it is initialized" $
            listOperatorContract "list<int>" "1 :: storage.r"
      , testCase "++ reads the field it is about to write" $
          typeCheckFailureWith "`storage.r` is read before it is initialized" $
            listOperatorContract "list<int>" "storage.r ++ [1]"
      ]
  , testGroup "Lists sample (end to end)"
      [ testCase "push puts the argument in front" $ do
          src <- readFile "samples/Lists.smartts"
          fmap (exprToJson . snd) (runContract src listsInit [("push", object ["x" .= (0 :: Int)])])
            @?= Right (object ["xs" .= [0, 1, 2, 3, 4 :: Int], "grid" .= ([] :: [[Int]])])
      , testCase "append adds the argument at the end" $ do
          src <- readFile "samples/Lists.smartts"
          fmap (exprToJson . snd) (runContract src listsInit [("append", object ["ys" .= [5, 6 :: Int]])])
            @?= Right (object ["xs" .= [1, 2, 3, 4, 5, 6 :: Int], "grid" .= ([] :: [[Int]])])
      ]
  ]
  where
    evaluatesTo name ty expr expected =
      testCase name $
        runListOperator ty expr @?= Right (object ["r" .= (expected :: [Int]), "s" .= (0 :: Int)])
    rejected name expr msg =
      testCase name $ typeCheckFailureWith msg $ listOperatorContract "list<int>" expr

listsInit :: Value
listsInit = object ["start" .= [1, 2, 3, 4 :: Int]]

tInts :: Type
tInts = TList TInt

int :: Int -> TypedExpr
int = CInt TInt

ints :: [Int] -> TypedExpr
ints = ListLit tInts . map int
