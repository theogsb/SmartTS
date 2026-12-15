-- | Static check that the @originate method initializes the whole storage.
--
-- Entrypoints always start from a complete storage, so only the @originate
-- method, and the @private methods it calls, are analyzed. The check follows the
-- code in evaluation order and tracks which parts of the storage have certainly
-- been written: a part must be written before it is read, and everything must be
-- written when the method ends. It runs on a contract that already type checks.
module SmartTS.StorageInit
  ( checkStorageInit
  ) where

import Control.Monad (foldM, unless)
import Data.List (intercalate, nub)
import qualified Data.Map.Strict as M
import SmartTS.IR.AST

-- | What has certainly been written, shaped like the storage record.
data Init
  = Whole
  | Fields (M.Map Name Init)  -- ^ a record that is only written in these fields

data Ctx = Ctx
  { ctxStorage   :: Type
  , ctxMethods   :: M.Map Name (MethodDecl Type)  -- ^ the @private methods
  , ctxOriginate :: Name
  , ctxCalls     :: [Name]  -- ^ the calls being analyzed, the innermost first
  }

-- | The outcome of a statement: the state if control goes on to the next one,
-- and the state at every @return@ it may reach.
data Flow = Flow
  { flowNext    :: Maybe Init
  , flowReturns :: [Init]
  }

-- | The states in which a method body may end.
flowEnds :: Flow -> [Init]
flowEnds flow = maybe (flowReturns flow) (: flowReturns flow) (flowNext flow)

checkStorageInit :: TypedContract -> Either String ()
checkStorageInit c = mapM_ checkOriginate (findMethods Originate c)
  where
    storageType = TRecord (contractStorage c)
    privateMethods = M.fromList [(methodName m, m) | m <- findMethods Private c]
    checkOriginate m = do
      let ctx = Ctx storageType privateMethods (methodName m) []
      flow <- checkStmt ctx (Fields M.empty) (methodBody m)
      case nub (concatMap (missing storageType) (flowEnds flow)) of
        [] -> Right ()
        paths ->
          Left $
            "`@originate` method `" ++ methodName m ++ "` can finish without initializing "
              ++ intercalate ", " (map showPath paths) ++ "."

-- ---------------------------------------------------------------------------
-- Statements
-- ---------------------------------------------------------------------------

checkStmt :: Ctx -> Init -> Stmt Type -> Either String Flow
checkStmt ctx s (SequenceStmt stmts) = checkSequence ctx s stmts
checkStmt ctx s (ReturnStmt e) = do
  s' <- checkExpr ctx s e
  Right (Flow Nothing [s'])
checkStmt ctx s (VarDeclStmt _ _ e) = goOn <$> checkExpr ctx s e
checkStmt ctx s (ValDeclStmt _ _ e) = goOn <$> checkExpr ctx s e
checkStmt ctx s (AssignmentStmt lv e) = do
  s' <- checkExpr ctx s e
  Right . goOn $ case storagePathOfLValue lv of
    Nothing -> s'
    Just path -> write (ctxStorage ctx) path s'
checkStmt ctx s (IfStmt cond thenS elseS) = do
  s' <- checkExpr ctx s cond
  thenFlow <- checkStmt ctx s' thenS
  elseFlow <- maybe (Right (goOn s')) (checkStmt ctx s') elseS
  Right (oneOf [thenFlow, elseFlow])
checkStmt ctx s (WhileStmt cond body) = do
  s' <- checkExpr ctx s cond
  -- The body may not run at all, so its writes do not count afterwards.
  bodyFlow <- checkStmt ctx s' body
  Right (Flow (Just s') (flowReturns bodyFlow))
checkStmt ctx s (MatchStmt scrutinee cases) = do
  s' <- checkExpr ctx s scrutinee
  oneOf <$> mapM (\(MatchCase _ body) -> checkStmt ctx s' body) (reachableCases cases)

checkSequence :: Ctx -> Init -> [Stmt Type] -> Either String Flow
checkSequence _ s [] = Right (goOn s)
checkSequence ctx s (first : rest) = do
  Flow next returns <- checkStmt ctx s first
  case next of
    Nothing -> Right (Flow Nothing returns)
    Just s' -> do
      Flow next' returns' <- checkSequence ctx s' rest
      Right (Flow next' (returns ++ returns'))

goOn :: Init -> Flow
goOn s = Flow (Just s) []

-- | Exactly one of the branches runs.
oneOf :: [Flow] -> Flow
oneOf flows =
  Flow
    (meetAll [s | Flow (Just s) _ <- flows])
    (concatMap flowReturns flows)

-- ---------------------------------------------------------------------------
-- Expressions
-- ---------------------------------------------------------------------------

-- | Check the reads of an expression and return the state after evaluating it.
checkExpr :: Ctx -> Init -> Expr Type -> Either String Init
checkExpr ctx s e
  | Just path <- storagePath e = do
      unless (covers path s) $
        Left $
          showPath path ++ " is read before it is initialized, in `@originate` method `"
            ++ ctxOriginate ctx ++ "`"
            ++ concat [" (through `" ++ n ++ "`)" | n <- take 1 (ctxCalls ctx)]
            ++ "."
      Right s
checkExpr ctx s (Call _ name args) = do
  s' <- foldM (checkExpr ctx) s args
  checkCall ctx s' name
checkExpr ctx s (ListComp _ body (CompGen _ source : clauses)) = do
  -- Only the first source is certain to be evaluated: the rest of the
  -- comprehension is checked, but its writes do not count.
  s' <- checkExpr ctx s source
  inside <- foldM (checkExpr ctx) s' (map clauseExpr clauses)
  _ <- checkExpr ctx inside body
  Right s'
  where
    clauseExpr (CompGen _ x) = x
    clauseExpr (CompGuard x) = x
checkExpr ctx s e = foldM (checkExpr ctx) s (operands e)

-- | A call to a @private method continues the analysis inside its body.
-- A recursive call is not followed: it starts with at least what was written
-- when the method was first entered, so it cannot read anything that the first
-- visit does not already check. Its writes are ignored.
checkCall :: Ctx -> Init -> Name -> Either String Init
checkCall ctx s name
  | name `elem` ctxCalls ctx = Right s
  | otherwise =
      case M.lookup name (ctxMethods ctx) of
        Nothing -> Right s
        Just m -> do
          flow <- checkStmt ctx {ctxCalls = name : ctxCalls ctx} s (methodBody m)
          Right (maybe s id (meetAll (flowEnds flow)))

-- | The subexpressions that are always evaluated, in evaluation order.
-- Calls and comprehensions are handled by 'checkExpr'.
operands :: Expr a -> [Expr a]
operands (CInt _ _)          = []
operands (CBool _ _)         = []
operands (Unit _)            = []
operands (StorageExpr _)     = []
operands (Var _ _)           = []
operands (FieldAccess _ b _) = [b]
operands (Not _ a)           = [a]
operands (And _ a b)         = [a, b]
operands (Or _ a b)          = [a, b]
operands (Add _ a b)         = [a, b]
operands (Sub _ a b)         = [a, b]
operands (Mul _ a b)         = [a, b]
operands (Div _ a b)         = [a, b]
operands (Mod _ a b)         = [a, b]
operands (Eq _ a b)          = [a, b]
operands (Neq _ a b)         = [a, b]
operands (Lt _ a b)          = [a, b]
operands (Lte _ a b)         = [a, b]
operands (Gt _ a b)          = [a, b]
operands (Gte _ a b)         = [a, b]
operands (Record _ fields)   = map snd fields
operands (ListLit _ es)      = es
operands (VariantCons _ _ p) = [p]
operands (Call _ _ args)     = args
operands (Cons _ h t)        = [h, t]
operands (Concat _ a b)      = [a, b]
operands (ListComp _ _ _)    = []

-- ---------------------------------------------------------------------------
-- What is written
-- ---------------------------------------------------------------------------

-- | @storage.a.b@ as the path @["a", "b"]@.
storagePath :: Expr a -> Maybe [Name]
storagePath (StorageExpr _) = Just []
storagePath (FieldAccess _ base f) = (++ [f]) <$> storagePath base
storagePath _ = Nothing

storagePathOfLValue :: LValue -> Maybe [Name]
storagePathOfLValue LStorage = Just []
storagePathOfLValue (LVar _) = Nothing
storagePathOfLValue (LField base f) = (++ [f]) <$> storagePathOfLValue base

-- | Mark a path of a value of type @t@ as written.
-- A record whose fields are all written is written as a whole.
write :: Type -> [Name] -> Init -> Init
write (TRecord fields) (f : rest) (Fields known)
  | Just fieldType <- lookup f fields =
      let child = M.findWithDefault (Fields M.empty) f known
          known' = M.insert f (write fieldType rest child) known
          isWhole n = case M.lookup n known' of
            Just Whole -> True
            _ -> False
       in if all (isWhole . fst) fields then Whole else Fields known'
write _ [] _ = Whole
write _ _ s = s

covers :: [Name] -> Init -> Bool
covers _ Whole = True
covers [] (Fields _) = False
covers (f : rest) (Fields known) = maybe False (covers rest) (M.lookup f known)

-- | What is written whichever of two paths of execution was taken.
meet :: Init -> Init -> Init
meet Whole x = x
meet x Whole = x
meet (Fields a) (Fields b) = Fields (M.intersectionWith meet a b)

meetAll :: [Init] -> Maybe Init
meetAll [] = Nothing
meetAll (s : ss) = Just (foldl meet s ss)

-- | The outermost paths of a value of type @t@ that are not written.
missing :: Type -> Init -> [[Name]]
missing _ Whole = []
missing (TRecord fields@(_ : _)) (Fields known) =
  concat
    [ case M.lookup n known of
        Nothing -> [[n]]
        Just s -> map (n :) (missing t s)
    | (n, t) <- fields
    ]
missing _ (Fields _) = [[]]

showPath :: [Name] -> String
showPath path = "`" ++ intercalate "." ("storage" : path) ++ "`"
