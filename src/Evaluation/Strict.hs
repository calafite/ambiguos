{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-16
-- modified: 2026-12-23

module Evaluation.Strict (
    StrictValue (..),
    StrictEvalError (..),
    defaultByRunStepLimit,
    evalStrictClosed,
    renderStrictValue,
    renderStrictError,
) where

import AST (
    BindingKey,
    CaseBranch (..),
    Clause (..),
    Expression (..),
    Guard (..),
    GuardedRhs (..),
    Identifier (..),
    Literal (..),
    Pattern (..),
    PrimOp (..),
    Statement (..),
    Visibility (..),
    bindingKey,
 )
import Control.Monad (foldM)
import Control.Monad.Reader (ReaderT (..), ask, runReaderT)
import Control.Monad.State.Strict (StateT (..), get, put, runStateT)
import Control.Monad.Trans (lift)
import Data.Char (chr)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation.Primitive (isIOPrimOp, maxReferenceArrayLength, primitiveArity)
import LiteralSemantics (literalPatternMatches)
import PatternMatch (compileClauses)

data StrictValue
    = SValLit !Literal
    | SValCon !Identifier ![StrictValue]
    | SValClosure !Visibility !Identifier !Expression (Map BindingKey StrictValue)
    | SValPrimOp !PrimOp ![StrictValue]
    | SValPrimReflexivity ![StrictValue]
    | SValRefl !StrictValue !StrictValue
    | SValJ ![StrictValue]
    | SValArray ![StrictValue]
    | SValErased
    deriving (Eq, Show)

data StrictEvalError
    = StrictStepLimitExceeded !Int
    | StrictImpureIO !PrimOp
    | StrictUnboundVariable !Identifier
    | StrictNonExhaustiveCase !StrictValue
    | StrictRuntimeError !Text
    deriving (Eq, Show)

data StrictConfig = StrictConfig
    { strictStepLimit :: !Int
    , strictGlobals :: !(Map Identifier Expression)
    , strictConstructors :: !(Set Identifier)
    }

type StrictEnv = Map BindingKey StrictValue

-- | inserts a local binding by identity while preserving its display name.
insertStrictLocal :: Identifier -> StrictValue -> StrictEnv -> StrictEnv
insertStrictLocal name value = Map.insert (bindingKey name) value

type StrictM = ReaderT StrictConfig (StateT Int (Either StrictEvalError))

-- | supplies the default reduction budget for compile-time execution.
defaultByRunStepLimit :: Int
defaultByRunStepLimit = 1000000

{- | evaluates a closed expression with a bounded step budget and global inputs.
no caller-supplied run facts are accepted, so every nested proof claim is checked.
returns the value and consumed steps or the first strict evaluation failure.
-}
evalStrictClosed ::
    Int ->
    Map Identifier Expression ->
    Set Identifier ->
    Expression ->
    Either StrictEvalError (StrictValue, Int)
evalStrictClosed stepLimit defs ctorNames expr = do
    let allCtors = Set.union ctorNames (Set.fromList [Identifier "[]", Identifier ":"])
        cfg = StrictConfig stepLimit defs allCtors
    (val, remaining) <- runStateT (runReaderT (evalStrict Map.empty expr) cfg) stepLimit
    pure (val, stepLimit - remaining)

{- | consumes one unit of the configured evaluation budget.
fails with the configured limit when no fuel remains.
-}
tickStep :: StrictM ()
tickStep = do
    cfg <- ask
    fuel <- lift get
    if fuel <= 0
        then lift (lift (Left (StrictStepLimitExceeded (strictStepLimit cfg))))
        else lift (put (fuel - 1))

-- | raises a strict evaluation error in the evaluator stack.
throwStrict :: StrictEvalError -> StrictM a
throwStrict = lift . lift . Left

{- | retries with a fallback only when the primary computation is unbound.
the fallback starts with the fuel available before the primary attempt.
-}
catchStrictUnbound :: StrictM StrictValue -> StrictM StrictValue -> StrictM StrictValue
catchStrictUnbound primary fallback = ReaderT $ \cfg -> StateT $ \fuel ->
    case runStateT (runReaderT primary cfg) fuel of
        Left (StrictUnboundVariable _) -> runStateT (runReaderT fallback cfg) fuel
        other -> other

{- | evaluates an expression to a strict value in its lexical environment.
reflexivity erases its type argument and checked run evidence stays canonical;
erased values cannot decide case branches. failures retain strict error detail.
-}
evalStrict :: StrictEnv -> Expression -> StrictM StrictValue
evalStrict env expression = case unfoldStrictApp expression of
    (J, args)
        | length args >= 6 -> do
            tickStep
            let baseCase = snd (args !! 3)
            baseVal <- evalStrict env baseCase
            foldM (\fnVal (vis, arg) -> evalArgAndApply env vis fnVal arg) baseVal (drop 6 args)
    (Reflexivity, (Explicit, _) : args) -> evalStrictReflexivity env args
    _ -> case expression of
        Located _ inner -> evalStrict env inner
        Annotation term _ -> evalStrict env term
        Universe _ -> pure SValErased
        Pi{} -> pure SValErased
        PrimType _ -> pure SValErased
        Identity -> pure SValErased
        Reflexivity -> pure (SValPrimReflexivity [])
        VoidType -> pure SValErased
        ByRun boolExpr -> evalStrictByRun env boolExpr
        Abort -> pure SValErased
        J -> pure (SValJ [])
        Hole _ -> throwStrict (StrictRuntimeError "encountered unsolved hole during strict evaluation")
        MetaVar _ -> throwStrict (StrictRuntimeError "encountered unsolved metavariable during strict evaluation")
        Literal lit -> pure (SValLit lit)
        PrimOp op
            | isIOPrimOp op -> throwStrict (StrictImpureIO op)
            | otherwise -> pure (SValPrimOp op [])
        Lambda vis param _ body -> pure (SValClosure vis param body env)
        Let param _ defExpr body -> do
            defVal <- evalStrict env defExpr
            evalStrict (insertStrictLocal param defVal env) body
        Variable ident -> evalStrictVariable env ident
        Application vis fn arg -> do
            fnVal <- evalStrict env fn
            evalArgAndApply env vis fnVal arg
        Projection term field -> do
            targetVal <- evalStrict env term
            fnVal <- evalStrictVariable env field
            applyStrictValue fnVal targetVal
        RecordLiteral name fields -> do
            conVal <- evalStrictVariable env (Identifier ("mk" <> unIdentifier name))
            argVals <- mapM (evalStrict env . snd) fields
            foldM applyStrictValue conVal argVals
        Tuple [] -> pure (SValCon (Identifier "Unit") [])
        Tuple [single] -> evalStrict env single
        Tuple (firstExpr : restExprs) -> do
            firstVal <- evalStrict env firstExpr
            restVal <- evalStrict env (Tuple restExprs)
            pure (SValCon (Identifier "Pair") [firstVal, restVal])
        Case target _ branches -> do
            targetVal <- evalStrict env target
            tickStep
            evalStrictCase env targetVal branches

{- | applies a reflexivity spine without evaluating its erased type argument.
the endpoint and any later arguments still follow ordinary strict evaluation.
the result is a partial primitive or canonical reflexivity value.
-}
evalStrictReflexivity :: StrictEnv -> [(Visibility, Expression)] -> StrictM StrictValue
evalStrictReflexivity env args =
    foldM
        (\functionValue (visibility, argument) -> evalArgAndApply env visibility functionValue argument)
        (SValPrimReflexivity [SValErased])
        args

{- | evaluates by-run evidence only from a recorded fact or a true result.
recorded facts are already validated; all other bodies are checked on demand.
false or non-boolean bodies fail instead of fabricating proof evidence.
-}
evalStrictByRun :: StrictEnv -> Expression -> StrictM StrictValue
evalStrictByRun env boolExpr = do
    boolValue <- evalStrict env boolExpr
    case boolValue of
        SValCon (Identifier "True") [] -> pure canonicalEvidence
        other ->
            throwStrict
                ( StrictRuntimeError
                    ("byRun body did not evaluate to True: " <> renderStrictValue other)
                )
  where
    canonicalEvidence = SValRefl SValErased (SValCon (Identifier "True") [])

{- | resolves a local binding before checking constructors and global definitions.
local lookup is by typed identity; failures retain the source-facing name.
-}
evalStrictVariable :: StrictEnv -> Identifier -> StrictM StrictValue
evalStrictVariable env ident = case Map.lookup (bindingKey ident) env of
    Just val -> pure val
    Nothing -> do
        cfg <- ask
        if Set.member ident (strictConstructors cfg)
            then pure (SValCon ident [])
            else case Map.lookup ident (strictGlobals cfg) of
                Just defExpr -> do
                    tickStep
                    evalStrict Map.empty defExpr
                Nothing -> throwStrict (StrictUnboundVariable ident)

-- | evaluates an argument according to visibility and applies its function.
evalArgAndApply :: StrictEnv -> Visibility -> StrictValue -> Expression -> StrictM StrictValue
evalArgAndApply env vis fnVal arg = do
    argVal <- case vis of
        Implicit -> catchStrictUnbound (evalStrict env arg) (pure SValErased)
        _ -> evalStrict env arg
    applyStrictWithVisibility vis fnVal argVal

-- | applies a value with explicit visibility.
applyStrictValue :: StrictValue -> StrictValue -> StrictM StrictValue
applyStrictValue = applyStrictWithVisibility Explicit

{- | applies closures, constructors, and primitive values with visibility rules.
closure environments are extended by the parameter's typed local key.
-}
applyStrictWithVisibility :: Visibility -> StrictValue -> StrictValue -> StrictM StrictValue
applyStrictWithVisibility vis fnVal argVal = case fnVal of
    SValClosure _ param body closureEnv -> do
        tickStep
        evalStrict (insertStrictLocal param argVal closureEnv) body
    SValCon con args
        | vis == Explicit -> pure (SValCon con (args ++ [argVal]))
        | otherwise -> pure (SValCon con args)
    SValPrimOp op args -> do
        let updatedArgs = args ++ [argVal]
        if length updatedArgs == primitiveArity op
            then do
                tickStep
                applyStrictPrimOp op updatedArgs
            else pure (SValPrimOp op updatedArgs)
    SValPrimReflexivity args -> do
        let updatedArgs = args ++ [argVal]
        case updatedArgs of
            [typeA, x] -> pure (SValRefl typeA x)
            _ -> pure (SValPrimReflexivity updatedArgs)
    SValJ args -> do
        let updatedArgs = args ++ [argVal]
        if length updatedArgs == 6
            then do
                tickStep
                pure (updatedArgs !! 3)
            else pure (SValJ updatedArgs)
    SValErased -> pure SValErased
    _ -> throwStrict (StrictRuntimeError ("cannot apply non-function value: " <> renderStrictValue fnVal))

-- | separates a left-associated application into its head and ordered spine.
unfoldStrictApp :: Expression -> (Expression, [(Visibility, Expression)])
unfoldStrictApp = go []
  where
    go acc expr = case stripAnnLoc expr of
        Application vis fn arg -> go ((vis, arg) : acc) fn
        other -> (other, acc)

-- | removes source locations and annotations before structural inspection.
stripAnnLoc :: Expression -> Expression
stripAnnLoc (Located _ inner) = stripAnnLoc inner
stripAnnLoc (Annotation inner _) = stripAnnLoc inner
stripAnnLoc expr = expr

{- | selects the first matching case branch and evaluates its guards and body.
an absent value cannot select a branch; recursive data patterns reject erased
fields before a later fallback can observe them as a mismatch.
-}
evalStrictCase :: StrictEnv -> StrictValue -> [CaseBranch] -> StrictM StrictValue
evalStrictCase _ targetVal [] = throwStrict (StrictNonExhaustiveCase targetVal)
evalStrictCase env targetVal (CaseBranch pat rhss wheres : rest) = do
    matchResult <- matchStrictPattern pat targetVal
    case matchResult of
        Nothing -> evalStrictCase env targetVal rest
        Just bindings -> do
            let envWithBindings = foldr (uncurry insertStrictLocal) env bindings
            envWithWheres <- bindStrictWheres envWithBindings wheres
            mResult <- evalStrictGuards envWithWheres rhss
            case mResult of
                Just result -> pure result
                Nothing -> evalStrictCase env targetVal rest

-- | evaluates local declarations and ties recursive function groups.
bindStrictWheres :: StrictEnv -> [Statement] -> StrictM StrictEnv
bindStrictWheres env [] = pure env
bindStrictWheres env stmts = go env stmts
  where
    go curEnv [] = pure curEnv
    go curEnv remaining =
        let (fnItems, restAfterFns) = spanFunctionWheres remaining
         in if not (null fnItems)
                then
                    let knottedEnv =
                            foldl
                                (\acc (n, vis, p, b) -> insertStrictLocal n (SValClosure vis p b knottedEnv) acc)
                                curEnv
                                fnItems
                     in go knottedEnv restAfterFns
                else case remaining of
                    Definition _ name _ defExpr : rest -> do
                        val <- evalStrict curEnv defExpr
                        go (insertStrictLocal name val curEnv) rest
                    FunctionDefinition _ name mType clauses : rest -> do
                        val <- evalStrict curEnv (compileClauses mType clauses)
                        go (insertStrictLocal name val curEnv) rest
                    FunctionClause clause : rest -> do
                        val <- evalStrict curEnv (compileClauses Nothing [clause])
                        go (insertStrictLocal (clauseName clause) val curEnv) rest
                    _ : rest -> go curEnv rest

    spanFunctionWheres [] = ([], [])
    spanFunctionWheres (stmt : rest) = case asFunctionWhere stmt of
        Just item ->
            let (more, tailStmts) = spanFunctionWheres rest
             in (item : more, tailStmts)
        Nothing -> ([], stmt : rest)

    asFunctionWhere (Definition _ name _ defExpr) = case stripAnnLoc defExpr of
        Lambda vis param _ body -> Just (name, vis, param, body)
        _ -> Nothing
    asFunctionWhere (FunctionDefinition _ name mType clauses) = case stripAnnLoc (compileClauses mType clauses) of
        Lambda vis param _ body -> Just (name, vis, param, body)
        _ -> Nothing
    asFunctionWhere (FunctionClause clause) = case stripAnnLoc (compileClauses Nothing [clause]) of
        Lambda vis param _ body -> Just (clauseName clause, vis, param, body)
        _ -> Nothing
    asFunctionWhere _ = Nothing

{- | checks guarded right-hand sides in order and returns the first result.
pattern guards use the same fail-closed erased-value rules as case branches.
-}
evalStrictGuards :: StrictEnv -> [GuardedRhs] -> StrictM (Maybe StrictValue)
evalStrictGuards _ [] = pure Nothing
evalStrictGuards env (GuardedRhs guards body : rest) = do
    mGuardEnv <- evalGuards env guards
    case mGuardEnv of
        Just finalEnv -> Just <$> evalStrict finalEnv body
        Nothing -> evalStrictGuards env rest
  where
    evalGuards curEnv [] = pure (Just curEnv)
    evalGuards curEnv (BoolGuard cond : gs) = do
        condVal <- evalStrict curEnv cond
        case condVal of
            SValCon (Identifier "True") [] -> evalGuards curEnv gs
            SValCon (Identifier "False") [] -> pure Nothing
            _ -> throwStrict (StrictRuntimeError ("expected Bool in guard, got: " <> renderStrictValue condVal))
    evalGuards curEnv (PatGuard pat gExpr : gs) = do
        gVal <- evalStrict curEnv gExpr
        matchResult <- matchStrictPattern pat gVal
        case matchResult of
            Just bindings -> evalGuards (foldr (uncurry insertStrictLocal) curEnv bindings) gs
            Nothing -> pure Nothing

{- | rejects matching an absent top-level value and delegates known values to
the recursive matcher. ignored erased fields remain legal inside real data.
-}
matchStrictPattern :: Pattern -> StrictValue -> StrictM (Maybe [(Identifier, StrictValue)])
matchStrictPattern _ SValErased = throwStrict strictErasedMatchError
matchStrictPattern pat value = either throwStrict pure (tryMatchStrict pat value)

strictErasedMatchError :: StrictEvalError
strictErasedMatchError = StrictRuntimeError "cannot inspect an erased value during strict evaluation"

{- | matches a strict value and returns bindings with their resolved identities.
constructor and literal checks on erased fields fail instead of enabling a
later fallback branch to observe absence as a data mismatch.
-}
tryMatchStrict :: Pattern -> StrictValue -> Either StrictEvalError (Maybe [(Identifier, StrictValue)])
tryMatchStrict pat value = case pat of
    PatWild -> pure (Just [])
    PatVar name -> pure (Just [(name, value)])
    PatAs name inner -> do
        matchResult <- tryMatchStrict inner value
        pure (((name, value) :) <$> matchResult)
    PatLit (LitString expectedText) -> case value of
        SValErased -> Left strictErasedMatchError
        _ -> case strictValueToText value of
            Just actualText | expectedText == actualText -> pure (Just [])
            _ -> pure Nothing
    PatLit lit -> case value of
        SValErased -> Left strictErasedMatchError
        SValLit actualLit | literalPatternMatches lit actualLit -> pure (Just [])
        _ -> pure Nothing
    PatCon con pats -> case (con, pats, value) of
        (_, _, SValErased) -> Left strictErasedMatchError
        (Identifier "[]", [], SValLit (LitString s))
            | Text.null s -> pure (Just [])
            | otherwise -> pure Nothing
        (Identifier ":", [headPat, tailPat], SValLit (LitString s)) ->
            case Text.uncons s of
                Just (c, rest) ->
                    zipMatchStrict [headPat, tailPat] [SValLit (LitChar c), SValLit (LitString rest)]
                Nothing -> pure Nothing
        (Identifier "Refl", _, SValRefl typeA x)
            | null pats -> pure (Just [])
            | length pats == 2 -> zipMatchStrict pats [typeA, x]
            | otherwise -> pure Nothing
        (_, _, SValCon actualCon args)
            | actualCon == con && length args == length pats -> zipMatchStrict pats args
            | otherwise -> pure Nothing
        _ -> pure Nothing
    PatTuple [] -> case value of
        SValErased -> Left strictErasedMatchError
        SValCon (Identifier "Unit") [] -> pure (Just [])
        _ -> pure Nothing
    PatTuple [single] -> tryMatchStrict single value
    PatTuple (firstPat : restPats) ->
        let tailPat = case restPats of
                [nextPat] -> nextPat
                _ -> PatTuple restPats
         in case value of
                SValErased -> Left strictErasedMatchError
                SValCon (Identifier "Pair") [firstValue, tailValue] -> zipMatchStrict [firstPat, tailPat] [firstValue, tailValue]
                _ -> pure Nothing
    PatList [] -> tryMatchStrict (PatCon (Identifier "[]") []) value
    PatList (firstPat : restPats) ->
        tryMatchStrict (PatCon (Identifier ":") [firstPat, PatList restPats]) value

{- | matches parallel pattern and value lists when their lengths agree.
recursive erased-field failures propagate without trying sibling branches.
-}
zipMatchStrict :: [Pattern] -> [StrictValue] -> Either StrictEvalError (Maybe [(Identifier, StrictValue)])
zipMatchStrict [] [] = pure (Just [])
zipMatchStrict (firstPattern : restPatterns) (firstValue : restValues) = do
    firstResult <- tryMatchStrict firstPattern firstValue
    case firstResult of
        Nothing -> pure Nothing
        Just firstBindings -> do
            restResult <- zipMatchStrict restPatterns restValues
            pure ((firstBindings ++) <$> restResult)
zipMatchStrict _ _ = pure Nothing

-- | executes a saturated primitive operation or rejects unsupported input.
applyStrictPrimOp :: PrimOp -> [StrictValue] -> StrictM StrictValue
applyStrictPrimOp operation args
    | isIOPrimOp operation = throwStrict (StrictImpureIO operation)
    | otherwise = case (operation, args) of
        (NatToInt, [natVal]) -> case strictNatToInteger natVal of
            Just n -> pure (SValLit (LitInt n))
            Nothing -> throwStrict (StrictRuntimeError "primNatToInt: expected Nat")
        (IntNeg, [SValLit (LitInt a)]) -> pure (SValLit (LitInt (-a)))
        (IntDiv, [SValLit (LitInt _), SValLit (LitInt 0)]) ->
            throwStrict (StrictRuntimeError "primIntDiv: division by zero")
        (IntMod, [SValLit (LitInt _), SValLit (LitInt 0)]) ->
            throwStrict (StrictRuntimeError "primIntMod: division by zero")
        (IntPow, [SValLit (LitInt _), SValLit (LitInt b)])
            | b < 0 ->
                throwStrict (StrictRuntimeError "primIntPow: negative exponent")
        (_, [SValLit (LitInt a), SValLit (LitInt b)])
            | Just result <- intBinaryStrict operation a b -> pure result
        (IntFold, [_ty, SValLit (LitInt n), z, step]) ->
            let loop i acc
                    | i >= n = pure acc
                    | otherwise = do
                        tickStep
                        applied <- applyStrictValue step (SValLit (LitInt i))
                        nextAcc <- applyStrictValue applied acc
                        loop (i + 1) nextAcc
             in if n <= 0 then pure z else loop 0 z
        (BoolEq, [SValCon (Identifier "True") [], SValCon (Identifier "True") []]) -> pure (boolVal True)
        (BoolEq, [SValCon (Identifier "False") [], SValCon (Identifier "False") []]) -> pure (boolVal True)
        (BoolEq, [SValCon (Identifier "True") [], SValCon (Identifier "False") []]) -> pure (boolVal False)
        (BoolEq, [SValCon (Identifier "False") [], SValCon (Identifier "True") []]) -> pure (boolVal False)
        (_, [SValLit (LitFloat a), SValLit (LitFloat b)])
            | Just result <- floatBinaryStrict operation a b -> pure result
        (_, [SValLit (LitFloat a)])
            | Just result <- floatUnaryStrict operation a -> pure result
        (IntToFloat, [SValLit (LitInt a)]) -> pure (SValLit (LitFloat (fromInteger a)))
        (FloatToInt, [SValLit (LitFloat a)])
            | isNaN a || isInfinite a -> throwStrict (StrictRuntimeError "primFloatToInt: non-finite Float")
            | otherwise -> pure (SValLit (LitInt (round a)))
        (FloatTruncate, [SValLit (LitFloat a)])
            | isNaN a || isInfinite a -> throwStrict (StrictRuntimeError "primFloatTruncate: non-finite Float")
            | otherwise -> pure (SValLit (LitInt (truncate a)))
        (CharEq, [SValLit (LitChar a), SValLit (LitChar b)]) -> pure (boolVal (a == b))
        (CharToInt, [SValLit (LitChar c)]) -> pure (SValLit (LitInt (fromIntegral (fromEnum c))))
        (IntToChar, [SValLit (LitInt n)])
            | n >= 0 && n <= 0x10FFFF -> pure (SValLit (LitChar (chr (fromInteger n))))
            | otherwise -> throwStrict (StrictRuntimeError "primIntToChar: code point out of range")
        (IntToString, [SValLit (LitInt n)]) -> pure (SValLit (LitString (Text.pack (show n))))
        (FloatToString, [SValLit (LitFloat n)]) -> pure (SValLit (LitString (Text.pack (show n))))
        (CharToString, [SValLit (LitChar c)]) -> pure (SValLit (LitString (Text.singleton c)))
        (StringAppend, [a, b])
            | Just sa <- strictValueToText a
            , Just sb <- strictValueToText b ->
                pure (SValLit (LitString (sa <> sb)))
        (StringEq, [a, b])
            | Just sa <- strictValueToText a
            , Just sb <- strictValueToText b ->
                pure (boolVal (sa == sb))
        (StringLength, [a])
            | Just sa <- strictValueToText a ->
                pure (SValLit (LitInt (fromIntegral (Text.length sa))))
        (StringIndex, [a, SValLit (LitInt idx)])
            | Just sa <- strictValueToText a ->
                if idx >= 0 && idx < fromIntegral (Text.length sa)
                    then pure (SValCon (Identifier "Just") [SValLit (LitChar (Text.index sa (fromInteger idx)))])
                    else pure (SValCon (Identifier "Nothing") [])
        (StringSlice, [a, SValLit (LitInt start)])
            | Just sa <- strictValueToText a ->
                pure (SValLit (LitString (Text.drop (fromInteger (min (fromIntegral (Text.length sa)) (max 0 start))) sa)))
        (StringToList, [a])
            | Just sa <- strictValueToText a ->
                pure (textToStrictList sa)
        (ListToString, [a])
            | Just sa <- strictValueToText a ->
                pure (SValLit (LitString sa))
        (ArrayNew, [_ty, SValLit (LitInt n), initial])
            | n >= 0 && n <= maxReferenceArrayLength ->
                pure (SValArray (replicate (fromInteger n) initial))
            | otherwise ->
                throwStrict (StrictRuntimeError "primArrayNew: array length out of bounds")
        (ArrayLength, [_ty, SValArray elems]) ->
            pure (SValLit (LitInt (fromIntegral (length elems))))
        (ArrayGet, [_ty, SValArray elems, SValLit (LitInt idx)])
            | idx >= 0 && idx < fromIntegral (length elems) ->
                pure (elems !! fromInteger idx)
            | otherwise ->
                throwStrict (StrictRuntimeError "primArrayGet: index out of bounds")
        (ArraySet, [_ty, SValArray elems, SValLit (LitInt idx), replacement])
            | idx >= 0 && idx < fromIntegral (length elems) ->
                let (before, after) = splitAt (fromInteger idx) elems
                 in case after of
                        _ : rest -> pure (SValArray (before ++ replacement : rest))
                        [] -> throwStrict (StrictRuntimeError "primArraySet: index out of bounds")
            | otherwise ->
                throwStrict (StrictRuntimeError "primArraySet: index out of bounds")
        _ -> throwStrict (StrictRuntimeError ("invalid arguments to primitive " <> Text.pack (show operation)))
  where
    boolVal True = SValCon (Identifier "True") []
    boolVal False = SValCon (Identifier "False") []
    intBinaryStrict op a b = case op of
        IntAdd -> Just (SValLit (LitInt (a + b)))
        IntSub -> Just (SValLit (LitInt (a - b)))
        IntMul -> Just (SValLit (LitInt (a * b)))
        IntDiv -> Just (SValLit (LitInt (a `div` b)))
        IntMod -> Just (SValLit (LitInt (a `mod` b)))
        IntPow -> Just (SValLit (LitInt (a ^ b)))
        IntEq -> Just (boolVal (a == b))
        IntNeq -> Just (boolVal (a /= b))
        IntLt -> Just (boolVal (a < b))
        IntLe -> Just (boolVal (a <= b))
        IntGt -> Just (boolVal (a > b))
        IntGe -> Just (boolVal (a >= b))
        _ -> Nothing
    floatBinaryStrict op a b = case op of
        FloatAdd -> Just (SValLit (LitFloat (a + b)))
        FloatSub -> Just (SValLit (LitFloat (a - b)))
        FloatMul -> Just (SValLit (LitFloat (a * b)))
        FloatDiv -> Just (SValLit (LitFloat (a / b)))
        FloatEq -> Just (boolVal (a == b))
        FloatLt -> Just (boolVal (a < b))
        FloatLe -> Just (boolVal (a <= b))
        FloatGt -> Just (boolVal (a > b))
        FloatGe -> Just (boolVal (a >= b))
        _ -> Nothing
    floatUnaryStrict op a = case op of
        FloatNeg -> Just (SValLit (LitFloat (-a)))
        FloatSqrt -> Just (SValLit (LitFloat (sqrt a)))
        FloatSin -> Just (SValLit (LitFloat (sin a)))
        FloatCos -> Just (SValLit (LitFloat (cos a)))
        FloatExp -> Just (SValLit (LitFloat (exp a)))
        FloatLog -> Just (SValLit (LitFloat (log a)))
        _ -> Nothing
    strictNatToInteger val = case val of
        SValCon (Identifier "Zero") [] -> Just 0
        SValCon (Identifier "Succ") [n] -> (+ 1) <$> strictNatToInteger n
        _ -> Nothing
    textToStrictList =
        Text.foldr
            (\c rest -> SValCon (Identifier ":") [SValLit (LitChar c), rest])
            (SValCon (Identifier "[]") [])

-- | extracts text from strict strings and character lists.
strictValueToText :: StrictValue -> Maybe Text
strictValueToText val = case val of
    SValLit (LitString s) -> Just s
    SValCon (Identifier "[]") [] -> Just Text.empty
    SValCon (Identifier ":") [SValLit (LitChar c), rest] ->
        Text.cons c <$> strictValueToText rest
    _ -> Nothing

-- | renders a strict value for diagnostics.
renderStrictValue :: StrictValue -> Text
renderStrictValue val = case val of
    SValLit (LitInt n) -> Text.pack (show n)
    SValLit (LitFloat n) -> Text.pack (show n)
    SValLit (LitChar c) -> Text.pack (show c)
    SValLit (LitString s) -> Text.pack (show s)
    SValCon (Identifier name) [] -> name
    SValCon (Identifier name) args -> name <> " " <> Text.unwords (map renderAtom args)
    SValClosure{} -> "<function>"
    SValPrimOp op _ -> "prim" <> Text.pack (show op)
    SValPrimReflexivity [] -> "Refl"
    SValPrimReflexivity args -> "Refl " <> Text.unwords (map renderAtom args)
    SValRefl a x -> "Refl " <> renderAtom a <> " " <> renderAtom x
    SValJ _ -> "J"
    SValArray elems -> "[" <> Text.intercalate ", " (map renderStrictValue elems) <> "]"
    SValErased -> "<erased>"
  where
    renderAtom v@(SValCon _ (_ : _)) = "(" <> renderStrictValue v <> ")"
    renderAtom v@(SValRefl{}) = "(" <> renderStrictValue v <> ")"
    renderAtom v = renderStrictValue v

-- | renders strict evaluation failures with their useful source details.
renderStrictError :: StrictEvalError -> Text
renderStrictError err = case err of
    StrictStepLimitExceeded limit -> "step limit exceeded (" <> Text.pack (show limit) <> " steps)"
    StrictImpureIO op -> "impure IO primitive '" <> Text.pack (show op) <> "'"
    StrictUnboundVariable (Identifier name) -> "unbound variable '" <> name <> "'"
    StrictNonExhaustiveCase val -> "non-exhaustive case match on " <> renderStrictValue val
    StrictRuntimeError msg -> msg
