{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}

-- author: Walter Linhares
-- created: 2026-12-16
-- modified: 2026-12-26

module Evaluation.Strict (
    StrictValue (..),
    StrictEvalError (..),
    StrictErasure (..),
    ParameterRelevance (..),
    StrictCost (..),
    noStrictErasure,
    proofBinderMarker,
    defaultByRunStepLimit,
    evalStrictClosed,
    evalStrictClosedErased,
    evalStrictClosedCounted,
    renderStrictValue,
    renderStrictError,
) where

import AST (
    AccessConstant (..),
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
    QuotientConstant (..),
    Statement (..),
    Visibility (..),
    accessArity,
    accessName,
    bindingKey,
    explicitPatterns,
    hiddenPatternNames,
    quotientArity,
    quotientName,
 )
import Control.Monad (foldM)
import Control.Monad.Reader (ReaderT (..), ask, asks, runReaderT)
import Control.Monad.State.Strict (StateT (..), gets, modify', runStateT)
import Control.Monad.Trans (lift)
import Data.Map.Strict (Map)
import qualified Data.Map.Lazy as LazyMap
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation.Primitive (isIOPrimOp, maxReferenceArrayLength, primitiveArity)
import FloatLiteral (pattern Ieee)
import LiteralSemantics (characterFromCode, literalPatternMatches, powerWithinBounds, productWithinBounds)
import PatternMatch (compileClauses, noKnownGuard)

data StrictValue
    = SValLit !Literal
    | SValCon !Identifier ![StrictValue]
    | SValClosure !Visibility !Identifier !ParameterRelevance !Expression (Map BindingKey StrictValue)
    | SValPrimOp !PrimOp ![StrictValue]
    | SValPrimReflexivity ![StrictValue]
    | SValRefl !StrictValue !StrictValue
    | SValJ ![StrictValue]
    | SValQuotient !QuotientConstant ![StrictValue]
    | SValAccessFix ![StrictValue]
    | SValAccessRec !StrictValue ![StrictValue]
    | SValArray ![StrictValue]
    | SValErased
    | SValProof
    | SValFixedField
    deriving (Eq, Show)

{- | whether a function parameter carries a value or a proof.
a proof parameter is never given an evaluated argument.
-}
data ParameterRelevance
    = RelevantParameter
    | ProofParameter
    deriving (Eq, Show)

{- | what the checker knows about proofs, decided by the sort of each type.
the evaluator never reads a type itself. it asks about names and constructors,
and it lets the checker rewrite an expression so that every binder whose written
type is a proposition carries the proof marker instead of that type. an unknown
answer is always no.
-}
data StrictErasure = StrictErasure
    { erasureNameIsProof :: Identifier -> Bool
    , erasureNameIsType :: Identifier -> Bool
    , erasureMarkProofs :: Expression -> Expression
    , erasureConstructorFields :: Identifier -> [Bool]
    , erasureSoleConstructor :: Identifier -> Bool
    , erasureSkipReflexivity :: Bool
    }

{- | the written type of a binder that holds a proof.
the checker puts it in place of a proposition and no source text can spell it.
-}
proofBinderMarker :: Expression
proofBinderMarker = Variable (Identifier "proof#")

data StrictEvalError
    = StrictStepLimitExceeded !Int
    | StrictImpureIO !PrimOp
    | StrictUnboundVariable !Identifier
    | StrictNonExhaustiveCase !StrictValue
    | StrictFixedFieldRead !Identifier
    | StrictCyclicGlobal !Identifier
    | StrictRuntimeError !Text
    deriving (Eq, Show)

data StrictConfig = StrictConfig
    { strictStepLimit :: !Int
    , strictGlobals :: !(Map Identifier Expression)
    , strictConstructors :: !(Set Identifier)
    , strictErasure :: StrictErasure
    }

type StrictEnv = Map BindingKey StrictValue

-- | inserts a local binding by identity while preserving its display name.
insertStrictLocal :: Identifier -> StrictValue -> StrictEnv -> StrictEnv
insertStrictLocal name value = Map.insert (bindingKey name) value

{- | what a run remembers about a global definition.
a global is evaluated once per run. while its body is being evaluated it is in
progress, and reading it again then is a cycle. a finished global keeps its value
and the number of steps an evaluation without sharing would have spent on its body.
-}
data SharedGlobal
    = GlobalInProgress
    | GlobalFinished !StrictValue !Integer

{- | the mutable part of one run: the remaining fuel, the steps a run without
sharing would have taken, and the globals evaluated so far. a fresh run starts
with no global evaluated, so two runs never share a value.
-}
data StrictState = StrictState
    { stateFuel :: !Int
    , stateUnsharedSteps :: !Integer
    , stateGlobals :: !(Map Identifier SharedGlobal)
    }

{- | what a finished run cost.
the work is the number of steps the run really took and is what the budget limits.
the unshared steps are the steps the same run would take if every use of a global
evaluated it again; they can be far larger than the work, so they are an integer.
-}
data StrictCost = StrictCost
    { strictWork :: !Int
    , strictUnsharedSteps :: !Integer
    }
    deriving (Eq, Show)

type StrictM = ReaderT StrictConfig (StateT StrictState (Either StrictEvalError))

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
evalStrictClosed = evalStrictClosedErased noStrictErasure

{- | the erasure that knows no proofs, so every value is evaluated.
callers without a checked context use it and keep the plain behaviour.
-}
noStrictErasure :: StrictErasure
noStrictErasure =
    StrictErasure
        { erasureNameIsProof = const False
        , erasureNameIsType = const False
        , erasureMarkProofs = id
        , erasureConstructorFields = const []
        , erasureSoleConstructor = const False
        , erasureSkipReflexivity = False
        }

{- | evaluates a closed expression and never evaluates what the erasure calls a proof.
a proof named by a global, written as a parameter or let type, or stored in a
constructor field becomes the proof value, so a proof that loops or fails is
never run. every other rule is the one of the plain entry point.
-}
evalStrictClosedErased ::
    StrictErasure ->
    Int ->
    Map Identifier Expression ->
    Set Identifier ->
    Expression ->
    Either StrictEvalError (StrictValue, Int)
evalStrictClosedErased erasure stepLimit defs ctorNames expr =
    fmap (fmap strictWork) (evalStrictClosedCounted erasure stepLimit defs ctorNames expr)

{- | evaluates like the erased entry point and reports both step counts.
the work is limited by the budget and stays small when a global is used often.
the unshared count is what a run that evaluates a global at every use would have
spent, which is the number the finite unrolling argument of a byRun fact is about.
-}
evalStrictClosedCounted ::
    StrictErasure ->
    Int ->
    Map Identifier Expression ->
    Set Identifier ->
    Expression ->
    Either StrictEvalError (StrictValue, StrictCost)
evalStrictClosedCounted erasure stepLimit defs ctorNames expr = do
    let allCtors = Set.union ctorNames (Set.fromList [Identifier "[]", Identifier ":"])
        markedDefs = LazyMap.map (erasureMarkProofs erasure) defs
        cfg = StrictConfig stepLimit markedDefs allCtors erasure
        start = StrictState stepLimit 0 Map.empty
    (val, final) <- runStateT (runReaderT (evalStrict Map.empty (erasureMarkProofs erasure expr)) cfg) start
    pure (val, StrictCost (stepLimit - stateFuel final) (stateUnsharedSteps final))

{- | consumes one unit of the configured evaluation budget.
fails with the configured limit when no fuel remains. the step also counts as one
step of a run without sharing.
-}
tickStep :: StrictM ()
tickStep = do
    cfg <- ask
    fuel <- lift (gets stateFuel)
    if fuel <= 0
        then lift (lift (Left (StrictStepLimitExceeded (strictStepLimit cfg))))
        else lift (modify' (\state -> state{stateFuel = fuel - 1, stateUnsharedSteps = stateUnsharedSteps state + 1}))

-- | raises a strict evaluation error in the evaluator stack.
throwStrict :: StrictEvalError -> StrictM a
throwStrict = lift . lift . Left

{- | retries with a fallback only when the primary computation is unbound or
reads a data field that a proof does not keep. the fallback starts with the fuel,
the step count and the evaluated globals of the moment before the primary attempt.
-}
catchStrictUnavailable :: StrictM StrictValue -> StrictM StrictValue -> StrictM StrictValue
catchStrictUnavailable primary fallback = ReaderT $ \cfg -> StateT $ \before ->
    case runStateT (runReaderT primary cfg) before of
        Left (StrictUnboundVariable _) -> runStateT (runReaderT fallback cfg) before
        Left (StrictFixedFieldRead _) -> runStateT (runReaderT fallback cfg) before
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
        Quotient constant -> pure (strictQuotientHead constant)
        Axiom _ -> pure SValProof
        Access AccessFix -> pure (SValAccessFix [])
        Access AccessFixEq -> pure SValProof
        Hole _ -> throwStrict (StrictRuntimeError "encountered unsolved hole during strict evaluation")
        MetaVar _ -> throwStrict (StrictRuntimeError "encountered unsolved metavariable during strict evaluation")
        Literal lit -> pure (SValLit lit)
        PrimOp op
            | isIOPrimOp op -> throwStrict (StrictImpureIO op)
            | otherwise -> pure (SValPrimOp op [])
        Lambda vis param domain body -> pure (SValClosure vis param (parameterRelevance domain) body env)
        Let param annotation defExpr body -> do
            defVal <- evalLetDefinition env annotation defExpr
            evalStrict (insertStrictLocal param defVal env) body
        Variable ident -> evalStrictVariable env ident
        Application vis fn arg -> do
            fnVal <- evalStrict env fn
            evalArgAndApply env vis fnVal arg
        Projection term field -> do
            fnVal <- evalStrictVariable env field
            evalArgAndApply env Explicit fnVal term
        RecordLiteral name fields -> do
            conVal <- evalStrictVariable env (Identifier ("mk" <> unIdentifier name))
            foldM (\fnVal (_, field) -> evalArgAndApply env Explicit fnVal field) conVal fields
        Tuple [] -> pure (SValCon (Identifier "Unit") [])
        Tuple [single] -> evalStrict env single
        Tuple (firstExpr : restExprs) -> do
            firstVal <- evalStrict env firstExpr
            restVal <- evalStrict env (Tuple restExprs)
            pure (SValCon (Identifier "Pair") [firstVal, restVal])
        Case target _ branches -> do
            erasure <- asks strictErasure
            targetVal <-
                if skipsProofTarget erasure branches
                    then pure SValProof
                    else evalStrict env target
            tickStep
            evalStrictCase env targetVal branches

{- | tells whether a case expression has one branch that matches reflexivity or
the sole constructor of a proposition, so the scrutinee is a proof that the run
never inspects.
-}
skipsProofTarget :: StrictErasure -> [CaseBranch] -> Bool
skipsProofTarget erasure [CaseBranch pat _ _] = isSoleProofPattern erasure pat
skipsProofTarget _ _ = False

{- | tells whether a pattern matches reflexivity or a sole proof constructor.
an as-pattern unwraps to its inner pattern because it binds the proof itself.
-}
isSoleProofPattern :: StrictErasure -> Pattern -> Bool
isSoleProofPattern erasure pat = case pat of
    PatAs _ inner -> isSoleProofPattern erasure inner
    PatCon con arguments ->
        let pats = explicitPatterns arguments
         in (con == Identifier "Refl" && erasureSkipReflexivity erasure && length pats `elem` [0, 2])
                || (erasureSoleConstructor erasure con && length pats == length (erasureConstructorFields erasure con))
    _ -> False

{- | reads whether a written parameter type is the proof marker.
a missing type, or one the checker did not show to be a proposition, keeps its
argument computational.
-}
parameterRelevance :: Maybe Expression -> ParameterRelevance
parameterRelevance domain
    | domain == Just proofBinderMarker = ProofParameter
    | otherwise = RelevantParameter

{- | evaluates the definition of a let binding unless its written type is a proposition
or a universe. a proof definition is not run: the name is bound to the proof value.
a definition of a type is not run either: the name is bound to the erased type value.
-}
evalLetDefinition :: StrictEnv -> Maybe Expression -> Expression -> StrictM StrictValue
evalLetDefinition env annotation definition
    | annotation == Just proofBinderMarker = pure SValProof
    | Just (Universe _) <- annotation = pure SValErased
    | otherwise = evalStrict env definition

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

{- | evaluates a variable; the proof marker stands for a proof and is never looked up.
the checker puts it where a proof must not be evaluated, such as the element of a class
of a proposition, and no source text can spell it.
-}
evalStrictVariable :: StrictEnv -> Identifier -> StrictM StrictValue
evalStrictVariable env ident
    | Variable ident == proofBinderMarker = pure SValProof
    | otherwise = evalBoundVariable env ident

{- | resolves a local binding before checking constructors and global definitions.
local lookup is by typed identity; failures retain the source-facing name.
-}
evalBoundVariable :: StrictEnv -> Identifier -> StrictM StrictValue
evalBoundVariable env ident = case Map.lookup (bindingKey ident) env of
    Just SValFixedField -> throwStrict (StrictFixedFieldRead ident)
    Just val -> pure val
    Nothing -> do
        cfg <- ask
        if erasureNameIsProof (strictErasure cfg) ident
            then pure SValProof
            else
                if Set.member ident (strictConstructors cfg)
                    then pure (SValCon ident [])
                    else case Map.lookup ident (strictGlobals cfg) of
                        Just defExpr -> evalSharedGlobal ident defExpr
                        Nothing
                            | erasureNameIsType (strictErasure cfg) ident -> pure SValErased
                            | otherwise -> throwStrict (StrictUnboundVariable ident)

{- | reads a global definition, evaluating its body at most once per run.
every read takes one step, so a recursion through globals still ends at the budget.
the body is evaluated in an empty environment, so its value does not depend on
where it is read. a function is shared as its closure and is applied as usual.
a read of a global whose body is still being evaluated is a cycle and fails.
a read of a finished global adds the steps its body took to the unshared count only,
which keeps that count equal to what a run without sharing would have spent.
-}
evalSharedGlobal :: Identifier -> Expression -> StrictM StrictValue
evalSharedGlobal ident definition = do
    tickStep
    shared <- lift (gets (Map.lookup ident . stateGlobals))
    case shared of
        Just GlobalInProgress -> throwStrict (StrictCyclicGlobal ident)
        Just (GlobalFinished value bodySteps) -> do
            lift (modify' (\state -> state{stateUnsharedSteps = stateUnsharedSteps state + bodySteps}))
            pure value
        Nothing -> do
            lift (modify' (\state -> state{stateGlobals = Map.insert ident GlobalInProgress (stateGlobals state)}))
            stepsBefore <- lift (gets stateUnsharedSteps)
            value <- evalStrict Map.empty definition
            stepsAfter <- lift (gets stateUnsharedSteps)
            lift (modify' (\state -> state{stateGlobals = Map.insert ident (GlobalFinished value (stepsAfter - stepsBefore)) (stateGlobals state)}))
            pure value

{- | evaluates an argument according to visibility and applies its function.
an argument the function cannot use is never evaluated: a proof parameter, a
proof field of a constructor, an implicit argument of a constructor, and any
argument of an erased function. the proof value stands in for it instead.
-}
evalArgAndApply :: StrictEnv -> Visibility -> StrictValue -> Expression -> StrictM StrictValue
evalArgAndApply env vis fnVal arg = do
    erasure <- asks strictErasure
    if argumentIsSkipped erasure vis fnVal
        then applyStrictWithVisibility vis fnVal SValProof
        else do
            argVal <- case vis of
                Implicit -> catchStrictUnavailable (evalStrict env arg) (pure SValErased)
                _ -> evalStrict env arg
            applyStrictWithVisibility vis fnVal argVal

{- | tells whether the next argument of a function value is never evaluated.
constructors drop implicit arguments and keep explicit ones by position, so
the position of an explicit argument is the number of fields given so far.
-}
argumentIsSkipped :: StrictErasure -> Visibility -> StrictValue -> Bool
argumentIsSkipped erasure vis fnVal = case fnVal of
    SValErased -> True
    SValProof -> True
    SValClosure _ _ ProofParameter _ _ -> True
    SValCon con args
        | vis /= Explicit -> True
        | otherwise -> proofFieldAt (erasureConstructorFields erasure con) (length args)
    SValQuotient constant args -> quotientArgumentErased constant (length args)
    SValAccessFix args -> length args < 3 || length args == 5
    SValAccessRec _ args -> length args == 1
    _ -> False

-- | reads the flag at a field position, treating a position past the end as a value.
proofFieldAt :: [Bool] -> Int -> Bool
proofFieldAt flags position = case drop position flags of
    flag : _ -> flag
    [] -> False

-- | applies a value with explicit visibility.
applyStrictValue :: StrictValue -> StrictValue -> StrictM StrictValue
applyStrictValue = applyStrictWithVisibility Explicit

{- | applies closures, constructors, and primitive values with visibility rules.
closure environments are extended by the parameter's typed local key.
-}
applyStrictWithVisibility :: Visibility -> StrictValue -> StrictValue -> StrictM StrictValue
applyStrictWithVisibility vis fnVal argVal = case fnVal of
    SValClosure _ param _ body closureEnv -> do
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
    SValQuotient constant args
        | vis == Explicit -> applyStrictQuotient constant (args ++ [argVal])
        | otherwise -> throwStrict (StrictRuntimeError "a quotient constant takes only explicit arguments")
    SValAccessFix args
        | vis == Explicit -> applyStrictAccessFix (args ++ [argVal])
        | otherwise -> throwStrict (StrictRuntimeError "Acc.fix takes only explicit arguments")
    SValAccessRec functional args
        | vis == Explicit -> applyStrictAccessRec functional (args ++ [argVal])
        | otherwise -> throwStrict (StrictRuntimeError "the recursive callback of Acc.fix takes only explicit arguments")
    SValErased -> pure SValErased
    SValProof -> pure SValProof
    _ -> throwStrict (StrictRuntimeError ("cannot apply non-function value: " <> renderStrictValue fnVal))

{- | the value a quotient constant has before it is applied.

the type former is an erased type and the two eliminators into propositions
are proofs, so none of them is ever run. a class and a lift are functions at
run time: a class is its element and a lift applies its function to the class,
which is how the reference compiler treats them.
-}
strictQuotientHead :: QuotientConstant -> StrictValue
strictQuotientHead constant = case constant of
    QuotientType -> SValErased
    QuotientInduction -> SValProof
    QuotientSound -> SValProof
    _ -> SValQuotient constant []

{- | tells whether the next argument of a quotient function is never evaluated.

the carrier, the relation and the target are types and the respect proof is a
proof, so a run reads none of them. only the element, the function and the class
carry values.
-}
quotientArgumentErased :: QuotientConstant -> Int -> Bool
quotientArgumentErased constant position = case constant of
    QuotientMake -> position < 2
    QuotientLift -> position < 3 || position == 4
    _ -> True

{- | adds an argument to a partly applied class or lift and finishes it when it is complete.

a class is its element. a lift applies its function to the class, so a class
is never taken apart and nothing is read from the respect proof.
-}
applyStrictQuotient :: QuotientConstant -> [StrictValue] -> StrictM StrictValue
applyStrictQuotient constant args
    | length args < quotientArity constant = pure (SValQuotient constant args)
    | otherwise = do
        tickStep
        case (constant, args) of
            (QuotientMake, [_, _, element]) -> pure element
            (QuotientLift, [_, _, _, function, _, quotient]) -> applyStrictValue function quotient
            _ -> throwStrict (StrictRuntimeError "a quotient constant was applied to too many arguments")

{- | adds an argument to a partly applied accessibility recursor and steps it
by its functional once all six arguments are present.
-}
applyStrictAccessFix :: [StrictValue] -> StrictM StrictValue
applyStrictAccessFix args
    | length args < accessArity AccessFix = pure (SValAccessFix args)
    | [_, _, _, functional, point, _] <- args = do
        tickStep
        stepped <- applyStrictValue functional point
        applyStrictValue stepped (SValAccessRec functional [])
    | otherwise = throwStrict (StrictRuntimeError "Acc.fix was applied to too many arguments")

{- | adds an argument to the recursive callback of accessibility recursion and
steps the functional on the smaller point without inspecting the relation proof.
-}
applyStrictAccessRec :: StrictValue -> [StrictValue] -> StrictM StrictValue
applyStrictAccessRec functional args = case args of
    [_] -> pure (SValAccessRec functional args)
    [point, _] -> do
        tickStep
        stepped <- applyStrictValue functional point
        applyStrictValue stepped (SValAccessRec functional [])
    _ -> throwStrict (StrictRuntimeError "the recursive callback of Acc.fix was applied to too many arguments")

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

{- | evaluates local declarations and ties recursive function groups.
a declaration whose written type is a proposition is not run: its name is bound
to the proof value. a function declaration keeps the relevance of its parameter.
-}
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
                                (\acc (n, vis, relevance, p, b) -> insertStrictLocal n (SValClosure vis p relevance b knottedEnv) acc)
                                curEnv
                                fnItems
                     in go knottedEnv restAfterFns
                else case remaining of
                    Definition _ name annotation defExpr : rest -> do
                        val <- evalLetDefinition curEnv annotation defExpr
                        go (insertStrictLocal name val curEnv) rest
                    FunctionDefinition _ name mType clauses : rest -> do
                        val <- evalLetDefinition curEnv mType (compileClauses noKnownGuard mType clauses)
                        go (insertStrictLocal name val curEnv) rest
                    FunctionClause clause : rest -> do
                        val <- evalStrict curEnv (compileClauses noKnownGuard Nothing [clause])
                        go (insertStrictLocal (clauseName clause) val curEnv) rest
                    _ : rest -> go curEnv rest

    spanFunctionWheres [] = ([], [])
    spanFunctionWheres (stmt : rest) = case asFunctionWhere stmt of
        Just item ->
            let (more, tailStmts) = spanFunctionWheres rest
             in (item : more, tailStmts)
        Nothing -> ([], stmt : rest)

    asFunctionWhere (Definition _ name annotation defExpr)
        | annotation /= Just proofBinderMarker = lambdaItem name defExpr
    asFunctionWhere (FunctionDefinition _ name mType clauses)
        | mType /= Just proofBinderMarker = lambdaItem name (compileClauses noKnownGuard mType clauses)
    asFunctionWhere (FunctionClause clause) = lambdaItem (clauseName clause) (compileClauses noKnownGuard Nothing [clause])
    asFunctionWhere _ = Nothing

    lambdaItem name defExpr = case stripAnnLoc defExpr of
        Lambda vis param domain body -> Just (name, vis, parameterRelevance domain, param, body)
        _ -> Nothing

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

{- | matches one pattern against a value, reading proofs only where it is safe.
an absent value selects no branch at all. a proof is matched by a variable or
wildcard pattern, and by the constructor of a proposition whose fields are all
proofs; every other pattern on a proof fails, so a proof never picks a branch.
ignored erased fields remain legal inside real data.
-}
matchStrictPattern :: Pattern -> StrictValue -> StrictM (Maybe [(Identifier, StrictValue)])
matchStrictPattern _ SValErased = throwStrict strictErasedMatchError
matchStrictPattern pat value = do
    erasure <- asks strictErasure
    either throwStrict pure (tryMatchStrict erasure pat value)

-- | the failure reported when a pattern would have to inspect an erased value.
strictErasedMatchError :: StrictEvalError
strictErasedMatchError = StrictRuntimeError "cannot inspect an erased value during strict evaluation"

{- | matches a strict value and returns bindings with their resolved identities.
constructor and literal checks on erased fields fail instead of enabling a
later fallback branch to observe absence as a data mismatch.
-}
tryMatchStrict :: StrictErasure -> Pattern -> StrictValue -> Either StrictEvalError (Maybe [(Identifier, StrictValue)])
tryMatchStrict erasure pat value = case pat of
    PatWild -> pure (Just [])
    PatVar name -> pure (Just [(name, value)])
    PatAs name inner -> do
        matchResult <- tryMatchStrict erasure inner value
        pure (((name, value) :) <$> matchResult)
    PatLit (LitString expectedText) -> matchStrictText expectedText value
    PatLit lit -> case value of
        SValLit actualLit
            | literalPatternMatches lit actualLit -> pure (Just [])
            | otherwise -> pure Nothing
        _ -> Left strictErasedMatchError
    PatHidden name -> pure (Just [(name, SValErased)])
    PatCon con arguments | hidden@(_ : _) <- hiddenPatternNames arguments -> do
        matched <- tryMatchStrict erasure (PatCon con (explicitPatterns arguments)) value
        pure (([(name, SValErased) | name <- hidden] ++) <$> matched)
    PatCon con pats -> case (con, pats, value) of
        (Identifier "Refl", _, SValProof) -> matchReflexivityProof erasure pats
        (_, _, SValProof) -> matchProofConstructor erasure con pats
        (Identifier "[]", [], SValLit (LitString s))
            | Text.null s -> pure (Just [])
            | otherwise -> pure Nothing
        (Identifier ":", [headPat, tailPat], SValLit (LitString s)) ->
            case Text.uncons s of
                Just (c, rest) ->
                    zipMatchStrict erasure [headPat, tailPat] [SValLit (LitChar c), SValLit (LitString rest)]
                Nothing -> pure Nothing
        (Identifier "Refl", _, SValRefl typeA x)
            | null pats -> pure (Just [])
            | length pats == 2 -> zipMatchStrict erasure pats [typeA, x]
        (_, _, SValCon actualCon args)
            | actualCon == con -> zipMatchStrict erasure pats args
            | otherwise -> pure Nothing
        _ -> Left strictErasedMatchError
    PatTuple [] -> case value of
        SValCon (Identifier "Unit") [] -> pure (Just [])
        _ -> Left strictErasedMatchError
    PatTuple [single] -> tryMatchStrict erasure single value
    PatTuple (firstPat : restPats) ->
        let tailPat = case restPats of
                [nextPat] -> nextPat
                _ -> PatTuple restPats
         in case value of
                SValCon (Identifier "Pair") [firstValue, tailValue] -> zipMatchStrict erasure [firstPat, tailPat] [firstValue, tailValue]
                _ -> Left strictErasedMatchError
    PatList [] -> tryMatchStrict erasure (PatCon (Identifier "[]") []) value
    PatList (firstPat : restPats) ->
        tryMatchStrict erasure (PatCon (Identifier ":") [firstPat, PatList restPats]) value

{- | matches a text against a value character by character, as the kernel does.
a character that differs settles the match, and one that cannot be read before that is an error.
-}
matchStrictText :: Text -> StrictValue -> Either StrictEvalError (Maybe [(Identifier, StrictValue)])
matchStrictText expected value = case value of
    SValLit (LitString actual) -> pure (if expected == actual then Just [] else Nothing)
    SValCon (Identifier "[]") [] -> pure (if Text.null expected then Just [] else Nothing)
    SValCon (Identifier ":") [first, rest] -> case (Text.uncons expected, first) of
        (Nothing, _) -> pure Nothing
        (Just (character, remaining), SValLit (LitChar actual))
            | character == actual -> matchStrictText remaining rest
            | otherwise -> pure Nothing
        _ -> Left strictErasedMatchError
    _ -> Left strictErasedMatchError

{- | matches a reflexivity pattern against an identity proof that has no content.
the match selects the only branch the kernel could pick. the type and the end the
pattern names are not kept at run time, so they are matched as fields that cannot
be read: a wildcard or a name accepts them and a branch that never uses the name
runs, while reading the name or matching a constructor against it fails.
-}
matchReflexivityProof :: StrictErasure -> [Pattern] -> Either StrictEvalError (Maybe [(Identifier, StrictValue)])
matchReflexivityProof erasure pats = case pats of
    [] -> pure (Just [])
    [_, _] -> zipMatchStrict erasure pats [SValFixedField, SValFixedField]
    _ -> Left strictErasedMatchError

{- | matches a constructor pattern against a proof.
only the sole constructor of a proposition can match: the kernel picks its single
branch from the type, never from the proof. a proof field is again a proof. a data
field is fixed by an index of the proposition and is not kept at run time, so it
is matched as a field that cannot be read: a wildcard or a name accepts it and a
branch that never uses the name runs, while reading the name or matching a
constructor against it fails. any other constructor fails closed.
-}
matchProofConstructor :: StrictErasure -> Identifier -> [Pattern] -> Either StrictEvalError (Maybe [(Identifier, StrictValue)])
matchProofConstructor erasure con pats
    | erasureSoleConstructor erasure con && length pats == length fieldFlags =
        zipMatchStrict erasure pats (map fieldValue fieldFlags)
    | otherwise = Left strictErasedMatchError
  where
    fieldFlags = erasureConstructorFields erasure con
    fieldValue isProofField = if isProofField then SValProof else SValFixedField

{- | matches parallel pattern and value lists when their lengths agree.
recursive erased-field failures propagate without trying sibling branches.
-}
zipMatchStrict :: StrictErasure -> [Pattern] -> [StrictValue] -> Either StrictEvalError (Maybe [(Identifier, StrictValue)])
zipMatchStrict _ [] [] = pure (Just [])
zipMatchStrict erasure (firstPattern : restPatterns) (firstValue : restValues) = do
    firstResult <- tryMatchStrict erasure firstPattern firstValue
    case firstResult of
        Nothing -> pure Nothing
        Just firstBindings -> do
            restResult <- zipMatchStrict erasure restPatterns restValues
            pure ((firstBindings ++) <$> restResult)
zipMatchStrict _ _ _ = Left strictErasedMatchError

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
            | operation `elem` [IntMul, IntPow] -> throwStrict (StrictRuntimeError "the result of an integer operation is too large")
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
        (_, [SValLit (LitFloat (Ieee a)), SValLit (LitFloat (Ieee b))])
            | Just result <- floatBinaryStrict operation a b -> pure result
        (_, [SValLit (LitFloat (Ieee a))])
            | Just result <- floatUnaryStrict operation a -> pure result
        (IntToFloat, [SValLit (LitInt a)]) -> pure (SValLit (LitFloat (Ieee (fromInteger a))))
        (FloatToInt, [SValLit (LitFloat (Ieee a))])
            | isNaN a || isInfinite a -> throwStrict (StrictRuntimeError "primFloatToInt: non-finite Float")
            | otherwise -> pure (SValLit (LitInt (round a)))
        (FloatTruncate, [SValLit (LitFloat (Ieee a))])
            | isNaN a || isInfinite a -> throwStrict (StrictRuntimeError "primFloatTruncate: non-finite Float")
            | otherwise -> pure (SValLit (LitInt (truncate a)))
        (CharEq, [SValLit (LitChar a), SValLit (LitChar b)]) -> pure (boolVal (a == b))
        (CharToInt, [SValLit (LitChar c)]) -> pure (SValLit (LitInt (fromIntegral (fromEnum c))))
        (IntToChar, [SValLit (LitInt n)])
            | Just character <- characterFromCode n -> pure (SValLit (LitChar character))
            | otherwise -> throwStrict (StrictRuntimeError "primIntToChar: code point out of range")
        (IntToString, [SValLit (LitInt n)]) -> pure (SValLit (LitString (Text.pack (show n))))
        (FloatToString, [SValLit (LitFloat (Ieee n))]) -> pure (SValLit (LitString (Text.pack (show n))))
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
        IntMul -> SValLit . LitInt <$> productWithinBounds a b
        IntDiv -> Just (SValLit (LitInt (a `div` b)))
        IntMod -> Just (SValLit (LitInt (a `mod` b)))
        IntPow -> SValLit . LitInt <$> powerWithinBounds a b
        IntEq -> Just (boolVal (a == b))
        IntNeq -> Just (boolVal (a /= b))
        IntLt -> Just (boolVal (a < b))
        IntLe -> Just (boolVal (a <= b))
        IntGt -> Just (boolVal (a > b))
        IntGe -> Just (boolVal (a >= b))
        _ -> Nothing
    floatBinaryStrict op a b = case op of
        FloatAdd -> Just (SValLit (LitFloat (Ieee (a + b))))
        FloatSub -> Just (SValLit (LitFloat (Ieee (a - b))))
        FloatMul -> Just (SValLit (LitFloat (Ieee (a * b))))
        FloatDiv -> Just (SValLit (LitFloat (Ieee (a / b))))
        FloatEq -> Just (boolVal (a == b))
        FloatLt -> Just (boolVal (a < b))
        FloatLe -> Just (boolVal (a <= b))
        FloatGt -> Just (boolVal (a > b))
        FloatGe -> Just (boolVal (a >= b))
        _ -> Nothing
    floatUnaryStrict op a = case op of
        FloatNeg -> Just (SValLit (LitFloat (Ieee (-a))))
        FloatSqrt -> Just (SValLit (LitFloat (Ieee (sqrt a))))
        FloatSin -> Just (SValLit (LitFloat (Ieee (sin a))))
        FloatCos -> Just (SValLit (LitFloat (Ieee (cos a))))
        FloatExp -> Just (SValLit (LitFloat (Ieee (exp a))))
        FloatLog -> Just (SValLit (LitFloat (Ieee (log a))))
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
    SValLit (LitFloat (Ieee n)) -> Text.pack (show n)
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
    SValQuotient constant _ -> quotientName constant
    SValAccessFix _ -> accessName AccessFix
    SValAccessRec _ _ -> "<Acc.fix callback>"
    SValArray elems -> "[" <> Text.intercalate ", " (map renderStrictValue elems) <> "]"
    SValErased -> "<erased>"
    SValProof -> "<proof>"
    SValFixedField -> "<field fixed by an index>"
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
    StrictFixedFieldRead (Identifier name) ->
        "cannot inspect an erased value during strict evaluation: '"
            <> name
            <> "' is a data field of a proof, fixed by an index and not kept at run time"
    StrictCyclicGlobal (Identifier name) ->
        "the definition '" <> name <> "' needs its own value to compute its value"
    StrictRuntimeError msg -> msg
