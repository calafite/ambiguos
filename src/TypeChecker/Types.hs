{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-16
-- modified: 2026-12-24

module TypeChecker.Types (
    Goal (..),
    MetaInfo (..),
    DataInfo (..),
    TypeError (..),
    UnivConstraint (..),
    TypeDiagnostic (..),
    Context (..),
    emptyContext,
    claimGlobalNames,
    typeConstructorContext,
    weakHeadNormalType,
    definitionallyEqual,
    extendContextType,
    extendContextDefinition,
    extendContextLet,
    extendContextPartialDefinition,
    extendContextMutualDefinitions,
    recordPartialWitness,
    recordRunFact,
    mergeRunFacts,
    lookupContext,
    lookupVisible,
    resolveAlias,
    ElabState (..),
    Elab,
    StoredResult (..),
    runElab,
    orderedMetaIds,
    plainDiagnostic,
    zonkExpr,
    zonkUnivInExpr,
    throwError,
    liftEither,
    localSpan,
    localTrace,
    catchElab,
    tryElab,
) where

import AST (
    BindingKey,
    CaseBranch (..),
    Clause (..),
    Expression (..),
    Fixity (..),
    Guard (..),
    GuardedRhs (..),
    Identifier (..),
    PrimOp (..),
    RecordField (..),
    RecordInfo (..),
    Statement (..),
    UniverseLevel (..),
    typeRank,
    Visibility (..),
    isInternalName,
 )
import Control.Monad.State.Strict (StateT (..), gets, modify)
import Control.Monad.Trans (lift)
import Data.Map.Strict (Map)

import qualified Data.Map.Strict as Map
import qualified Data.Maybe as Maybe
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Text (Text)
import Diagnostics (SourceSpan (..))
import Evaluation (
    Environment,
    Neutral (..),
    Value (..),
    areConvertible,
    deleteVar,
    emptyEnvironment,
    environmentFromList,
    environmentNames,
    evaluate,
    evaluateWeakHeadNormalForm,
    insertVar,
 )
import Parser (defaultFixityEnv)
import TypeChecker.Primitives (primitiveTypes, primitiveValues)
import TypeChecker.RecursionFailure (RecursionFailure)

data Goal = Goal
    { goalId :: !Int
    , goalName :: !(Maybe Identifier)
    , goalExpected :: !Expression
    , goalLocals :: ![(BindingKey, Expression)]
    , goalRefinements :: ![(BindingKey, Expression)]
    , goalConstraints :: ![Expression]
    }
    deriving (Eq, Show)

data MetaInfo = MetaInfo
    { metaInfoName :: !(Maybe Identifier)
    , metaIsUserHole :: !Bool
    , metaInfoExpected :: !Expression
    , metaInfoContext :: !Context
    , metaIsDeclared :: !Bool
    , metaInfoSpan :: !(Maybe SourceSpan)
    {- ^ the source span that was active when the meta was created. -}
    , metaInfoTrace :: ![Text]
    {- ^ the trace that was active when the meta was created. -}
    }
    deriving (Eq, Show)

data DataInfo = DataInfo
    { dataParams :: ![(Visibility, Identifier, Expression)]
    , dataIndices :: ![(Visibility, Identifier, Expression)]
    , dataUniverse :: !Expression
    , dataConstructors :: ![(Identifier, Expression)]
    }
    deriving (Eq, Show)

data TypeError
    = UnboundVariable Identifier
    | QualifiedImportClash Identifier [Identifier]
    | TypeMismatch
        { expectedType :: Expression
        , actualType :: Expression
        }
    | DependentEliminationFailed Expression Expression
    | ExpectedFunctionType
        { actualType :: Expression
        }
    | UnexpectedNonExplicitArgument Visibility Expression
    | ExpectedUniverse
        { actualType :: Expression
        }
    | CannotSynthesizeType Expression
    | CannotMatchOnNonDataType Expression
    | ExpectedDataType Expression
    | UnknownField Identifier Identifier
    | MissingField Identifier Identifier
    | DuplicateField Identifier Identifier
    | NestedFieldInLiteral Identifier Identifier
    | NotARecordValue Identifier Expression
    | RecordUpdateDependency Identifier Identifier Identifier
    | NoInstanceFound Expression
    | AmbiguousInstance Expression [Identifier]
    | NonExhaustivePatternMatch Identifier [Identifier]
    | UnknownConstructor Identifier Identifier
    | ArityMismatch Identifier Int Int
    | OccursCheckFailed Int Expression
    | ScopeEscapeFailed Int Identifier Expression
    | NonStrictlyPositive Identifier Identifier
    | DatatypeInResultArgument Identifier Identifier
    | InvalidConstructorReturnType Identifier Identifier Expression
    | ReservedDataTypeName Identifier
    | CannotRedefineName Identifier
    | NonTerminatingDefinition Identifier (Maybe RecursionFailure)
    | MissingPartialWitness Identifier Expression
    | DependentMutualPartial Identifier Identifier
    | UnsolvedMetavariable Int
    | -- | a meta that nothing determined, left in a stored declaration: the
      -- name of the implicit argument it stands for and its expected type.
      CannotSynthesizeImplicit (Maybe Identifier) Expression
    | UniverseInconsistency Text
    | -- | a class that cannot be derived for a type, and why.
      CannotDerive Identifier Identifier Text
    | ByRunNotClosed Expression [Identifier]
    | ByRunUnstratified Expression [Identifier]
    | ByRunImpure Expression PrimOp
    | ByRunDidNotReturnTrue Expression Text
    | ByRunStepLimitExceeded Expression Int
    | ByRunEvaluationFailed Expression Text
    deriving (Eq, Show)

-- | universe level constraints.
data UnivConstraint
    = ULeq UniverseLevel UniverseLevel -- l1 <= l2
    | ULt UniverseLevel UniverseLevel -- l1 < l2  (i.e., l1 + 1 <= l2)
    deriving (Eq, Show)

data TypeDiagnostic = TypeDiagnostic
    { diagSpan :: !(Maybe SourceSpan)
    , diagTrace :: ![Text]
    , diagError :: !TypeError
    , diagMetaNames :: !(Map Int Identifier)
    }
    deriving (Eq, Show)

plainDiagnostic :: TypeError -> TypeDiagnostic
plainDiagnostic err = TypeDiagnostic Nothing [] err Map.empty

data Context = Context
    { contextTypes :: Map Identifier Expression
    , contextValues :: Map Identifier Expression
    , contextPartialWitnesses :: Map Identifier Expression
    , contextEnv :: Environment
    , contextRuntimeEnv :: Environment
    , contextLocals :: [Identifier]
    , contextData :: Map Identifier DataInfo
    , contextFixities :: Map Identifier Fixity
    , contextRecords :: Map Identifier RecordInfo
    , contextInstances :: Map Identifier [Identifier]
    , contextClassDefaults :: Map Identifier [(Identifier, Expression)]
    , contextClassSuperclasses :: Map Identifier [Identifier]
    , contextAliases :: Map Identifier Identifier
    {- ^ maps qualified imports to their canonical global names.
    qualified names share entries with their canonical entities when name-only
    lookup is needed.
    -}
    , contextHidden :: Set Identifier
    {- ^ records imported global names hidden from unqualified source lookup.
    qualified references and imported types may still depend on those names.
    -}
    , contextRunFacts :: [(Identifier, Expression, Integer)]
    , contextActiveDefinitions :: Set Identifier
    , contextTrustedNames :: Set Identifier
    {- ^ names declared by the standard prelude, which is verified when it is
    loaded. the proposition gate does not count their mentions of the
    proposition sort, so a program is checked by the core only when it brings
    propositions of its own.
    -}
    }
    deriving (Eq, Show)

builtinData :: Map Identifier DataInfo
builtinData =
    Map.fromList
        [
            ( Identifier "Void"
            , DataInfo
                { dataParams = []
                , dataIndices = []
                , dataUniverse = Universe TypeLevel
                , dataConstructors = []
                }
            )
        ]

{- | rejects global names already claimed by declarations or imports.
visibility does not release an identity, and a qualified origin gets a clash diagnostic.
-}
claimGlobalNames :: [Identifier] -> Context -> Either TypeDiagnostic Context
claimGlobalNames names context =
    case filter (`Set.member` existingNames) names of
        name : _
            | name == Identifier "Void" -> Left (plainDiagnostic (ReservedDataTypeName name))
            | otherwise -> case [alias | (alias, target) <- Map.toList (contextAliases context), target == name] of
                [] -> Left (plainDiagnostic (CannotRedefineName name))
                aliases -> Left (plainDiagnostic (QualifiedImportClash name aliases))
        [] -> Right context
  where
    existingNames =
        Set.unions
            [ Map.keysSet (contextTypes context)
            , Map.keysSet (contextValues context)
            , Map.keysSet (contextPartialWitnesses context)
            , environmentNames (contextEnv context)
            , environmentNames (contextRuntimeEnv context)
            , Map.keysSet (contextData context)
            , Map.keysSet (contextRecords context)
            , Map.keysSet (contextAliases context)
            , contextHidden context
            , Set.fromList
                [ constructor
                | info <- Map.elems (contextData context)
                , (constructor, _) <- dataConstructors info
                ]
            ]

emptyContext :: Context
emptyContext =
    Context
        { contextTypes = primitiveTypes
        , contextValues = primitiveValues
        , contextPartialWitnesses = Map.empty
        , contextEnv = environmentFromList [(name, evaluate emptyEnvironment value) | (name, value) <- Map.toList primitiveValues]
        , contextRuntimeEnv = environmentFromList [(name, evaluate emptyEnvironment value) | (name, value) <- Map.toList primitiveValues]
        , contextLocals = []
        , contextData = builtinData
        , contextFixities = defaultFixityEnv
        , contextRecords = Map.empty
        , contextInstances = Map.empty
        , contextClassDefaults = Map.empty
        , contextClassSuperclasses = Map.empty
        , contextAliases = Map.empty
        , contextHidden = Set.empty
        , contextRunFacts = []
        , contextActiveDefinitions = Set.empty
        , contextTrustedNames = Set.empty
        }

typeConstructorContext :: Context -> Context
typeConstructorContext context =
    let dataConType info =
            foldr
                (\(vis, p, ty) codom -> Pi vis p ty codom)
                (dataUniverse info)
                (dataParams info)
        typeConTypes =
            Map.fromList $
                [ (name, dataConType info)
                | (name, info) <- Map.toList (contextData context)
                ]
                    ++ [ (alias, dataConType info)
                       | (alias, target) <- Map.toList (contextAliases context)
                       , Just info <- [Map.lookup target (contextData context)]
                       ]
        typeConNames = Map.keys typeConTypes
     in context
            { contextTypes = Map.union typeConTypes (contextTypes context)
            , contextEnv = foldr deleteVar (contextEnv context) typeConNames
            , contextRuntimeEnv = foldr deleteVar (contextRuntimeEnv context) typeConNames
            }

{- | computes a type's weak-head form without unfolding data type names as
ordinary values. constructor values remain reducible in type expressions.
-}
weakHeadNormalType :: Context -> Expression -> Expression
weakHeadNormalType context =
    evaluateWeakHeadNormalForm (foldr deleteVar (contextEnv context) typeOnlyNames)
  where
    constructorNames = Set.fromList [constructor | info <- Map.elems (contextData context), (constructor, _) <- dataConstructors info]
    typeOnlyNames = filter (`Set.notMember` constructorNames) (Map.keys (contextData context))

{- | tell whether two terms have one value under the definitions of a context.

names of datatypes stand for their types. the declared types of the context let
the comparison see which stuck eliminators return a proof, and those it never
contracts. two different proofs of one proposition compare as different here, so
a caller that may meet proofs asks about irrelevance first.
-}
definitionallyEqual :: Context -> Expression -> Expression -> Bool
definitionallyEqual context =
    areConvertible (\name -> Map.lookup name (contextTypes typesInScope)) (contextEnv typesInScope)
  where
    typesInScope = typeConstructorContext context

extendContextType :: Identifier -> Expression -> Context -> Context
extendContextType identifier expressionType context =
    context
        { contextTypes = Map.insert identifier expressionType (contextTypes context)
        , contextValues = Map.delete identifier (contextValues context)
        , contextPartialWitnesses = Map.delete identifier (contextPartialWitnesses context)
        , contextEnv = deleteVar identifier (contextEnv context)
        , contextRuntimeEnv = deleteVar identifier (contextRuntimeEnv context)
        , contextLocals = identifier : contextLocals context
        , contextHidden = Set.delete identifier (contextHidden context)
        }

extendContextDefinition :: Identifier -> Expression -> Expression -> Context -> Context
extendContextDefinition = extendContextDefWith True

extendContextLet :: Identifier -> Expression -> Expression -> Context -> Context
extendContextLet = extendContextDefWith False

extendContextDefWith :: Bool -> Identifier -> Expression -> Expression -> Context -> Context
extendContextDefWith allowSelfRecursion identifier expressionType expressionValue context =
    let oldEnv = contextEnv context
        unfoldedValue =
            if allowSelfRecursion && isFunctionExpression expressionValue
                then evaluate recursiveEnv expressionValue
                else evaluate oldEnv expressionValue
        gluedValue = VGlued (NVar identifier) unfoldedValue
        recursiveEnv = insertVar identifier gluedValue oldEnv
        oldRuntimeEnv = contextRuntimeEnv context
        runtimeValue =
            if allowSelfRecursion && isFunctionExpression expressionValue
                then evaluate recursiveRuntimeEnv expressionValue
                else evaluate oldRuntimeEnv expressionValue
        recursiveRuntimeEnv = insertVar identifier runtimeValue oldRuntimeEnv
     in context
            { contextTypes = Map.insert identifier expressionType (contextTypes context)
            , contextValues = Map.insert identifier expressionValue (contextValues context)
            , contextPartialWitnesses = Map.delete identifier (contextPartialWitnesses context)
            , contextEnv = insertVar identifier gluedValue oldEnv
            , contextRuntimeEnv = insertVar identifier runtimeValue oldRuntimeEnv
            , contextHidden = Set.delete identifier (contextHidden context)
            }

extendContextPartialDefinition :: Identifier -> Expression -> Expression -> Context -> Context
extendContextPartialDefinition identifier expressionType expressionValue context =
    let oldRuntimeEnv = contextRuntimeEnv context
        runtimeValue =
            if isFunctionExpression expressionValue
                then evaluate recursiveRuntimeEnv expressionValue
                else evaluate oldRuntimeEnv expressionValue
        recursiveRuntimeEnv = insertVar identifier (evaluate recursiveRuntimeEnv expressionValue) oldRuntimeEnv
     in context
            { contextTypes = Map.insert identifier expressionType (contextTypes context)
            , contextValues = Map.insert identifier expressionValue (contextValues context)
            , contextEnv = insertVar identifier (VNeutral (NVar identifier)) (contextEnv context)
            , contextRuntimeEnv = insertVar identifier runtimeValue oldRuntimeEnv
            , contextHidden = Set.delete identifier (contextHidden context)
            }

extendContextMutualDefinitions :: [(Bool, Identifier, Expression, Expression)] -> Context -> Context
extendContextMutualDefinitions defs context =
    let compileEnv' =
            foldr
                ( \(isPartial, name, _, body) acc ->
                    let val =
                            if isPartial
                                then VNeutral (NVar name)
                                else VGlued (NVar name) (evaluate compileEnv' body)
                     in insertVar name val acc
                )
                (contextEnv context)
                defs
        runtimeEnv' =
            foldr
                ( \(_, name, _, body) acc ->
                    insertVar name (evaluate runtimeEnv' body) acc
                )
                (contextRuntimeEnv context)
                defs
        types' =
            foldr
                (\(_, name, ty, _) acc -> Map.insert name ty acc)
                (contextTypes context)
                defs
        values' =
            foldr
                (\(_, name, _, body) acc -> Map.insert name body acc)
                (contextValues context)
                defs
        witnesses' =
            foldr
                ( \(isPartial, name, _, _) acc ->
                    if isPartial then acc else Map.delete name acc
                )
                (contextPartialWitnesses context)
                defs
     in context
            { contextTypes = types'
            , contextValues = values'
            , contextPartialWitnesses = witnesses'
            , contextEnv = compileEnv'
            , contextRuntimeEnv = runtimeEnv'
            , contextHidden = foldr (\(_, name, _, _) acc -> Set.delete name acc) (contextHidden context) defs
            }

recordPartialWitness :: Identifier -> Expression -> Context -> Context
recordPartialWitness identifier witness context =
    context{contextPartialWitnesses = Map.insert identifier witness (contextPartialWitnesses context)}

-- recursive definitions use closures whose environments contain their binding.
-- only lambda definitions tie this knot so values read the existing environment.
isFunctionExpression :: Expression -> Bool
isFunctionExpression expression = case expression of
    Located _ inner -> isFunctionExpression inner
    Annotation inner _ -> isFunctionExpression inner
    Lambda _ _ _ _ -> True
    _ -> False

lookupContext :: Identifier -> Context -> Either TypeError Expression
lookupContext identifier context =
    case Map.lookup identifier (contextTypes context) of
        Just expressionType -> pure expressionType
        Nothing -> Left (UnboundVariable identifier)

{- | resolves a source-visible name while keeping hidden imports out of scope.
internal generated names remain available to elaborated expressions.
-}
lookupVisible :: Identifier -> Context -> Either TypeError Expression
lookupVisible identifier context
    | Set.member identifier (contextHidden context) && not (isInternalName identifier) = Left (UnboundVariable identifier)
    | otherwise = lookupContext identifier context

{- | returns the canonical global name used by a qualified import.
unqualified names retain their own identity.
-}
resolveAlias :: Context -> Identifier -> Identifier
resolveAlias context identifier =
    Map.findWithDefault identifier identifier (contextAliases context)

data ElabState = ElabState
    { nextMetaId :: !Int
    , metaSubst :: !(Map Int Expression)
    , metaRegistry :: !(Map Int MetaInfo)
    , activeSpan :: !(Maybe SourceSpan)
    , elabTrace :: ![Text]
    , nextUnivVar :: !Int
    , univConstraints :: ![UnivConstraint]
    , univSubst :: !(Map Int Int)
    , univSolved :: !Bool
    , pendingInstances :: ![(Expression, Context, Expression)]
    , elabRunFacts :: ![(Identifier, Expression, Integer)]
    }

type Elab a = StateT ElabState (Either TypeDiagnostic) a

initialElabState :: ElabState
initialElabState =
    ElabState
        { nextMetaId = 0
        , metaSubst = Map.empty
        , metaRegistry = Map.empty
        , activeSpan = Nothing
        , elabTrace = []
        , nextUnivVar = 0
        , univConstraints = []
        , univSubst = Map.empty
        , univSolved = False
        , pendingInstances = []
        , elabRunFacts = []
        }

recordRunFact :: Identifier -> Expression -> Integer -> Elab ()
recordRunFact name expr steps =
    modify (\s -> s{elabRunFacts = elabRunFacts s ++ [(name, expr, steps)]})

mergeRunFacts :: [(Identifier, Expression, Integer)] -> Context -> Context
mergeRunFacts facts ctx =
    ctx{contextRunFacts = contextRunFacts ctx ++ facts}

{- | runs an elaboration and refuses to hand back a result that keeps a
meta nothing determined. every declaration, definition, instance, run fact and
repl expression leaves the checker through this function, so a hole cannot be
stored in a context: a stored meta would stand for any term of its type.
metas that came from a written hole stay legal, since they are reported as
goals. the result is scanned only when the final state has such a meta.
-}
runElab :: StoredResult a => Elab a -> Either TypeDiagnostic a
runElab action = do
    (result, finalState) <- runStateT action initialElabState
    requireNoLeftoverMetas finalState (storedExpressions result)
    pure result

{- | decides whether stored expressions keep an implicit argument or an
instance that nothing determined, and builds the error for the first one.
a leftover instance is reported as a missing instance, any other meta as
an implicit argument that cannot be synthesized.
-}
requireNoLeftoverMetas :: ElabState -> [Expression] -> Either TypeDiagnostic ()
requireNoLeftoverMetas finalState stored
    | Map.null leftovers = Right ()
    | otherwise = case [(mId, info) | mId <- storedIds, Just info <- [Map.lookup mId leftovers]] of
        [] -> Right ()
        (mId, info) : _ -> Left (leftoverDiagnostic finalState mId info)
  where
    substitutions = metaSubst finalState
    leftovers =
        Map.filterWithKey
            (\mId info -> not (metaIsUserHole info) && Map.notMember mId substitutions)
            (metaRegistry finalState)
    storedIds = concatMap (orderedMetaIds . zonkExpr substitutions) stored

{- | builds the diagnostic for one leftover meta at the place it was created. -}
leftoverDiagnostic :: ElabState -> Int -> MetaInfo -> TypeDiagnostic
leftoverDiagnostic finalState mId info =
    TypeDiagnostic
        { diagSpan = metaInfoSpan info
        , diagTrace = metaInfoTrace info
        , diagError = leftoverError
        , diagMetaNames = metaNames
        }
  where
    substitutions = metaSubst finalState
    expected = zonkExpr substitutions (metaInfoExpected info)
    metaNames = Map.fromList [(i, name) | (i, other) <- Map.toList (metaRegistry finalState), Just name <- [metaInfoName other]]
    pendingConstraints =
        [zonkExpr substitutions constraint | (MetaVar pendingId, _, constraint) <- pendingInstances finalState, pendingId == mId]
    leftoverError = case pendingConstraints of
        constraint : _ -> NoInstanceFound constraint
        [] -> CannotSynthesizeImplicit (metaInfoName info) expected

{- | the expressions a checked declaration keeps, listed so the runner can look
for metas that nothing determined. a context lists everything it stores, and
the entries already present were scanned when they were added.
-}
class StoredResult a where
    storedExpressions :: a -> [Expression]

instance StoredResult Expression where
    storedExpressions expression = [expression]

instance StoredResult Bool where
    storedExpressions _ = []

instance StoredResult () where
    storedExpressions _ = []

instance StoredResult Identifier where
    storedExpressions _ = []

instance StoredResult Goal where
    storedExpressions _ = []

instance StoredResult Visibility where
    storedExpressions _ = []

instance StoredResult RecordField where
    storedExpressions field = [recordFieldType field]

instance StoredResult a => StoredResult [a] where
    storedExpressions = concatMap storedExpressions

instance StoredResult a => StoredResult (Maybe a) where
    storedExpressions = concatMap storedExpressions

instance (StoredResult a, StoredResult b) => StoredResult (a, b) where
    storedExpressions (first, second) = storedExpressions first ++ storedExpressions second

instance (StoredResult a, StoredResult b, StoredResult c) => StoredResult (a, b, c) where
    storedExpressions (first, second, third) = storedExpressions first ++ storedExpressions second ++ storedExpressions third

instance StoredResult Context where
    storedExpressions context =
        Map.elems (contextTypes context)
            ++ Map.elems (contextValues context)
            ++ Map.elems (contextPartialWitnesses context)
            ++ concatMap dataExpressions (Map.elems (contextData context))
            ++ concatMap recordExpressions (Map.elems (contextRecords context))
            ++ concatMap (map snd) (Map.elems (contextClassDefaults context))
            ++ [expression | (_, expression, _) <- contextRunFacts context]
      where
        dataExpressions info =
            [ty | (_, _, ty) <- dataParams info ++ dataIndices info]
                ++ dataUniverse info
                : map snd (dataConstructors info)
        recordExpressions info =
            [ty | (_, _, ty) <- recordParams info]
                ++ recordUniverse info
                : map recordFieldType (recordFields info)

{- | lists every meta of an expression in order of appearance, reading binder
types, motives, case branches, where definitions and record fields.
-}
orderedMetaIds :: Expression -> [Int]
orderedMetaIds expression = case expression of
    MetaVar mId -> [mId]
    Application _ f a -> orderedMetaIds f ++ orderedMetaIds a
    Lambda _ _ maybeType term -> maybe [] orderedMetaIds maybeType ++ orderedMetaIds term
    Pi _ _ domain codomain -> orderedMetaIds domain ++ orderedMetaIds codomain
    Let _ maybeType definition term -> maybe [] orderedMetaIds maybeType ++ orderedMetaIds definition ++ orderedMetaIds term
    Case target motive branches ->
        orderedMetaIds target
            ++ maybe [] (orderedMetaIds . snd) motive
            ++ concatMap branchMetaIds branches
      where
        branchMetaIds (CaseBranch _ rhss wheres) =
            concatMap rhsMetaIds rhss ++ concatMap stmtMetaIds wheres
        rhsMetaIds (GuardedRhs guards body) = concatMap guardMetaIds guards ++ orderedMetaIds body
        guardMetaIds (BoolGuard g) = orderedMetaIds g
        guardMetaIds (PatGuard _ g) = orderedMetaIds g
        stmtMetaIds (Definition _ _ mTy e) = maybe [] orderedMetaIds mTy ++ orderedMetaIds e
        stmtMetaIds (FunctionDefinition _ _ mTy cs) = maybe [] orderedMetaIds mTy ++ concatMap clauseMetaIds cs
        stmtMetaIds (FunctionClause c) = clauseMetaIds c
        stmtMetaIds (TypeSignature _ ty) = orderedMetaIds ty
        stmtMetaIds _ = []
        clauseMetaIds (Clause _ _ rhss ws) = concatMap rhsMetaIds rhss ++ concatMap stmtMetaIds ws
    Annotation term ty -> orderedMetaIds term ++ orderedMetaIds ty
    ByRun inner -> orderedMetaIds inner
    Located _ inner -> orderedMetaIds inner
    Projection term _ -> orderedMetaIds term
    RecordLiteral _ fields -> concatMap (orderedMetaIds . snd) fields
    Tuple elements -> concatMap orderedMetaIds elements
    _ -> []

throwError :: TypeError -> Elab a
throwError err = do
    sp <- gets activeSpan
    trace <- gets elabTrace
    substMap <- gets metaSubst
    registry <- gets metaRegistry
    let zonkedErr = zonkTypeError substMap err
        metaNames = Map.fromList [(mId, name) | (mId, info) <- Map.toList registry, Just name <- [metaInfoName info]]
    lift $ Left (TypeDiagnostic sp trace zonkedErr metaNames)

zonkTypeError :: Map Int Expression -> TypeError -> TypeError
zonkTypeError substMap err = case err of
    TypeMismatch expected actual -> TypeMismatch (zonkExpr substMap expected) (zonkExpr substMap actual)
    DependentEliminationFailed left right -> DependentEliminationFailed (zonkExpr substMap left) (zonkExpr substMap right)
    ExpectedFunctionType actual -> ExpectedFunctionType (zonkExpr substMap actual)
    UnexpectedNonExplicitArgument vis actual -> UnexpectedNonExplicitArgument vis (zonkExpr substMap actual)
    ExpectedUniverse actual -> ExpectedUniverse (zonkExpr substMap actual)
    CannotSynthesizeType term -> CannotSynthesizeType (zonkExpr substMap term)
    CannotMatchOnNonDataType term -> CannotMatchOnNonDataType (zonkExpr substMap term)
    ExpectedDataType term -> ExpectedDataType (zonkExpr substMap term)
    NotARecordValue subject term -> NotARecordValue subject (zonkExpr substMap term)
    NoInstanceFound domain -> NoInstanceFound (zonkExpr substMap domain)
    CannotSynthesizeImplicit name expected -> CannotSynthesizeImplicit name (zonkExpr substMap expected)
    AmbiguousInstance domain names -> AmbiguousInstance (zonkExpr substMap domain) names
    OccursCheckFailed i term -> OccursCheckFailed i (zonkExpr substMap term)
    ScopeEscapeFailed i var term -> ScopeEscapeFailed i var (zonkExpr substMap term)
    InvalidConstructorReturnType dName cName expr -> InvalidConstructorReturnType dName cName (zonkExpr substMap expr)
    MissingPartialWitness name expr -> MissingPartialWitness name (zonkExpr substMap expr)
    ByRunNotClosed expr vars -> ByRunNotClosed (zonkExpr substMap expr) vars
    ByRunUnstratified expr deps -> ByRunUnstratified (zonkExpr substMap expr) deps
    ByRunImpure expr op -> ByRunImpure (zonkExpr substMap expr) op
    ByRunDidNotReturnTrue expr actual -> ByRunDidNotReturnTrue (zonkExpr substMap expr) actual
    ByRunStepLimitExceeded expr limit -> ByRunStepLimitExceeded (zonkExpr substMap expr) limit
    ByRunEvaluationFailed expr msg -> ByRunEvaluationFailed (zonkExpr substMap expr) msg
    other -> other

mapExprChildren :: (Expression -> Expression) -> Expression -> Expression
mapExprChildren f expr = case expr of
    Application vis fn a -> Application vis (f fn) (f a)
    Lambda vis p ty body -> Lambda vis p (fmap f ty) (f body)
    Pi vis p d c -> Pi vis p (f d) (f c)
    Let p ty d b -> Let p (fmap f ty) (f d) (f b)
    Case target mMotive branches ->
        Case
            (f target)
            (fmap (\(mv, mt) -> (mv, f mt)) mMotive)
            (map mapBranch branches)
      where
        mapBranch (CaseBranch pat rhss wheres) =
            CaseBranch pat (map mapRhs rhss) (map mapStmt wheres)
        mapStmt (Definition p n mty e) =
            Definition p n (fmap f mty) (f e)
        mapStmt (FunctionDefinition p n mty clauses) =
            FunctionDefinition p n (fmap f mty) (map mapClause clauses)
        mapStmt (FunctionClause clause) =
            FunctionClause (mapClause clause)
        mapStmt (TypeSignature n ty) =
            TypeSignature n (f ty)
        mapStmt otherStmt = otherStmt
        mapClause (Clause n pats rhss ws) =
            Clause n pats (map mapRhs rhss) (map mapStmt ws)
        mapRhs (GuardedRhs guards body) =
            GuardedRhs (map mapGuard guards) (f body)
        mapGuard (BoolGuard cond) = BoolGuard (f cond)
        mapGuard (PatGuard pat rhsExpr) = PatGuard pat (f rhsExpr)
    Annotation t ty -> Annotation (f t) (f ty)
    ByRun inner -> ByRun (f inner)
    Located sp e -> Located sp (f e)
    Projection term field -> Projection (f term) field
    RecordLiteral recName fields ->
        RecordLiteral recName [(field, f value) | (field, value) <- fields]
    Tuple elements -> Tuple (map f elements)
    other -> other

zonkExpr :: Map Int Expression -> Expression -> Expression
zonkExpr substMap expr = case expr of
    MetaVar i -> Maybe.maybe (MetaVar i) (zonkExpr substMap) (Map.lookup i substMap)
    other -> mapExprChildren (zonkExpr substMap) other

zonkUnivInExpr :: Map Int Int -> Expression -> Expression
zonkUnivInExpr uSubst expr = case expr of
    Universe lvl -> Universe (substUnivLevel lvl)
    other -> mapExprChildren (zonkUnivInExpr uSubst) other
  where
    substUnivLevel lvl = case lvl of
        UFixed n -> UFixed n
        UVar u -> UFixed (Map.findWithDefault typeRank u uSubst)
        UMax l1 l2 -> case (substUnivLevel l1, substUnivLevel l2) of
            (UFixed a, UFixed b) -> UFixed (max a b)
            (s1, s2) -> UMax s1 s2
        USucc inner -> case substUnivLevel inner of
            UFixed n -> UFixed (n + 1)
            s -> USucc s

liftEither :: Either TypeError a -> Elab a
liftEither (Left err) = throwError err
liftEither (Right val) = pure val

localSpan :: SourceSpan -> Elab a -> Elab a
localSpan sp action = do
    prev <- gets activeSpan
    modify (\s -> s{activeSpan = Just sp})
    result <- action
    modify (\s -> s{activeSpan = prev})
    pure result

localTrace :: Text -> Elab a -> Elab a
localTrace msg action = do
    prev <- gets elabTrace
    modify (\s -> s{elabTrace = msg : prev})
    result <- action
    modify (\s -> s{elabTrace = prev})
    pure result

catchElab :: Elab a -> (TypeDiagnostic -> Elab a) -> Elab a
catchElab (StateT action) handler = StateT $ \s ->
    case action s of
        Left diag -> runStateT (handler diag) s
        Right (res, s') -> Right (res, s')

tryElab :: Elab a -> Elab a -> Elab a
tryElab primary fallback = catchElab primary (\_ -> fallback)
