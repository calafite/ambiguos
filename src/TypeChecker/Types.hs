{-# LANGUAGE OverloadedStrings #-}

module TypeChecker.Types
    ( Goal (..)
    , MetaInfo (..)
    , DataInfo (..)
    , TypeError (..)
    , UnivConstraint (..)
    , TypeDiagnostic (..)
    , Context (..)
    , emptyContext
    , typeConstructorContext
    , weakHeadNormalType
    , extendContextType
    , extendContextDefinition
    , extendContextPartialDefinition
    , extendContextMutualDefinitions
    , lookupContext
    , lookupVisible
    , resolveAlias
    , ElabState (..)
    , Elab
    , runElab
    , plainDiagnostic
    , zonkExpr
    , throwError
    , liftEither
    , localSpan
    , localTrace
    , catchElab
    , tryElab
    ) where

import AST
    ( CaseBranch (..)
    , Clause (..)
    , Expression (..)
    , Fixity (..)
    , Guard (..)
    , GuardedRhs (..)
    , Identifier (..)
    , RecordInfo (..)
    , Statement (..)
    , UniverseLevel (..)
    , Visibility (..)
    , isInternalName
    )
import Control.Monad.State.Strict (StateT (..), evalStateT, gets, modify)
import Control.Monad.Trans (lift)
import Data.Map.Strict (Map)
import qualified Data.Map.Lazy as LazyMap
import qualified Data.Map.Strict as Map
import qualified Data.Maybe as Maybe
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Text (Text)
import Diagnostics (SourceSpan (..))
import Evaluation
    ( Environment
    , Neutral (..)
    , Value (..)
    , emptyEnvironment
    , evaluate
    , evaluateWeakHeadNormalForm
    )
import Parser (defaultFixityEnv)
import TypeChecker.Primitives (primitiveTypes, primitiveValues)

data Goal = Goal
    { goalId :: !Int
    , goalName :: !(Maybe Identifier)
    , goalExpected :: !Expression
    , goalLocals :: ![(Identifier, Expression)]
    , goalRefinements :: ![(Identifier, Expression)]
    , goalConstraints :: ![Expression]
    }
    deriving (Eq, Show)

data MetaInfo = MetaInfo
    { metaInfoName :: !(Maybe Identifier)
    , metaIsUserHole :: !Bool
    , metaInfoExpected :: !Expression
    , metaInfoContext :: !Context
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
    | InvalidConstructorReturnType Identifier Identifier Expression
    | ReservedDataTypeName Identifier
    | NonTerminatingDefinition Identifier
    | UnsolvedMetavariable Int
    | UniverseInconsistency Text
    | CannotDerive Identifier Identifier Text
    -- ^ A class that cannot be derived for a type, and why.
    deriving (Eq, Show)

-- | Universe level constraints.
data UnivConstraint
    = ULeq UniverseLevel UniverseLevel  -- l1 <= l2
    | ULt UniverseLevel UniverseLevel   -- l1 < l2  (i.e., l1 + 1 <= l2)
    deriving (Eq, Show)

data TypeDiagnostic = TypeDiagnostic
    { diagSpan      :: !(Maybe SourceSpan)
    , diagTrace     :: ![Text]
    , diagError     :: !TypeError
    , diagMetaNames :: !(Map Int Identifier)
    } deriving (Eq, Show)

plainDiagnostic :: TypeError -> TypeDiagnostic
plainDiagnostic err = TypeDiagnostic Nothing [] err Map.empty

data Context = Context
    { contextTypes :: Map Identifier Expression
    , contextValues :: Map Identifier Expression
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
    -- ^ Qualified names brought in by imports (@R.Stack@), mapped to the
    -- canonical, module-internal name of the entity they denote (@Stack@).
    -- The qualified name's own entries are shared with the canonical
    -- entity's; this map serves name-level lookups (patterns, records, data
    -- type heads) that have no value to follow.
    , contextHidden :: Set Identifier
    -- ^ Canonical names that are present only to back imported entities
    -- (qualified imports, names left out by selective or hiding imports):
    -- imported types and qualified names may refer to them, source code
    -- may not name them unqualified.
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
                , dataUniverse = Universe (UFixed (-1))
                , dataConstructors = []
                }
            )
        ]

emptyContext :: Context
emptyContext =
    Context
        { contextTypes = primitiveTypes
        , contextValues = primitiveValues
        , contextEnv = Map.map (evaluate emptyEnvironment) primitiveValues
        , contextRuntimeEnv = Map.map (evaluate emptyEnvironment) primitiveValues
        , contextLocals = []
        , contextData = builtinData
        , contextFixities = defaultFixityEnv
        , contextRecords = Map.empty
        , contextInstances = Map.empty
        , contextClassDefaults = Map.empty
        , contextClassSuperclasses = Map.empty
        , contextAliases = Map.empty
        , contextHidden = Set.empty
        }

typeConstructorContext :: Context -> Context
typeConstructorContext context =
    let typeConTypes =
            Map.fromList
                [ ( name
                  , foldr
                      (\(vis, p, ty) codom -> Pi vis p ty codom)
                      (dataUniverse info)
                      (dataParams info)
                  )
                | (name, info) <- Map.toList (contextData context)
                ]
        typeConNames = Map.keys typeConTypes
     in context
            { contextTypes = Map.union typeConTypes (contextTypes context)
            , contextEnv = foldr Map.delete (contextEnv context) typeConNames
            , contextRuntimeEnv = foldr Map.delete (contextRuntimeEnv context) typeConNames
            }

-- | Weak-head normal form of a type. Data type names evaluate to neutral
-- type constructors, except a name that is also a constructor (@Unit@,
-- @Pair@): it keeps its constructor value, so that a function applied to a
-- constructor term inside a type (@field (Pair x y)@) computes. Both
-- readings quote back to the same expression.
weakHeadNormalType :: Context -> Expression -> Expression
weakHeadNormalType context =
    evaluateWeakHeadNormalForm (foldr Map.delete (contextEnv context) typeOnlyNames)
  where
    constructorNames = Set.fromList [constructor | info <- Map.elems (contextData context), (constructor, _) <- dataConstructors info]
    typeOnlyNames = filter (`Set.notMember` constructorNames) (Map.keys (contextData context))

extendContextType :: Identifier -> Expression -> Context -> Context
extendContextType identifier expressionType context =
    context
        { contextTypes = Map.insert identifier expressionType (contextTypes context)
        , contextEnv = Map.delete identifier (contextEnv context)
        , contextRuntimeEnv = Map.delete identifier (contextRuntimeEnv context)
        , contextLocals = identifier : contextLocals context
        , contextHidden = Set.delete identifier (contextHidden context)
        }

extendContextDefinition :: Identifier -> Expression -> Expression -> Context -> Context
extendContextDefinition identifier expressionType expressionValue context =
    let oldEnv = contextEnv context
        unfoldedValue =
            if isFunctionExpression expressionValue
                then evaluate recursiveEnv expressionValue
                else evaluate oldEnv expressionValue
        gluedValue = VGlued (NVar identifier) unfoldedValue
        recursiveEnv = Map.insert identifier gluedValue oldEnv
        oldRuntimeEnv = contextRuntimeEnv context
        runtimeValue =
            if isFunctionExpression expressionValue
                then evaluate recursiveRuntimeEnv expressionValue
                else evaluate oldRuntimeEnv expressionValue
        recursiveRuntimeEnv = Map.insert identifier runtimeValue oldRuntimeEnv
     in context
            { contextTypes = Map.insert identifier expressionType (contextTypes context)
            , contextValues = Map.insert identifier expressionValue (contextValues context)
            , contextEnv = Map.insert identifier gluedValue oldEnv
            , contextRuntimeEnv = Map.insert identifier runtimeValue oldRuntimeEnv
            , contextHidden = Set.delete identifier (contextHidden context)
            }

extendContextPartialDefinition :: Identifier -> Expression -> Expression -> Context -> Context
extendContextPartialDefinition identifier expressionType expressionValue context =
    let oldRuntimeEnv = contextRuntimeEnv context
        runtimeValue = if isFunctionExpression expressionValue
            then evaluate recursiveRuntimeEnv expressionValue
            else evaluate oldRuntimeEnv expressionValue
        recursiveRuntimeEnv = Map.insert identifier (evaluate recursiveRuntimeEnv expressionValue) oldRuntimeEnv
     in context
            { contextTypes = Map.insert identifier expressionType (contextTypes context)
            , contextValues = Map.insert identifier expressionValue (contextValues context)
            , contextEnv = Map.insert identifier (VNeutral (NVar identifier)) (contextEnv context)
            , contextRuntimeEnv = Map.insert identifier runtimeValue oldRuntimeEnv
            , contextHidden = Set.delete identifier (contextHidden context)
            }

extendContextMutualDefinitions :: [(Bool, Identifier, Expression, Expression)] -> Context -> Context
extendContextMutualDefinitions defs context =
    let compileEnv' =
            foldr
                (\(isPartial, name, _, body) acc ->
                    let val =
                            if isPartial
                                then VNeutral (NVar name)
                                else VGlued (NVar name) (evaluate compileEnv' body)
                     in LazyMap.insert name val acc)
                (contextEnv context)
                defs
        runtimeEnv' =
            foldr
                (\(_, name, _, body) acc ->
                    LazyMap.insert name (evaluate runtimeEnv' body) acc)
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
     in context
            { contextTypes = types'
            , contextValues = values'
            , contextEnv = compileEnv'
            , contextRuntimeEnv = runtimeEnv'
            , contextHidden = foldr (\(_, name, _, _) acc -> Set.delete name acc) (contextHidden context) defs
            }

-- Recursive definitions are represented by closures whose environment contains
-- their own binding.  Restricting this knot to lambdas is important: a bare
-- value redefinition such as `a = successor a` must read the old environment,
-- not recursively force itself.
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

-- | Looks up a name written in source: like 'lookupContext', but names kept
-- only to back imported entities ('contextHidden') are out of scope. Internal
-- names (field functions) stay in scope: source code cannot write them, but
-- elaborated terms, which are elaborated again, refer to them.
lookupVisible :: Identifier -> Context -> Either TypeError Expression
lookupVisible identifier context
    | Set.member identifier (contextHidden context) && not (isInternalName identifier) = Left (UnboundVariable identifier)
    | otherwise = lookupContext identifier context

-- | The canonical name of a qualified import name; other names are their own
-- canonical name.
resolveAlias :: Context -> Identifier -> Identifier
resolveAlias context identifier =
    Map.findWithDefault identifier identifier (contextAliases context)

data ElabState = ElabState
    { nextMetaId :: !Int
    , metaSubst :: !(Map Int Expression)
    , metaRegistry :: !(Map Int MetaInfo)
    , activeSpan :: !(Maybe SourceSpan)
    , elabTrace  :: ![Text]
    , nextUnivVar :: !Int
    , univConstraints :: ![UnivConstraint]
    , pendingInstances :: ![(Expression, Context, Expression)]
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
        , pendingInstances = []
        }

runElab :: Elab a -> Either TypeDiagnostic a
runElab action = evalStateT action initialElabState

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
    ExpectedFunctionType actual -> ExpectedFunctionType (zonkExpr substMap actual)
    UnexpectedNonExplicitArgument vis actual -> UnexpectedNonExplicitArgument vis (zonkExpr substMap actual)
    ExpectedUniverse actual -> ExpectedUniverse (zonkExpr substMap actual)
    CannotSynthesizeType term -> CannotSynthesizeType (zonkExpr substMap term)
    CannotMatchOnNonDataType term -> CannotMatchOnNonDataType (zonkExpr substMap term)
    ExpectedDataType term -> ExpectedDataType (zonkExpr substMap term)
    NotARecordValue subject term -> NotARecordValue subject (zonkExpr substMap term)
    NoInstanceFound domain -> NoInstanceFound (zonkExpr substMap domain)
    AmbiguousInstance domain names -> AmbiguousInstance (zonkExpr substMap domain) names
    OccursCheckFailed i term -> OccursCheckFailed i (zonkExpr substMap term)
    ScopeEscapeFailed i var term -> ScopeEscapeFailed i var (zonkExpr substMap term)
    InvalidConstructorReturnType dName cName expr -> InvalidConstructorReturnType dName cName (zonkExpr substMap expr)
    other -> other

zonkExpr :: Map Int Expression -> Expression -> Expression
zonkExpr substMap expr = case expr of
    MetaVar i -> Maybe.maybe (MetaVar i) (zonkExpr substMap) (Map.lookup i substMap)
    Application vis f a -> Application vis (zonkExpr substMap f) (zonkExpr substMap a)
    Lambda vis p ty body -> Lambda vis p (fmap (zonkExpr substMap) ty) (zonkExpr substMap body)
    Pi vis p d c -> Pi vis p (zonkExpr substMap d) (zonkExpr substMap c)
    Let p ty d b -> Let p (fmap (zonkExpr substMap) ty) (zonkExpr substMap d) (zonkExpr substMap b)
    Case target mMotive branches ->
        Case
            (zonkExpr substMap target)
            (fmap (\(mv, mt) -> (mv, zonkExpr substMap mt)) mMotive)
            (map zonkBranch branches)
      where
        zonkBranch (CaseBranch pat rhss wheres) =
            CaseBranch pat (map zonkRhs rhss) (map zonkStmt wheres)
        zonkStmt (Definition p n mty e) =
            Definition p n (fmap (zonkExpr substMap) mty) (zonkExpr substMap e)
        zonkStmt (FunctionDefinition p n mty clauses) =
            FunctionDefinition p n (fmap (zonkExpr substMap) mty) (map zonkClause clauses)
        zonkStmt (FunctionClause clause) =
            FunctionClause (zonkClause clause)
        zonkStmt (TypeSignature n ty) =
            TypeSignature n (zonkExpr substMap ty)
        zonkStmt otherStmt = otherStmt
        zonkClause (Clause n pats rhss ws) =
            Clause n pats (map zonkRhs rhss) (map zonkStmt ws)
        zonkRhs (GuardedRhs guards body) =
            GuardedRhs (map zonkGuard guards) (zonkExpr substMap body)
        zonkGuard (BoolGuard cond) = BoolGuard (zonkExpr substMap cond)
        zonkGuard (PatGuard pat rhsExpr) = PatGuard pat (zonkExpr substMap rhsExpr)
    Annotation t ty -> Annotation (zonkExpr substMap t) (zonkExpr substMap ty)
    Located sp e -> Located sp (zonkExpr substMap e)
    Projection term field -> Projection (zonkExpr substMap term) field
    RecordLiteral recName fields ->
        RecordLiteral recName [(field, zonkExpr substMap value) | (field, value) <- fields]
    Tuple elements -> Tuple (map (zonkExpr substMap) elements)
    other -> other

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
