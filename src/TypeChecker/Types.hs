{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-16
-- modified: 2026-12-27

module TypeChecker.Types (
    Goal (..),
    MetaInfo (..),
    DataInfo (..),
    TypeError (..),
    UnivConstraint (..),
    TypeDiagnostic (..),
    Context (..),
    emptyContext,
    freshContext,
    definedAsTrue,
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
    freshLocal,
    enterBinder,
    openBinder,
    reserveNumbers,
    storedExpression,
    requireScoped,
    storeGlobalType,
    storeConstructor,
    storeData,
    storeRecord,
    plainDiagnostic,
    zonkExpr,
    zonkUnivInExpr,
    throwError,
    throwDiagnostic,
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
    LocalId (..),
    PrimOp (..),
    PrimType,
    RecordField (..),
    RecordInfo (..),
    Statement (..),
    UniverseLevel (..),
    typeRank,
    Visibility (..),
    isInternalName,
    isSourceIdentifier,
    localIdentifier,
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
    areConvertibleWith,
    deleteVar,
    emptyEnvironment,
    environmentFromList,
    environmentNames,
    evaluate,
    evaluateWeakHeadNormalForm,
    insertVar,
    unwrapGlued,
 )
import Parser (defaultFixityEnv)
import SourceResolution (separateBinders, separateTelescope)
import Substitution (freeVariables)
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
    | SolutionsNotChecked
    | VariableOutOfScope Identifier
    | QualifiedImportClash Identifier [Identifier]
    | TypeMismatch
        { expectedType :: Expression
        , actualType :: Expression
        }
    | -- | a reflexivity mismatch where one side is stuck on accessibility recursion,
      -- carrying the outermost named definition when known.
      ReflAccessFixMismatch Expression Expression (Maybe Identifier)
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
    | -- | a method reference before its declaration, with the containing class.
      MethodDeclaredLater Identifier Identifier
    | MissingField Identifier Identifier
    | DuplicateField Identifier Identifier
    | NestedFieldInLiteral Identifier Identifier
    | NotARecordValue Identifier Expression
    | RecordUpdateDependency Identifier Identifier Identifier
    | NoInstanceFound Expression
    | AmbiguousInstance Expression [Identifier]
    | -- | an instance gives a negation of this primitive type that is not the one of a prefix minus.
      NegationNotPrimitive PrimType
    | NonExhaustivePatternMatch Identifier [Identifier]
    | UnknownConstructor Identifier Identifier
    | ArityMismatch Identifier Int Int
    | OccursCheckFailed Int Expression
    | ScopeEscapeFailed Int Identifier Expression
    | NonStrictlyPositive Identifier Identifier
    | DatatypeInResultArgument Identifier Identifier
    | InvalidConstructorReturnType Identifier Identifier Expression
    | -- | two datatypes that need each other, each with the level of its sort.
      GroupSortMismatch Identifier UniverseLevel Identifier UniverseLevel
    | ReservedDataTypeName Identifier
    | -- | a datatype that a literal or a primitive operation names, declared in another way or not at all.
      NonstandardData Identifier
    | -- | a datatype with a constructor of the standard lists, and that constructor.
      ReservedListConstructor Identifier Identifier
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
    , contextNextMeta :: !Int
    {- ^ the number of the next metavariable. it only grows, so no two of a program share a number. -}
    , contextCoreBudget :: Maybe Int
    {- ^ the steps that one comparison of the core may take, when the user asked for more than usual. -}
    , contextTrustedNames :: Set Identifier
    {- ^ names declared by the standard prelude, which is verified when it is
    loaded. the list of the definitions that use an axiom leaves them out. an operator with one of these
    names is read by the rules of the elaborator for operators, while one that
    the program declares is an ordinary function.
    -}
    , contextEscaped :: [(Identifier, Identifier)]
    {- ^ global names with a variable that their stored form leaves unbound.
    such a variable would be read as another one with its number, so no
    elaboration may return a context that lists one, see requireClosed.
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
        , contextEscaped = []
        , contextActiveDefinitions = Set.empty
        , contextNextMeta = 0
        , contextCoreBudget = Nothing
        , contextTrustedNames = Set.empty
        }

-- | an empty context with the settings of another one, for the check of another module.
freshContext :: Context -> Context
freshContext context = emptyContext{contextCoreBudget = contextCoreBudget context}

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
the comparison identify proofs of one proposition, which compare equal, and see
which stuck eliminators return a proof, so those never contract.
-}
definitionallyEqual :: Context -> Expression -> Expression -> Bool
definitionallyEqual context =
    areConvertibleWith
        termType
        typeKind
        (contextEnv typesInScope)
  where
    typesInScope = typeConstructorContext context
    locals = contextLocals context
    isDatatype name =
        name `notElem` locals
            && let canonical = resolveAlias context name
                in Map.member canonical (contextData context) || Map.member canonical (contextRecords context)
    termType name
        | isDatatype name = Nothing
        | otherwise = Map.lookup name (contextTypes context)
    typeKind name
        | name `elem` locals = Map.lookup name (contextTypes context)
        | otherwise = Map.lookup name (contextTypes typesInScope)

{- | the form in which a context keeps an expression of a global name.

every binder gets a negative number, so no binder of a stored type, value or declaration has the
number of a variable that an elaboration has in scope, and a solution put below it is never captured.
an expression that still has a metavariable is kept as it is, see separateBinders.
-}
storedExpression :: Expression -> Expression
storedExpression expression
    | null (orderedMetaIds expression) = separateBinders expression
    | otherwise = expression

-- | the form in which a context keeps an expression of a name: a global name has no variable of its own around it, a local one may.
storedUnder :: Identifier -> Expression -> Expression
storedUnder name
    | isSourceIdentifier name = storedExpression
    | otherwise = id

-- | the variables with a number that an expression leaves free and that are not in a list.
unboundVariables :: [Identifier] -> Expression -> [Identifier]
unboundVariables bound expression = [name | name <- Set.toList (freeVariables expression), not (isSourceIdentifier name), name `notElem` bound]

-- | lists the variables that the stored form of a global name leaves unbound. a local name may mention those around it.
noteEscaped :: Identifier -> [Expression] -> Context -> Context
noteEscaped name stored context
    | not (isSourceIdentifier name) || null escaped = context
    | otherwise = context{contextEscaped = escaped ++ contextEscaped context}
  where
    escaped = [(name, variable) | expression <- stored, variable <- unboundVariables (contextLocals context) expression]

-- | record the type of a global name and nothing else about it.
storeGlobalType :: Identifier -> Expression -> Context -> Context
storeGlobalType name expressionType context =
    noteEscaped name [expressionType] context{contextTypes = Map.insert name (storedExpression expressionType) (contextTypes context)}

-- | record a constructor, which stands for itself in every environment.
storeConstructor :: Identifier -> Expression -> Context -> Context
storeConstructor name constructorType context =
    (storeGlobalType name constructorType context)
        { contextValues = Map.insert name (Variable name) (contextValues context)
        , contextEnv = insertVar name (VCon name []) (contextEnv context)
        , contextRuntimeEnv = insertVar name (VCon name []) (contextRuntimeEnv context)
        }

{- | record a datatype. its parameters are renamed together with their uses, since the arguments of
the type replace them one after another and must not mention a parameter that is still to be replaced.
-}
storeData :: Identifier -> DataInfo -> Context -> Context
storeData name info context = noteEscaped name [closed] context{contextData = Map.insert name stored (contextData context)}
  where
    closed = foldr (\(visibility, parameter, domain) body -> Pi visibility parameter domain body) (Tuple (dataUniverse info : map snd (dataConstructors info))) telescope
    telescope = dataParams info ++ dataIndices info
    everything = dataUniverse info : [domain | (_, _, domain) <- telescope] ++ map snd (dataConstructors info)
    (separated, rename) = separateTelescope telescope
    (parameters, indices) = splitAt (length (dataParams info)) separated
    stored
        | null (concatMap orderedMetaIds everything) =
            DataInfo parameters indices (rename (dataUniverse info)) [(constructor, rename constructorType) | (constructor, constructorType) <- dataConstructors info]
        | otherwise = info

-- | record a record or a class, with its parameters renamed as those of a datatype.
storeRecord :: Identifier -> RecordInfo -> Context -> Context
storeRecord name info context = noteEscaped name [closed] context{contextRecords = Map.insert name stored (contextRecords context)}
  where
    closed = foldr (\(visibility, parameter, domain) body -> Pi visibility parameter domain body) (Tuple (recordUniverse info : map recordFieldType (recordFields info))) (recordParams info)
    (parameters, rename) = separateTelescope (recordParams info)
    everything = recordUniverse info : [domain | (_, _, domain) <- recordParams info] ++ map recordFieldType (recordFields info)
    stored
        | null (concatMap orderedMetaIds everything) =
            info{recordParams = parameters, recordUniverse = rename (recordUniverse info), recordFields = [field{recordFieldType = rename (recordFieldType field)} | field <- recordFields info]}
        | otherwise = info

-- | bring a name with its type into scope, and forget any value that the name had.
extendContextType :: Identifier -> Expression -> Context -> Context
extendContextType identifier expressionType context =
    noteEscaped identifier [expressionType] context
        { contextTypes = Map.insert identifier (storedUnder identifier expressionType) (contextTypes context)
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

-- | bring a name with its type and value into scope. a definition, unlike a let, may use its own name.
extendContextDefWith :: Bool -> Identifier -> Expression -> Expression -> Context -> Context
extendContextDefWith allowSelfRecursion identifier givenType givenValue context =
    let expressionType = storedUnder identifier givenType
        expressionValue = storedUnder identifier givenValue
        oldEnv = contextEnv context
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
     in noteEscaped identifier [givenType, givenValue] context
            { contextTypes = Map.insert identifier expressionType (contextTypes context)
            , contextValues = Map.insert identifier expressionValue (contextValues context)
            , contextPartialWitnesses = Map.delete identifier (contextPartialWitnesses context)
            , contextEnv = insertVar identifier gluedValue oldEnv
            , contextRuntimeEnv = insertVar identifier runtimeValue oldRuntimeEnv
            , contextHidden = Set.delete identifier (contextHidden context)
            }

-- | record a partial definition, which the checker never unfolds and a run does.
extendContextPartialDefinition :: Identifier -> Expression -> Expression -> Context -> Context
extendContextPartialDefinition identifier givenType givenValue context =
    let expressionType = storedUnder identifier givenType
        expressionValue = storedUnder identifier givenValue
        oldRuntimeEnv = contextRuntimeEnv context
        runtimeValue =
            if isFunctionExpression expressionValue
                then evaluate recursiveRuntimeEnv expressionValue
                else evaluate oldRuntimeEnv expressionValue
        recursiveRuntimeEnv = insertVar identifier (evaluate recursiveRuntimeEnv expressionValue) oldRuntimeEnv
     in noteEscaped identifier [givenType, givenValue] context
            { contextTypes = Map.insert identifier expressionType (contextTypes context)
            , contextValues = Map.insert identifier expressionValue (contextValues context)
            , contextEnv = insertVar identifier (VNeutral (NVar identifier)) (contextEnv context)
            , contextRuntimeEnv = insertVar identifier runtimeValue oldRuntimeEnv
            , contextHidden = Set.delete identifier (contextHidden context)
            }

-- | record the members of a group, each with its type and value, and let every value use all of them.
extendContextMutualDefinitions :: [(Bool, Identifier, Expression, Expression)] -> Context -> Context
extendContextMutualDefinitions givenDefinitions context =
    let defs = [(isPartial, name, storedUnder name ty, storedUnder name body) | (isPartial, name, ty, body) <- givenDefinitions]
        compileEnv' =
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
        noted = foldr (\(_, name, ty, body) -> noteEscaped name [ty, body]) context givenDefinitions
     in noted
            { contextTypes = types'
            , contextValues = values'
            , contextPartialWitnesses = witnesses'
            , contextEnv = compileEnv'
            , contextRuntimeEnv = runtimeEnv'
            , contextHidden = foldr (\(_, name, _, _) acc -> Set.delete name acc) (contextHidden context) defs
            }

-- | record the term that shows that the type of a partial definition has a member.
recordPartialWitness :: Identifier -> Expression -> Context -> Context
recordPartialWitness identifier witness context =
    noteEscaped identifier [witness] context{contextPartialWitnesses = Map.insert identifier (storedUnder identifier witness) (contextPartialWitnesses context)}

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

{- | tells whether a name has the truth value true by its definition, for the guards of a match.
a parameter, a partial definition and a name that is still being checked have no definition here.
-}
definedAsTrue :: Context -> Identifier -> Bool
definedAsTrue context name = isTruthValue && isTrue
  where
    isTruthValue = fmap withoutLocation (Map.lookup name (contextTypes context)) == Just (Variable (Identifier "Bool"))
    isTrue = case unwrapGlued (evaluate (contextEnv context) (Variable name)) of
        VCon (Identifier "True") [] -> True
        _ -> False
    withoutLocation expression = case expression of
        Located _ inner -> withoutLocation inner
        _ -> expression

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
    , foreignSolutions :: !(Set Int)
    -- ^ the metavariables that were solved where a variable of theirs has another type or value than where they were made.
    , solutionsChecked :: !Bool
    -- ^ whether every solution so far was compared with the type of its metavariable.
    , nextAddedNumber :: !Integer
    -- ^ the odd number that the next binder added by the elaborator gets.
    , enteredNumbers :: !(Set LocalId)
    -- ^ the even numbers of the source binders that were already brought into scope.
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
        , foreignSolutions = Set.empty
        , solutionsChecked = True
        , nextAddedNumber = 1
        , enteredNumbers = Set.empty
        }

{- | a variable that this elaboration never had before, with the given spelling.
its number is odd and higher than those given earlier, so it differs from every binder of the source
text, from every binder that is stored or was renamed, and from every other variable added here.
-}
freshLocal :: Identifier -> Elab Identifier
freshLocal spelling = do
    number <- gets nextAddedNumber
    modify (\s -> s{nextAddedNumber = number + 2})
    pure (localIdentifier (LocalId number) spelling)

{- | brings a binder of a term into scope under a number that no other variable of this elaboration has.
the expressions given are those that the binder scopes over. a binder of the source text keeps its
number the first time. one that comes a second time, because the checker copied the text, and one that
the checker made are opened like the binder of a type. the caller renames the uses of the binder.
-}
enterBinder :: Context -> Identifier -> [Expression] -> Elab Identifier
enterBinder context binder scoped = do
    entered <- gets enteredNumbers
    case identifierLocalId binder of
        Just number@(LocalId value)
            | value >= 0, even value, Set.notMember number entered -> do
                modify (\s -> s{enteredNumbers = Set.insert number entered})
                pure binder
        _ -> openBinder context binder scoped

{- | brings the binder of a type into scope as a new variable, and the caller renames its uses.
there is one exception. an expression of this elaboration may hold a metavariable that was made below
the binder, whose solution can mention it. a new number would cut the two apart, so such a binder
keeps its number, while no variable in scope has it.
-}
openBinder :: Context -> Identifier -> [Expression] -> Elab Identifier
openBinder context binder scoped
    | Map.member binder (contextTypes context) = freshLocal binder
    | otherwise = do
        dependent <- anyMention (concatMap orderedMetaIds scoped)
        if dependent then pure binder else freshLocal binder
  where
    anyMention metaIds = case metaIds of
        [] -> pure False
        metaId : rest -> mayMention binder metaId >>= \found -> if found then pure True else anyMention rest

{- | keeps the numbers of some names from being given again.
an elaboration that starts from the result of another one, or in a scope that another one left,
meets variables that were added there.
-}
reserveNumbers :: [Identifier] -> Elab ()
reserveNumbers names = modify (\s -> s{nextAddedNumber = maximum (nextAddedNumber s : [value + 2 | Just (LocalId value) <- map identifierLocalId names, odd value])})

-- | tell whether an unsolved metavariable was made where a variable was in scope.
mayMention :: Identifier -> Int -> Elab Bool
mayMention name metaId = do
    solutions <- gets metaSubst
    registry <- gets metaRegistry
    case (Map.lookup metaId solutions, Map.lookup metaId registry) of
        (Just solution, _) -> or <$> traverse (mayMention name) (orderedMetaIds solution)
        (Nothing, Just info) -> pure (Map.member name (contextTypes (metaInfoContext info)))
        (Nothing, Nothing) -> pure False

recordRunFact :: Identifier -> Expression -> Integer -> Elab ()
recordRunFact name expr steps =
    modify (\s -> s{elabRunFacts = elabRunFacts s ++ [(name, expr, steps)]})

mergeRunFacts :: [(Identifier, Expression, Integer)] -> Context -> Context
mergeRunFacts facts ctx =
    ctx{contextRunFacts = contextRunFacts ctx ++ [(name, storedExpression expression, steps) | (name, expression, steps) <- facts]}

{- | runs an elaboration and refuses to hand back a result that keeps a
meta nothing determined. every declaration, definition, instance, run fact and
repl expression leaves the checker through this function, so a hole cannot be
stored in a context: a stored meta would stand for any term of its type.
only a written hole that the result reports as a goal stays legal, and a program with a goal is not accepted.

numbers of metas go on from those of the given context and are handed on with the new one, so a meta
that an earlier declaration left as a goal is never taken for one of this declaration.
-}
runElab :: StoredResult a => Context -> Elab a -> Either TypeDiagnostic a
runElab context action = do
    (result, finalState) <- runStateT action initialElabState{nextMetaId = contextNextMeta context}
    let added = concatMap orderedMetaIds (storedExpressions context result)
    requireNoLeftoverMetas (contextNextMeta context) finalState (reportedGoals result) added
    requireCheckedSolutions finalState result
    requireClosed (escapedVariables result)
    pure (continueMetas (nextMetaId finalState) result)

{- | refuses to store a declaration whose solved metas were not compared with their types.
the comparison is a step of the elaboration, since it can still decide a universe level, so a
declaration that leaves it out is a fault of the checker. it must stop the program: a type could hide a
level in a meta, and a proof found in a branch could be stored where it proves something else.
-}
requireCheckedSolutions :: StoredResult a => ElabState -> a -> Either TypeDiagnostic ()
requireCheckedSolutions finalState result
    | solutionsChecked finalState || not (keepsDeclarations result) = Right ()
    | otherwise = Left (plainDiagnostic SolutionsNotChecked){diagTrace = elabTrace finalState}

{- | refuses a result that stores a global name with an unbound variable.
the checker binds every variable where it brings it into scope, so this finds a fault of the checker
and not one of the program. it must still stop the program: a later elaboration can have another
variable with that number, and the two would be taken for one.
-}
requireClosed :: [(Identifier, Identifier)] -> Either TypeDiagnostic ()
requireClosed escaped = case escaped of
    [] -> Right ()
    (name, variable) : _ ->
        Left (plainDiagnostic (VariableOutOfScope variable)){diagTrace = ["while storing '" <> unIdentifier name <> "'"]}

-- | refuses an expression that mentions a variable with a number that a context does not have.
requireScoped :: Context -> Expression -> Elab ()
requireScoped context expression = mapM_ (throwError . VariableOutOfScope) (unboundVariables (contextLocals context) expression)

{- | refuses a stored meta that nothing determined, and builds the error for the first one.
a leftover instance is reported as a missing instance, any other meta as an implicit argument that cannot
be synthesized. the metas are those of the expressions as they are stored, so one that has a solution
which was not put in its place is refused as well. a meta with a number below the first one of
this elaboration belongs to a goal that an earlier declaration reported.
-}
requireNoLeftoverMetas :: Int -> ElabState -> [Goal] -> [Int] -> Either TypeDiagnostic ()
requireNoLeftoverMetas firstNumber finalState goals stored = case filter isLeftover stored of
    [] -> Right ()
    mId : _ -> Left (maybe (plainDiagnostic (CannotSynthesizeImplicit Nothing (MetaVar mId))) (leftoverDiagnostic finalState mId) (Map.lookup mId (metaRegistry finalState)))
  where
    reported = Set.fromList (map goalId goals)
    isLeftover mId = mId >= firstNumber && Set.notMember mId reported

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

{- | what a result of an elaboration keeps, so the runner can look for metas that nothing determined.
the entries that the context had before were scanned when they were added.
-}
class StoredResult a where
    -- | the expressions that the result adds to the given context.
    storedExpressions :: Context -> a -> [Expression]

    -- | the global names of a result with a variable they leave unbound.
    escapedVariables :: a -> [(Identifier, Identifier)]
    escapedVariables _ = []

    -- | the goals that the result reports to the user.
    reportedGoals :: a -> [Goal]
    reportedGoals _ = []

    -- | whether the result is a context with new declarations.
    keepsDeclarations :: a -> Bool
    keepsDeclarations _ = False

    -- | hands the number of the next meta on to the context of the result.
    continueMetas :: Int -> a -> a
    continueMetas _ = id

instance StoredResult Expression where
    storedExpressions _ expression = [expression]

instance StoredResult Bool where
    storedExpressions _ _ = []

instance StoredResult () where
    storedExpressions _ _ = []

instance StoredResult Identifier where
    storedExpressions _ _ = []

instance StoredResult Goal where
    storedExpressions _ _ = []
    reportedGoals goal = [goal]

instance StoredResult Visibility where
    storedExpressions _ _ = []

instance StoredResult RecordField where
    storedExpressions _ field = [recordFieldType field]

instance StoredResult a => StoredResult [a] where
    storedExpressions base = concatMap (storedExpressions base)
    escapedVariables = concatMap escapedVariables
    reportedGoals = concatMap reportedGoals
    keepsDeclarations = any keepsDeclarations
    continueMetas number = map (continueMetas number)

instance StoredResult a => StoredResult (Maybe a) where
    storedExpressions base = concatMap (storedExpressions base)
    escapedVariables = concatMap escapedVariables
    reportedGoals = concatMap reportedGoals
    keepsDeclarations = any keepsDeclarations
    continueMetas number = fmap (continueMetas number)

instance (StoredResult a, StoredResult b) => StoredResult (a, b) where
    storedExpressions base (first, second) = storedExpressions base first ++ storedExpressions base second
    escapedVariables (first, second) = escapedVariables first ++ escapedVariables second
    reportedGoals (first, second) = reportedGoals first ++ reportedGoals second
    keepsDeclarations (first, second) = keepsDeclarations first || keepsDeclarations second
    continueMetas number (first, second) = (continueMetas number first, continueMetas number second)

instance (StoredResult a, StoredResult b, StoredResult c) => StoredResult (a, b, c) where
    storedExpressions base (first, second, third) = storedExpressions base (first, (second, third))
    escapedVariables (first, second, third) = escapedVariables (first, (second, third))
    reportedGoals (first, second, third) = reportedGoals (first, (second, third))
    keepsDeclarations (first, second, third) = keepsDeclarations (first, (second, third))
    continueMetas number (first, second, third) = (continueMetas number first, continueMetas number second, continueMetas number third)

instance (StoredResult a, StoredResult b, StoredResult c, StoredResult d) => StoredResult (a, b, c, d) where
    storedExpressions base (first, second, third, fourth) = storedExpressions base ((first, second), (third, fourth))
    escapedVariables (first, second, third, fourth) = escapedVariables ((first, second), (third, fourth))
    reportedGoals (first, second, third, fourth) = reportedGoals ((first, second), (third, fourth))
    keepsDeclarations (first, second, third, fourth) = keepsDeclarations ((first, second), (third, fourth))
    continueMetas number (first, second, third, fourth) = (continueMetas number first, continueMetas number second, continueMetas number third, continueMetas number fourth)

instance StoredResult Context where
    escapedVariables = contextEscaped
    keepsDeclarations _ = True
    continueMetas number context = context{contextNextMeta = max number (contextNextMeta context)}
    storedExpressions base context =
        added contextTypes
            ++ added contextValues
            ++ added contextPartialWitnesses
            ++ concatMap dataExpressions (added contextData)
            ++ concatMap recordExpressions (added contextRecords)
            ++ concatMap (map snd) (added contextClassDefaults)
            ++ [expression | (_, expression, _) <- drop (length (contextRunFacts base)) (contextRunFacts context)]
      where
        added :: (Context -> Map Identifier entry) -> [entry]
        added table = Map.elems (Map.difference (table context) (table base))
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

-- | fail elaboration with a prebuilt diagnostic, preserving its span and trace.
throwDiagnostic :: TypeDiagnostic -> Elab a
throwDiagnostic = lift . Left

zonkTypeError :: Map Int Expression -> TypeError -> TypeError
zonkTypeError substMap err = case err of
    TypeMismatch expected actual -> TypeMismatch (zonkExpr substMap expected) (zonkExpr substMap actual)
    ReflAccessFixMismatch expected actual stuckName -> ReflAccessFixMismatch (zonkExpr substMap expected) (zonkExpr substMap actual) stuckName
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
