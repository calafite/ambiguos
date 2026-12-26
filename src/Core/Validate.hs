{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-07
-- modified: 2026-12-26

{- | independent validation of a core signature: deterministic namespaces,
well-sorted types, inductive-family telescopes with uniform parameters,
mutual groups that are one inductive definition, conservative strict positivity per group, and checked definitions.
errors are reported in a fixed order: namespaces, ordinary types, data
declarations, definitions, termination, positivity, declaration order, partial witnesses, and
run facts. every phase looks at every item, whatever the phases before it found.
-}
module Core.Validate (
    GlobalNamespace (..),
    ValidationError (..),
    validateGlobalEnv,
    validateClosedGlobalEnv,
    collectGlobalEnvErrors,
    collectClosedGlobalEnvErrors,
) where

import AST (Identifier (..), Visibility (..))
import Control.Monad (forM_, unless, when)
import Control.Monad.State.Strict (StateT (..), evalStateT, get, put)
import Core.Check (CoreError, check, convertible, inferSort, weakHeadNormalize)
import Core.Check.Case (reduceCase)
import Core.DatatypeGroup (GroupFault, groupFaults, peelNormalized)
import Core.DeclarationOrder (dependentsOf, globalReferences)
import Core.Error (CoreError (ByRunComputesFalse, ByRunNotClosed, ConversionFuelExhausted, ExpectedSort, LevelComparisonExhausted))
import Core.Level (Level, levelAtMostChecked, levelIsZero)
import Core.Syntax (DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), alternativeBody)
import Core.Term (applicationSpine, isClosedCore, substituteTop)
import Core.Termination (unjustifiedDefinitions)
import Data.Either (lefts, partitionEithers)
import Data.Graph (SCC (..), stronglyConnComp)
import Data.List (nub, sort)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set

data GlobalNamespace = OrdinaryType | Definition | DataType | DataConstructor
    deriving (Eq, Ord, Show)

data ValidationError
    = DuplicateGlobalName !Identifier ![GlobalNamespace]
    | ConstructorInMultipleData !Identifier ![Identifier]
    | InvalidGlobalType !Identifier !CoreError
    | DefinitionWithoutType !Identifier
    | DefinitionOfDataConstant !Identifier
    | InvalidGlobalDefinition !Identifier !CoreError
    | InvalidDataType !Identifier !CoreError
    | DataResultNotSort !Identifier !Term
    | InvalidDataParameterCount !Identifier !Int !Int
    | InvalidConstructorType !Identifier !Identifier !CoreError
    | ConstructorTelescopeTooShort !Identifier !Identifier !Int !Int
    | ConstructorResultMismatch !Identifier !Identifier !Term
    | ConstructorResultArity !Identifier !Identifier !Int !Int
    | ConstructorResultVisibility !Identifier !Identifier !Int !Visibility !Visibility
    | NonUniformDataParameter !Identifier !Identifier !Int !Term !Term
    | ConstructorParameterDomainMismatch !Identifier !Identifier !Int !Term !Term
    | ConstructorFieldUniverseTooLarge !Identifier !Identifier !Level !Level
    | NonStrictlyPositive !Identifier !Identifier !Identifier
    | UnevenDatatypeGroup !GroupFault
    | DatatypeInResultArgument !Identifier !Identifier !GlobalRef
    | DatatypeInOwnKind !Identifier !GlobalRef
    | PartialWitnessWithoutType !Identifier
    | PartialAlsoDefined !Identifier
    | InvalidPartialWitness !Identifier !CoreError
    | InvalidPartialBody !Identifier !CoreError
    | CyclicPartialWitness !Identifier
    | NonTerminatingCoreDefinition !Identifier
    | UnjustifiedGlobalAxiom !Identifier
    | InvalidRunFact !Identifier !CoreError
    deriving (Eq, Show)

{- | validate a global environment. the environment is immutable, and the first
error of the collected list is returned.
-}
validateGlobalEnv :: GlobalEnv -> Either ValidationError ()
validateGlobalEnv env = case collectGlobalEnvErrors env of
    [] -> Right ()
    firstError : _ -> Left firstError

{- | collect every error of the open-environment checks, phase after phase.

no phase waits for the one before it, because an error of an earlier phase may
be a mere limit of the core that the caller lets pass, and it must not hide an
error of a later phase that the caller would refuse. this is safe on an
environment that is not well typed: each analysis is total, reductions have a
budget, and an analysis that cannot finish reports that as its own error, so a
bad environment can only add errors. a definition is checked as a whole and
reports its first error; every other item reports all it can.
-}
collectGlobalEnvErrors :: GlobalEnv -> [ValidationError]
collectGlobalEnvErrors env =
    concat
        [ namespaceErrors env
        , lefts (map validateType (Map.toAscList (globalTypes env)))
        , concatMap (dataErrors env) (Map.toAscList (globalDataDeclarations env))
        , lefts (map validateDefinition (Map.toAscList (globalDefinitions env)))
        , map NonTerminatingCoreDefinition (unjustifiedDefinitions env)
        , positivityErrors env
        , declarationOrderErrors env
        , partialErrors env
        , runFactErrors env
        ]
  where
    validateType (name, ty) =
        either (Left . InvalidGlobalType name) (const (Right ())) (inferSort env [] ty)
    validateDefinition (name, body) = case Map.lookup name (globalTypes env) of
        Nothing -> Left (DefinitionWithoutType name)
        Just ty -> either (Left . InvalidGlobalDefinition name) Right (check env [] body ty)

{- | require every declared type to have a definition or partial witness. the
open-environment checks come first; the first missing inhabitant is returned
when they all pass.
-}
validateClosedGlobalEnv :: GlobalEnv -> Either ValidationError ()
validateClosedGlobalEnv env = case collectClosedGlobalEnvErrors Set.empty env of
    [] -> Right ()
    firstError : _ -> Left firstError

{- | collect every error of the open checks and every type that has neither a
definition nor a partial witness. the names given are left out of that last
list, because their body could not be lowered and that failure is already
reported where it happened.
-}
collectClosedGlobalEnvErrors :: Set Identifier -> GlobalEnv -> [ValidationError]
collectClosedGlobalEnvErrors skipped env = collectGlobalEnvErrors env ++ map UnjustifiedGlobalAxiom missing
  where
    missing =
        [ name
        | name <- Map.keys (globalTypes env)
        , Map.notMember name (globalDefinitions env)
        , Map.notMember name (globalPartialWitnesses env)
        , Set.notMember name skipped
        ]

-- | every namespace error, one per offending name, constructors first.
namespaceErrors :: GlobalEnv -> [ValidationError]
namespaceErrors env =
    [ConstructorInMultipleData constructor (sort owners) | (constructor, owners) <- Map.toAscList ownersOf, length owners > 1]
        ++ lefts (map checkName (Set.toAscList names))
  where
    ownersOf = Map.fromListWith (++) [(constructor, [owner]) | (owner, declaration) <- Map.toList (globalDataDeclarations env), constructor <- Map.keys (coreDataConstructors declaration)]
    constructorNames = Map.keysSet ownersOf
    dataNames = Map.keysSet (globalDataDeclarations env)
    names = Set.unions [Map.keysSet (globalTypes env), Map.keysSet (globalDefinitions env), Map.keysSet (globalPartialWitnesses env), dataNames, constructorNames]
    checkName name =
        let declared =
                [OrdinaryType | Map.member name (globalTypes env)]
                    ++ [DataType | Set.member name dataNames]
                    ++ [DataConstructor | Set.member name constructorNames]
         in if length declared > 1 && OrdinaryType `elem` declared
                then Left (DuplicateGlobalName name declared)
                else
                    if (Map.member name (globalDefinitions env) || Map.member name (globalPartialWitnesses env))
                        && (Set.member name dataNames || Set.member name constructorNames)
                        then Left (DefinitionOfDataConstant name)
                        else
                            if Map.member name (globalDefinitions env) && Map.member name (globalPartialWitnesses env)
                                then Left (PartialAlsoDefined name)
                                else
                                    if Map.member name (globalPartialWitnesses env) && Map.notMember name (globalTypes env)
                                        then Left (PartialWitnessWithoutType name)
                                        else Right ()


-- | what the constructors of a datatype are checked against: its name, the binders of its kind, its sort, and how many binders are parameters.
data DataHeader = DataHeader
    { headerName :: !Identifier
    , headerBinders :: ![(Visibility, Term)]
    , headerSort :: !Term
    , headerParameters :: !Int
    }

{- | every error of one inductive declaration. a kind that is not a telescope
ending in a sort leaves nothing to compare the constructors with, so it is the
only error then; otherwise each constructor is checked on its own.
-}
dataErrors :: GlobalEnv -> (Identifier, DataDecl) -> [ValidationError]
dataErrors env (name, declaration) = case dataHeader env name declaration of
    Left failure -> [failure]
    Right header -> concatMap (constructorErrors env header) (Map.toAscList (coreDataConstructors declaration))

-- | read the kind of a datatype: it must be well sorted, end in a sort, and have room for its parameters.
dataHeader :: GlobalEnv -> Identifier -> DataDecl -> Either ValidationError DataHeader
dataHeader env name declaration = do
    either (Left . InvalidDataType name) (const (Right ())) (inferSort env [] (coreDataType declaration))
    (binders, result) <- either (Left . InvalidDataType name) Right (peelNormalized env (coreDataType declaration))
    dataSort <- case result of
        Sort level -> Right (Sort level)
        _ -> Left (DataResultNotSort name result)
    let total = length binders
        parameters = coreDataParameterCount declaration
    if parameters < 0 || parameters > total then Left (InvalidDataParameterCount name parameters total) else Right ()
    pure (DataHeader name binders dataSort parameters)

{- | every error of one constructor: its type as a whole, the type it returns, and
each parameter and field. they do not depend on each other, so one that cannot
be decided leaves the others to be reported; the same error found twice is
listed once.
-}
constructorErrors :: GlobalEnv -> DataHeader -> (Identifier, Term) -> [ValidationError]
constructorErrors env header (constructor, constructorType) =
    nub (lefts [invalid (() <$ inferSort env [] constructorType)] ++ telescopeErrors)
  where
    invalid = either (Left . InvalidConstructorType (headerName header) constructor) Right
    telescopeErrors = case invalid (peelNormalized env constructorType) of
        Left failure -> [failure]
        Right (binders, result) ->
            lefts [checkConstructorResult env header constructor (length binders) result]
                ++ lefts (zipWith3 (checkConstructorBinder env header constructor) [0 ..] (scopes (map snd binders)) (map snd binders))
    scopes = scanl (flip (:)) []

{- | the type a constructor returns must be its datatype, applied to as many
arguments as the kind takes, with the same visibilities, and the parameters
must be the first variables of the constructor in their order.
-}
checkConstructorResult :: GlobalEnv -> DataHeader -> Identifier -> Int -> Term -> Either ValidationError ()
checkConstructorResult env header constructor binderCount result = do
    unless (binderCount >= parameters) (Left (ConstructorTelescopeTooShort name constructor binderCount parameters))
    unless (headTerm == Global (DataRef name)) (Left (ConstructorResultMismatch name constructor result))
    unless (length arguments == total) (Left (ConstructorResultArity name constructor total (length arguments)))
    forM_ (zip3 [0 ..] (map fst (headerBinders header)) arguments) $ \(position, expected, (actual, _)) ->
        unless (expected == actual) (Left (ConstructorResultVisibility name constructor position expected actual))
    forM_ (zip [0 .. parameters - 1] (map snd arguments)) $ \(position, actual) -> do
        let expected = Bound (binderCount - 1 - position)
        same <- either (Left . InvalidConstructorType name constructor) Right (convertible env expected actual)
        unless same (Left (NonUniformDataParameter name constructor position expected actual))
  where
    name = headerName header
    parameters = headerParameters header
    total = length (headerBinders header)
    (headTerm, arguments) = applicationSpine result

{- | a binder of a constructor, in the scope of the binders before it. a parameter
must have the type the kind gives it, and a field must fit the universe of the
datatype. a proposition takes a field of any universe.
-}
checkConstructorBinder :: GlobalEnv -> DataHeader -> Identifier -> Int -> [Term] -> Term -> Either ValidationError ()
checkConstructorBinder env header constructor position locals domain
    | position < headerParameters header = do
        let expected = snd (headerBinders header !! position)
        same <- invalid (convertible env expected domain)
        unless same (Left (ConstructorParameterDomainMismatch name constructor position expected domain))
    | otherwise = invalid (inferSort env locals domain) >>= checkFieldSort (headerSort header)
  where
    name = headerName header
    invalid = either (Left . InvalidConstructorType name constructor) Right
    checkFieldSort dataSort fieldSort = case (dataSort, fieldSort) of
        (Sort dataLevel, Sort fieldLevel)
            | levelIsZero dataLevel -> Right ()
            | otherwise -> case levelAtMostChecked fieldLevel dataLevel of
                Left _ -> invalid (Left LevelComparisonExhausted)
                Right True -> Right ()
                Right False -> Left (ConstructorFieldUniverseTooLarge name constructor fieldLevel dataLevel)
        _ -> Left (InvalidConstructorType name constructor (ExpectedSort fieldSort))

{- | collect every datatype reachable through a term and its transparent
definitions. normalization and traversal share a fuel budget; repeated stuck
structure is summarized syntactically, so uncertainty never proves absence.
fuel exhaustion is returned as an error for callers to reject.
-}
occurrences :: GlobalEnv -> Term -> Either CoreError (Set Identifier)
occurrences env rootTerm = evalStateT (go [] rootTerm) 10000
  where
    dataNames = Map.keysSet (globalDataDeclarations env)

    -- \| traverse one term, stopping exact structural cycles with a conservative
    -- reachable-data summary rather than treating them as empty.
    go activeTerms currentTerm
        | currentTerm `elem` activeTerms = pure (dataSummary Set.empty currentTerm)
        | otherwise = do
            normalized <- whnfBounded Set.empty currentTerm
            let activeTerms' = currentTerm : activeTerms
            case normalized of
                Global reference -> referenceOccurrences activeTerms' reference
                Pi _ domain codomain -> Set.union <$> go activeTerms' domain <*> go activeTerms' codomain
                Lambda _ domain body -> Set.union <$> go activeTerms' domain <*> go activeTerms' body
                Application _ function argument -> Set.union <$> go activeTerms' function <*> go activeTerms' argument
                Let annotation value body -> Set.unions <$> mapM (go activeTerms') [annotation, value, body]
                Case scrutinee motive alternatives -> Set.unions <$> mapM (go activeTerms') (scrutinee : motive : map alternativeBody alternatives)
                ByRun body -> go activeTerms' body
                _ -> pure Set.empty

    -- \| the datatypes behind a name that does not reduce. a constructor stands for the datatype
    -- that owns it, and a name without a body, which nothing can unfold, for what its type mentions.
    referenceOccurrences activeTerms reference = case reference of
        DataRef name -> pure (declared name)
        ConstructorRef owner _ -> pure (declared owner)
        DefinitionRef name -> maybe (pure Set.empty) (go activeTerms) (Map.lookup name (globalTypes env))

    -- \| a name as the set of itself when it is a declared datatype.
    declared name = if Set.member name dataNames then Set.singleton name else Set.empty

    -- \| scan all syntactic branches and referenced definitions with cycle-safe
    -- visitation. this over-approximates reachable datatype dependencies.
    dataSummary visited currentTerm = case currentTerm of
        Global (DataRef name) -> declared name
        Global (ConstructorRef owner _) -> declared owner
        Global (DefinitionRef name)
            | Set.notMember name visited
            , Just meaning <- Map.lookup name (Map.union (globalDefinitions env) (globalTypes env)) ->
                dataSummary (Set.insert name visited) meaning
        Lambda _ domain body -> Set.union (dataSummary visited domain) (dataSummary visited body)
        Application _ function argument -> Set.union (dataSummary visited function) (dataSummary visited argument)
        Pi _ domain codomain -> Set.union (dataSummary visited domain) (dataSummary visited codomain)
        Let annotation value body -> Set.unions (map (dataSummary visited) [annotation, value, body])
        Case scrutinee motive alternatives -> Set.unions (map (dataSummary visited) (scrutinee : motive : map alternativeBody alternatives))
        ByRun body -> dataSummary visited body
        _ -> Set.empty

    -- \| compute one weak-head step sequence. definition history is local to the
    -- current head spine and resets after beta, let, or case computation.
    -- repeated aliases and exhausted fuel fail instead of certifying a result.
    whnfBounded :: Set Identifier -> Term -> StateT Int (Either CoreError) Term
    whnfBounded unfolded currentTerm = do
        fuel <- get
        when (fuel <= 0) (StateT (const (Left ConversionFuelExhausted)))
        put (fuel - 1)
        case currentTerm of
            Application visibility function argument -> do
                normalizedFunction <- whnfBounded unfolded function
                case normalizedFunction of
                    Lambda _ _ body -> whnfBounded Set.empty (substituteTop argument body)
                    _ -> pure (Application visibility normalizedFunction argument)
            Let _ value body -> whnfBounded Set.empty (substituteTop value body)
            Global (DefinitionRef name)
                | Set.member name unfolded -> StateT (const (Left ConversionFuelExhausted))
                | Just definition <- Map.lookup name (globalDefinitions env) ->
                    whnfBounded (Set.insert name unfolded) definition
            Case scrutinee motive alternatives -> do
                normalizedScrutinee <- whnfBounded Set.empty scrutinee
                case reduceCase env normalizedScrutinee alternatives of
                    Just reduced -> whnfBounded Set.empty reduced
                    Nothing -> pure (Case normalizedScrutinee motive alternatives)
            _ -> pure currentTerm

{- | extract non-parameter fields from a validated constructor telescope. the
declaration's parameter count determines the prefix removed; peeling errors
are attributed to the owning constructor.
-}
fieldsOf :: GlobalEnv -> Identifier -> Identifier -> DataDecl -> Term -> Either ValidationError [Term]
fieldsOf env owner constructor declaration constructorType =
    either
        (Left . InvalidConstructorType owner constructor)
        (Right . drop (coreDataParameterCount declaration) . map snd . fst)
        (peelNormalized env constructorType)

{- | the errors of the mutual groups. the datatypes are grouped by the
datatypes their fields can reach, the members of a group must be one inductive
definition, and every field is checked against its group for strict positivity.
a field whose reachable datatypes cannot be computed is an error, so it is never
read as a field that reaches nothing.
-}
positivityErrors :: GlobalEnv -> [ValidationError]
positivityErrors env = concatMap fst reached ++ concatMap groupErrors groups
  where
    declarations = globalDataDeclarations env
    reached = [reachedBy name declaration | (name, declaration) <- Map.toAscList declarations]
    groups =
        sort
            [ sort members
            | component <- stronglyConnComp (map snd reached)
            , let members = case component of
                    AcyclicSCC single -> [single]
                    CyclicSCC several -> several
            ]
    reachedBy name declaration =
        let (failures, sets) = partitionEithers (concatMap (either (pure . Left) (map (occurrencesOf name))) (fieldLists name declaration))
         in (failures, (name, name, Set.toAscList (Set.unions sets)))
    occurrencesOf name field = either (Left . InvalidDataType name) Right (occurrences env field)
    fieldLists name declaration = [fieldsOf env name constructor declaration constructorType | (constructor, constructorType) <- Map.toAscList (coreDataConstructors declaration)]
    groupErrors members = positivityOf members ++ either (pure . uncurry InvalidDataType) (map UnevenDatatypeGroup) (groupFaults env members)
    positivityOf members =
        [ failure
        | name <- members
        , Just declaration <- [Map.lookup name declarations]
        , (constructor, constructorType) <- Map.toAscList (coreDataConstructors declaration)
        , Right fields <- [fieldsOf env name constructor declaration constructorType]
        , failure <- concatMap (fieldPositivityErrors env (Set.fromList members) name constructor) fields
        ]

{- | the errors of one field: the group may occur only as the head of the field,
or of the result when the field is a function. each part of the field is looked
at on its own, so a part that cannot be decided does not hide the others.
-}
fieldPositivityErrors :: GlobalEnv -> Set Identifier -> Identifier -> Identifier -> Term -> [ValidationError]
fieldPositivityErrors env group owner constructor = positive
  where
    positive field = case weakHeadNormalize env field of
        Left failure -> [InvalidConstructorType owner constructor failure]
        Right (Pi _ domain codomain) -> absent domain ++ positive codomain
        Right normalized -> case applicationSpine normalized of
            (Global (DataRef name), arguments) | Set.member name group -> concatMap (absent . snd) arguments
            _ -> absent normalized
    absent term = case occurrences env term of
        Left failure -> [InvalidConstructorType owner constructor failure]
        Right occurring -> map (NonStrictlyPositive owner constructor) (take 1 (Set.toAscList (Set.intersection group occurring)))

{- | refuse a datatype that is used where only earlier declarations may be.

the kind of a datatype, and every argument of the type a constructor returns, must make sense before
the datatype exists. a name that needs the datatype, however long the chain of declarations is, has
no meaning there: an index that mentions the datatype states an equation between the datatype and a
part of itself, which with an axiom that identifies types is a paradox. an environment read from a
source file always has such an order for kinds, since each declaration is checked in the context of
the earlier ones, so that half of the rule only speaks to an environment that was built otherwise.
each kind and each constructor reports its first offending name.
-}
declarationOrderErrors :: GlobalEnv -> [ValidationError]
declarationOrderErrors env = concatMap datatypeErrors (Map.toAscList (globalDataDeclarations env))
  where
    datatypeErrors (name, declaration) =
        let later = dependentsOf env name
         in refuse (DatatypeInOwnKind name) later (coreDataType declaration)
                ++ concatMap (resultErrors name later) (Map.toAscList (coreDataConstructors declaration))
    resultErrors owner later (constructor, constructorType) = case peelNormalized env constructorType of
        Left failure -> [InvalidConstructorType owner constructor failure]
        Right (_, result) -> take 1 (concatMap (refuse (DatatypeInResultArgument owner constructor) later . snd) (snd (applicationSpine result)))
    refuse failure later term = map failure (take 1 (Set.toAscList (Set.intersection later (globalReferences term))))

-- | the definitions a term names.
definitionRefs :: Term -> Set Identifier
definitionRefs term = Set.fromList [name | DefinitionRef name <- Set.toList (globalReferences term)]

{- | the errors of the partial constants. every witness is checked against its
declared type, and so is every real body: it may recurse without terminating, so
it is only checked here and never unfolded, and conversion keeps using the
witness. a constant without a declared type is an error, never skipped. last
come the witnesses that need themselves.
-}
partialErrors :: GlobalEnv -> [ValidationError]
partialErrors env =
    lefts (map (checked InvalidPartialWitness) (Map.toAscList (globalPartialWitnesses env)))
        ++ lefts (map (checked InvalidPartialBody) (Map.toAscList (globalPartialBodies env)))
        ++ map CyclicPartialWitness (cyclicWitnesses env)
  where
    checked failure (name, term) = case Map.lookup name (globalTypes env) of
        Nothing -> Left (PartialWitnessWithoutType name)
        Just ty -> either (Left . failure name) Right (check env [] term ty)

{- | the partial constants whose witness needs the constant itself, through any
chain of types, definitions and witnesses. the real body does not count, since
nothing unfolds it.
-}
cyclicWitnesses :: GlobalEnv -> [Identifier]
cyclicWitnesses env = sort [name | CyclicSCC members <- stronglyConnComp nodes, name <- members, Map.member name (globalPartialWitnesses env)]
  where
    meanings = Map.union (globalPartialWitnesses env) (globalDefinitions env)
    nodes = [(name, name, Set.toAscList (uses name meaning)) | (name, meaning) <- Map.toAscList meanings]
    uses name meaning = Set.intersection (Map.keysSet meanings) (Set.union (definitionRefs meaning) (foldMap definitionRefs (Map.lookup name (globalTypes env))))

{- | the errors of the recorded runs: each fact must be a closed term of the booleans that the core does not compute to false.
the run and the core read a program in different ways, so a fact that the core can compute itself is
compared with its own answer. a statement that needs more steps than the budget has is what a run is for, and the
core has no answer to compare then.
-}
runFactErrors :: GlobalEnv -> [ValidationError]
runFactErrors env = lefts (map checkFact (Map.toAscList (globalRunFacts env)))
  where
    checkFact (factName, boolTerm) = either (Left . InvalidRunFact factName) Right $ do
        unless (isClosedCore boolTerm) (Left (ByRunNotClosed boolTerm))
        check env [] boolTerm (Global (DataRef (Identifier "Bool")))
        case weakHeadNormalize env boolTerm of
            Right (Global (ConstructorRef (Identifier "Bool") (Identifier "False"))) -> Left (ByRunComputesFalse boolTerm)
            Right _ -> Right ()
            Left ConversionFuelExhausted -> Right ()
            Left failure -> Left failure
