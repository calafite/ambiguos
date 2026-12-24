{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-07
-- modified: 2026-12-24

{- | independent validation of a core signature: deterministic namespaces,
well-sorted types, inductive-family telescopes with uniform parameters,
conservative strict positivity per mutual group, and checked definitions.
errors are reported in a fixed order: namespaces, ordinary types, data
declarations, definitions, termination, positivity, declaration order, partial witnesses, and
run facts.
-}
module Core.Validate (
    GlobalNamespace (..),
    ValidationError (..),
    validateGlobalEnv,
    validateClosedGlobalEnv,
    collectGlobalEnvErrors,
    collectClosedGlobalEnvErrors,
) where

import AST (Identifier (..), Literal (..), PrimOp (..), Visibility (..), typeRank)
import Control.Monad (forM_, unless, when)
import Control.Monad.State.Strict (StateT (..), evalStateT, get, put)
import Core.Check (CoreError, check, convertible, inferSort, weakHeadNormalize)
import Core.Check.Case (reduceCase)
import Core.DeclarationOrder (dependentsOf, globalReferences)
import Core.Dictionary (analysedDefinitions)
import Core.Error (CoreError (ByRunNotClosed, ConversionFuelExhausted, ExpectedSort))
import Core.Syntax (CaseAlt (..), DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), alternativeBody)
import Core.Term (applicationSpine, isClosedCore, substituteTop)
import Data.Graph (SCC (..), stronglyConnComp)
import Data.Either (lefts)
import Data.List (sort)
import Data.Map.Strict (Map)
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
    | ConstructorFieldUniverseTooLarge !Identifier !Identifier !Int !Int
    | NonStrictlyPositive !Identifier !Identifier !Identifier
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

{- | validate a global environment in dependency-safe order. the environment is
immutable; the first error of the collected list is returned, and no positivity
decision runs before termination has been established.
-}
validateGlobalEnv :: GlobalEnv -> Either ValidationError ()
validateGlobalEnv env = case collectGlobalEnvErrors env of
    [] -> Right ()
    firstError : _ -> Left firstError

{- | collect every error of the open-environment checks. the namespace, type,
data and definition phases each report every failing item, in that order.
termination, then positivity, declaration order, partial witnesses and run facts run only when
nothing failed before them, because they assume a well typed environment, and
each of those reports its first error.
-}
collectGlobalEnvErrors :: GlobalEnv -> [ValidationError]
collectGlobalEnvErrors env
    | not (null earlier) = earlier
    | otherwise = either pure (const []) laterPhases
  where
    earlier =
        namespaceErrors env
            ++ lefts (map validateType (Map.toAscList (globalTypes env)))
            ++ lefts (map (validateData env) (Map.toAscList (globalDataDeclarations env)))
            ++ lefts (map validateDefinition (Map.toAscList (globalDefinitions env)))
    laterPhases = do
        validateTermination env
        validatePositivity env
        validateDeclarationOrder env
        validatePartialWitnesses env
        validateRunFacts env
    validateType (name, ty) =
        either (Left . InvalidGlobalType name) (const (Right ())) (inferSort env [] ty)
    validateDefinition (name, body) = case Map.lookup name (globalTypes env) of
        Nothing -> Left (DefinitionWithoutType name)
        Just ty -> either (Left . InvalidGlobalDefinition name) Right (check env [] body ty)

{- | require every declared type to have a definition or partial witness. the
open-environment checks run first; the first missing inhabitant is returned.
-}
validateClosedGlobalEnv :: GlobalEnv -> Either ValidationError ()
validateClosedGlobalEnv env = case collectClosedGlobalEnvErrors Set.empty env of
    [] -> Right ()
    firstError : _ -> Left firstError

{- | collect every error of the open checks and, when they all pass, every type
that has neither a definition nor a partial witness. the names given are left
out of that last list, because their body could not be lowered and that failure
is already reported where it happened.
-}
collectClosedGlobalEnvErrors :: Set Identifier -> GlobalEnv -> [ValidationError]
collectClosedGlobalEnvErrors skipped env = case collectGlobalEnvErrors env of
    [] -> [UnjustifiedGlobalAxiom name | name <- Map.keys (globalTypes env), Map.notMember name (globalDefinitions env), Map.notMember name (globalPartialWitnesses env), Set.notMember name skipped]
    errors -> errors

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


{- | normalize leading products without reducing under a binder. the returned
telescope is ordered from outermost to innermost, and evaluator errors pass
through unchanged.
-}
peelNormalized :: GlobalEnv -> Term -> Either CoreError ([(Visibility, Term)], Term)
peelNormalized env term = do
    normalized <- weakHeadNormalize env term
    case normalized of
        Pi visibility domain codomain -> do
            (rest, result) <- peelNormalized env codomain
            pure ((visibility, domain) : rest, result)
        _ -> Right ([], normalized)

{- | validate one inductive declaration. its result must be a sort, parameters
must be uniform, and Type fields must fit the declared universe. Prop fields
have no universe bound; invalid constructor shapes return their first error.
-}
validateData :: GlobalEnv -> (Identifier, DataDecl) -> Either ValidationError ()
validateData env (name, declaration) = do
    either (Left . InvalidDataType name) (const (Right ())) (inferSort env [] (coreDataType declaration))
    (dataBinders, dataResult) <- either (Left . InvalidDataType name) Right (peelNormalized env (coreDataType declaration))
    dataSort <- case dataResult of
        Prop -> Right Prop
        Sort level | level >= typeRank -> Right (Sort level)
        _ -> Left (DataResultNotSort name dataResult)
    let total = length dataBinders
        parameters = coreDataParameterCount declaration
    if parameters < 0 || parameters > total then Left (InvalidDataParameterCount name parameters total) else Right ()
    mapM_ (validateConstructor dataSort total parameters dataBinders) (Map.toAscList (coreDataConstructors declaration))
  where
    -- | check constructor parameters and fields against the enclosing datatype.
    validateConstructor dataSort total parameters dataBinders (constructor, constructorType) = do
        either (Left . InvalidConstructorType name constructor) (const (Right ())) (inferSort env [] constructorType)
        (binders, normalized) <- either (Left . InvalidConstructorType name constructor) Right (peelNormalized env constructorType)
        let binderCount = length binders
        if binderCount < parameters then Left (ConstructorTelescopeTooShort name constructor binderCount parameters) else Right ()
        let (headTerm, arguments) = applicationSpine normalized
        if headTerm /= Global (DataRef name) then Left (ConstructorResultMismatch name constructor normalized) else Right ()
        if length arguments /= total then Left (ConstructorResultArity name constructor total (length arguments)) else Right ()
        mapM_
            ( \(position, expected, (actual, _)) ->
                if expected /= actual then Left (ConstructorResultVisibility name constructor position expected actual) else Right ()
            )
            (zip3 [0 ..] (map fst dataBinders) arguments)
        mapM_
            ( \position -> do
                let expected = Bound (binderCount - 1 - position)
                    actual = snd (arguments !! position)
                same <- either (Left . InvalidConstructorType name constructor) Right (convertible env expected actual)
                if same then Right () else Left (NonUniformDataParameter name constructor position expected actual)
            )
            [0 .. parameters - 1]
        checkBinders parameters [] (zip [0 ..] binders)
      where
        checkBinders _ _ [] = Right ()
        checkBinders parametersCount locals ((position, (_, fieldDomain)) : rest) = do
            if position < parametersCount
                then do
                    let expectedDomain = snd (dataBinders !! position)
                    same <- either (Left . InvalidConstructorType name constructor) Right (convertible env expectedDomain fieldDomain)
                    unless same (Left (ConstructorParameterDomainMismatch name constructor position expectedDomain fieldDomain))
                else do
                    fieldSort <- either (Left . InvalidConstructorType name constructor) Right (inferSort env locals fieldDomain)
                    checkFieldSort dataSort fieldSort
            checkBinders parametersCount (fieldDomain : locals) rest
        -- | compare a field sort with the explicit proposition or numeric sort.
        checkFieldSort Prop _ = Right ()
        checkFieldSort (Sort _) Prop = Right ()
        checkFieldSort (Sort dataLevel) (Sort fieldLevel)
            | fieldLevel <= dataLevel = Right ()
            | otherwise = Left (ConstructorFieldUniverseTooLarge name constructor fieldLevel dataLevel)
        checkFieldSort _ fieldSort = Left (InvalidConstructorType name constructor (ExpectedSort fieldSort))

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

{- | build strongly connected data groups, then check every field against its
group's positivity rule. occurrence-analysis failures are wrapped as
validation errors and cannot be interpreted as an empty dependency set.
-}
validatePositivity :: GlobalEnv -> Either ValidationError ()
validatePositivity env = do
    edges <- traverse dependencies (Map.toAscList declarations)
    let groups =
            sort
                [ sort members
                | component <- stronglyConnComp [(name, name, Set.toAscList targets) | (name, targets) <- edges]
                , let members = case component of
                        AcyclicSCC single -> [single]
                        CyclicSCC several -> several
                ]
    mapM_ checkGroup groups
  where
    declarations = globalDataDeclarations env
    dependencies (name, declaration) = do
        fields <- traverse (\(constructor, constructorType) -> fieldsOf env name constructor declaration constructorType) (Map.toAscList (coreDataConstructors declaration))
        sets <- traverse (occurrencesOf name) (concat fields)
        pure (name, Set.unions sets)
    occurrencesOf name field = either (Left . InvalidDataType name) Right (occurrences env field)
    checkGroup members = mapM_ (checkData (Set.fromList members)) members
    checkData group name = case Map.lookup name declarations of
        Nothing -> Right ()
        Just declaration ->
            mapM_
                (\(constructor, constructorType) -> fieldsOf env name constructor declaration constructorType >>= mapM_ (positive group name constructor))
                (Map.toAscList (coreDataConstructors declaration))
    positive group owner constructor field = do
        normalized <- either (Left . InvalidConstructorType owner constructor) Right (weakHeadNormalize env field)
        case normalized of
            Pi _ domain codomain -> do
                domainOccurs <- found owner constructor domain
                rejectIf group owner constructor domainOccurs
                positive group owner constructor codomain
            _ -> do
                let (headTerm, arguments) = applicationSpine normalized
                case headTerm of
                    Global (DataRef name)
                        | Set.member name group -> do
                            argumentOccurs <- Set.unions <$> mapM (found owner constructor . snd) arguments
                            rejectIf group owner constructor argumentOccurs
                    _ -> do
                        everything <- found owner constructor normalized
                        rejectIf group owner constructor everything
    found owner constructor term = either (Left . InvalidConstructorType owner constructor) Right (occurrences env term)
    rejectIf group owner constructor occurring = case Set.toAscList (Set.intersection group occurring) of
        offender : _ -> Left (NonStrictlyPositive owner constructor offender)
        [] -> Right ()

{- | refuse a datatype that is used where only earlier declarations may be.

the kind of a datatype, and every argument of the type a constructor returns, must make sense before
the datatype exists. a name that needs the datatype, however long the chain of declarations is, has
no meaning there: an index that mentions the datatype states an equation between the datatype and a
part of itself, which with an axiom that identifies types is a paradox. an environment read from a
source file always has such an order for kinds, since each declaration is checked in the context of
the earlier ones, so that half of the rule only speaks to an environment that was built otherwise.
the first offending name of the first datatype is reported.
-}
validateDeclarationOrder :: GlobalEnv -> Either ValidationError ()
validateDeclarationOrder env = mapM_ checkDatatype (Map.toAscList (globalDataDeclarations env))
  where
    checkDatatype (name, declaration) = do
        let later = dependentsOf env name
        refuse (DatatypeInOwnKind name) later (coreDataType declaration)
        mapM_ (checkConstructor name later) (Map.toAscList (coreDataConstructors declaration))
    checkConstructor owner later (constructor, constructorType) = do
        (_, result) <- either (Left . InvalidConstructorType owner constructor) Right (peelNormalized env constructorType)
        mapM_ (refuse (DatatypeInResultArgument owner constructor) later . snd) (snd (applicationSpine result))
    refuse failure later term = case Set.toAscList (Set.intersection later (globalReferences term)) of
        offender : _ -> Left (failure offender)
        [] -> Right ()

-- | the definitions a term names.
definitionRefs :: Term -> Set Identifier
definitionRefs term = Set.fromList [name | DefinitionRef name <- Set.toList (globalReferences term)]

{- | type check the real body of every partial constant against its declared
type. a body may recurse without terminating, so it is only checked here and
never unfolded; conversion keeps using the witness. a body without a declared
type is an error, never skipped.
-}
validatePartialBodies :: GlobalEnv -> Either ValidationError ()
validatePartialBodies env =
    forM_ (Map.toAscList (globalPartialBodies env)) $ \(name, body) ->
        case Map.lookup name (globalTypes env) of
            Nothing -> Left (PartialWitnessWithoutType name)
            Just ty -> either (Left . InvalidPartialBody name) Right (check env [] body ty)

{- | check every partial witness against its declared type, then every partial
body, then the cycle and dependency rules that keep witnesses well founded.
the first error is returned.
-}
validatePartialWitnesses :: GlobalEnv -> Either ValidationError ()
validatePartialWitnesses env = do
    forM_ (Map.toAscList (globalPartialWitnesses env)) $ \(name, witness) ->
        case Map.lookup name (globalTypes env) of
            Nothing -> Left (PartialWitnessWithoutType name)
            Just ty -> either (Left . InvalidPartialWitness name) Right (check env [] witness ty)
    validatePartialBodies env
    let partials = Map.keysSet (globalPartialWitnesses env)
        allNames = Set.union (Map.keysSet (globalDefinitions env)) partials
        termFor name = case Map.lookup name (globalPartialWitnesses env) of
            Just witness -> Just witness
            Nothing -> Map.lookup name (globalDefinitions env)
        edgeMap =
            Map.fromList
                [ ( name
                  , Set.intersection
                        allNames
                        ( Set.union
                            (maybe Set.empty definitionRefs (Map.lookup name (globalTypes env)))
                            (maybe Set.empty definitionRefs (termFor name))
                        )
                  )
                | name <- Set.toAscList allNames
                ]
        components =
            stronglyConnComp
                [ (name, name, Set.toAscList (Map.findWithDefault Set.empty name edgeMap))
                | name <- Set.toAscList allNames
                ]
        cyclicPartials =
            sort
                [ name
                | component <- components
                , name <- case component of
                    CyclicSCC members -> filter (`Set.member` partials) members
                    AcyclicSCC single
                        | Set.member single partials
                        , Set.member single (Map.findWithDefault Set.empty single edgeMap) ->
                            [single]
                        | otherwise -> []
                ]
    case cyclicPartials of
        offender : _ -> Left (CyclicPartialWitness offender)
        [] -> Right ()

validateRunFacts :: GlobalEnv -> Either ValidationError ()
validateRunFacts env =
    forM_ (Map.toAscList (globalRunFacts env)) $ \(factName, boolTerm) ->
        either (Left . InvalidRunFact factName) Right $ do
            unless (isClosedCore boolTerm) (Left (ByRunNotClosed boolTerm))
            check env [] boolTerm (Global (DataRef (Identifier "Bool")))

data SizeRelation
    = StrictlySmaller
    | NotLarger
    deriving (Eq, Ord, Show)

data SizeMatrix = SizeMatrix !Int !Int !(Map (Int, Int) SizeRelation)
    deriving (Eq, Ord, Show)

bestRelation :: SizeRelation -> SizeRelation -> SizeRelation
bestRelation StrictlySmaller _ = StrictlySmaller
bestRelation _ StrictlySmaller = StrictlySmaller
bestRelation NotLarger NotLarger = NotLarger

composeMatrix :: SizeMatrix -> SizeMatrix -> SizeMatrix
composeMatrix (SizeMatrix rows inner e1) (SizeMatrix _ cols e2) =
    SizeMatrix rows cols $
        Map.fromList
            [ ((p, q), foldr1 bestRelation rels)
            | p <- [0 .. rows - 1]
            , q <- [0 .. cols - 1]
            , let rels =
                    [ bestRelation r1 r2
                    | mid <- [0 .. inner - 1]
                    , Just r1 <- [Map.lookup (p, mid) e1]
                    , Just r2 <- [Map.lookup (mid, q) e2]
                    ]
            , not (null rels)
            ]

closeEdges :: Set (Identifier, Identifier, SizeMatrix) -> Set (Identifier, Identifier, SizeMatrix)
closeEdges initial = go initial
  where
    go current =
        let edgeList = Set.toList current
            composed =
                Set.fromList
                    [ (f, h, composeMatrix m1 m2)
                    | (f, g, m1) <- edgeList
                    , (g', h, m2) <- edgeList
                    , g == g'
                    ]
            next = Set.union current composed
         in if Set.size next == Set.size current
                then current
                else go next

peelLambdas :: Term -> (Int, Term)
peelLambdas = go 0
  where
    go count term = case term of
        Lambda _ _ body -> go (count + 1) body
        _ -> (count, term)

intLowerBound :: Int -> Term -> Maybe (Int, Identifier)
intLowerBound depth term = case term of
    Application Explicit (Application Explicit (PrimitiveOp comparison) (Bound idx)) (Literal (LitInt _)) ->
        let lvl = depth - 1 - idx
         in if lvl >= 0 && lvl < depth
                then case comparison of
                    IntLe -> Just (lvl, Identifier "False")
                    IntLt -> Just (lvl, Identifier "False")
                    IntGt -> Just (lvl, Identifier "True")
                    IntGe -> Just (lvl, Identifier "True")
                    _ -> Nothing
                else Nothing
    Application Explicit (Application Explicit (PrimitiveOp comparison) (Literal (LitInt _))) (Bound idx) ->
        let lvl = depth - 1 - idx
         in if lvl >= 0 && lvl < depth
                then case comparison of
                    IntGe -> Just (lvl, Identifier "False")
                    IntGt -> Just (lvl, Identifier "False")
                    IntLt -> Just (lvl, Identifier "True")
                    IntLe -> Just (lvl, Identifier "True")
                    _ -> Nothing
                else Nothing
    _ -> Nothing

{- | the positions of the fields of a constructor that are functions returning the data type itself.
the fields are the products after the parameters of the constructor type as written. the type of a field is read through its weak-head form, as strict positivity reads it, so a definition that unfolds to a function counts, as it does for the recursor of Lean, which reduces the type of a field before it looks for a recursive argument; a reduction that fails is read as written. a field counts when it is a product whose final result is an application of the owning data type. when the number of fields does not match the count a pattern binds, nothing is reported. strict positivity of the data type is checked separately, and a value built from such a field is smaller than the value that holds the field whatever arguments the function gets.
-}
recursiveFunctionFieldPositions :: GlobalEnv -> GlobalRef -> Int -> [Int]
recursiveFunctionFieldPositions env (ConstructorRef owner constructor) fieldCount =
    case Map.lookup owner (globalDataDeclarations env) of
        Just declaration
            | Just constructorType <- Map.lookup constructor (coreDataConstructors declaration)
            , let fields = drop (coreDataParameterCount declaration) (productDomains constructorType)
            , length fields == fieldCount ->
                [position | (position, field) <- zip [0 ..] fields, returnsOwner field]
        _ -> []
  where
    productDomains term = case term of
        Pi _ domain codomain -> domain : productDomains codomain
        _ -> []
    unfolded term = either (const term) id (weakHeadNormalize env term)
    returnsOwner field = case unfolded field of
        Pi _ _ codomain -> resultIsOwner codomain
        _ -> False
    resultIsOwner term = case unfolded term of
        Pi _ _ codomain -> resultIsOwner codomain
        other -> case applicationSpine other of
            (Global (DataRef name), _) -> name == owner
            _ -> False
recursiveFunctionFieldPositions _ _ _ = []

{- | how an argument of a recursive call relates to the parameters of the caller.
a variable keeps its relation, a decrement of a bounded integer is smaller, and a constructor rebuilt from the fields it was matched into keeps the relation of the value matched. an application of a function field to any arguments is strictly smaller than the value that held the field.
-}
argumentRelation :: GlobalEnv -> Int -> Map Int (Int, SizeRelation) -> Map (GlobalRef, [Int]) (Int, SizeRelation) -> Set Int -> Set Int -> Term -> Maybe (Int, SizeRelation)
argumentRelation env depth sizeMap conSizes bounded functionFields argument = case argument of
    Bound idx -> Map.lookup (depth - 1 - idx) sizeMap
    Application Explicit (Application Explicit (PrimitiveOp IntSub) (Bound idx)) (Literal (LitInt d))
        | d >= 1
        , let lvl = depth - 1 - idx
        , Just (origin, _) <- Map.lookup lvl sizeMap
        , Set.member lvl bounded ->
            Just (origin, StrictlySmaller)
    _ -> case applicationSpine argument of
        (Bound idx, _ : _)
            | Set.member (depth - 1 - idx) functionFields
            , Just (origin, StrictlySmaller) <- Map.lookup (depth - 1 - idx) sizeMap ->
                Just (origin, StrictlySmaller)
        (Global ref@(ConstructorRef owner _), args)
            | Just decl <- Map.lookup owner (globalDataDeclarations env)
            , let paramCount = coreDataParameterCount decl
            , length args >= paramCount
            , Just lvls <- mapM (boundLevel depth . snd) (drop paramCount args) ->
                Map.lookup (ref, lvls) conSizes
        _ -> Nothing
  where
    boundLevel d (Bound idx) = Just (d - 1 - idx)
    boundLevel _ _ = Nothing

validateTermination :: GlobalEnv -> Either ValidationError ()
validateTermination env = mapM_ checkComponent components
  where
    definitions = analysedDefinitions env
    defNames = Map.keysSet definitions
    components =
        stronglyConnComp
            [ (name, name, Set.toAscList (Set.intersection defNames (definitionRefs body)))
            | (name, body) <- Map.toAscList definitions
            ]
    checkComponent component = case component of
        CyclicSCC clique -> checkClique (sort clique)
        AcyclicSCC single -> case Map.lookup single definitions of
            Just body | Set.member single (definitionRefs body) -> checkClique [single]
            _ -> Right ()
    checkClique clique =
        let parsed =
                [ (name, arity, body)
                | name <- clique
                , Just def <- [Map.lookup name definitions]
                , let (arity, body) = peelLambdas def
                ]
            arities = Map.fromList [(name, arity) | (name, arity, _) <- parsed]
            initialEdges =
                Set.fromList
                    [ edge
                    | (caller, callerArity, body) <- parsed
                    , let initialSizes = Map.fromList [(p, (p, NotLarger)) | p <- [0 .. callerArity - 1]]
                    , edge <- collectEdges env arities caller callerArity callerArity initialSizes Map.empty Set.empty Map.empty Set.empty body
                    ]
            closed = closeEdges initialEdges
         in forM_ parsed $ \(name, _, _) ->
                let selfLoops =
                        [ matrix
                        | (src, dst, matrix) <- Set.toList closed
                        , src == name
                        , dst == name
                        , composeMatrix matrix matrix == matrix
                        ]
                    hasDecrease (SizeMatrix rows _ entries) =
                        any (\i -> Map.lookup (i, i) entries == Just StrictlySmaller) [0 .. rows - 1]
                 in unless (all hasDecrease selfLoops) (Left (NonTerminatingCoreDefinition name))

collectEdges ::
    GlobalEnv ->
    Map Identifier Int ->
    Identifier ->
    Int ->
    Int ->
    Map Int (Int, SizeRelation) ->
    Map (GlobalRef, [Int]) (Int, SizeRelation) ->
    Set Int ->
    Map Int (Int, Identifier) ->
    Set Int ->
    Term ->
    [(Identifier, Identifier, SizeMatrix)]
collectEdges env arities caller callerArity = go
  where
    go depth sizeMap conSizes bounded letConds functionFields term = case term of
        Global (DefinitionRef callee)
            | Just calleeArity <- Map.lookup callee arities ->
                [(caller, callee, SizeMatrix callerArity calleeArity Map.empty)]
        Application{} ->
            let (headTerm, arguments) = applicationSpine term
                argEdges = concatMap (go depth sizeMap conSizes bounded letConds functionFields . snd) arguments
             in case headTerm of
                    Global (DefinitionRef callee)
                        | Just calleeArity <- Map.lookup callee arities ->
                            let entries =
                                    if length arguments >= calleeArity
                                        then
                                            Map.fromListWith
                                                bestRelation
                                                [ ((origin, q), rel)
                                                | (q, (_, argument)) <- zip [0 .. calleeArity - 1] arguments
                                                , Just (origin, rel) <- [argumentRelation env depth sizeMap conSizes bounded functionFields argument]
                                                ]
                                        else Map.empty
                             in (caller, callee, SizeMatrix callerArity calleeArity entries) : argEdges
                    Case scrutinee motive alternatives ->
                        let applied = [(argumentRelation env depth sizeMap conSizes bounded functionFields argument, appliedFunctionField depth functionFields argument) | (_, argument) <- arguments]
                         in go depth sizeMap conSizes bounded letConds functionFields scrutinee
                                ++ go depth sizeMap conSizes bounded letConds functionFields motive
                                ++ concatMap (altEdges depth sizeMap conSizes bounded letConds functionFields scrutinee applied) alternatives
                                ++ argEdges
                    _ -> go depth sizeMap conSizes bounded letConds functionFields headTerm ++ argEdges
        Lambda _ domain body ->
            go depth sizeMap conSizes bounded letConds functionFields domain ++ go (depth + 1) sizeMap conSizes bounded letConds functionFields body
        Pi _ domain codomain ->
            go depth sizeMap conSizes bounded letConds functionFields domain ++ go (depth + 1) sizeMap conSizes bounded letConds functionFields codomain
        Let annotation value body ->
            let sizeMap' = case argumentRelation env depth sizeMap conSizes bounded functionFields value of
                    Just size -> Map.insert depth size sizeMap
                    Nothing -> sizeMap
                bounded' = case value of
                    Bound idx
                        | Set.member (depth - 1 - idx) bounded ->
                            Set.insert depth bounded
                    _ -> bounded
                letConds' = case intLowerBound depth value of
                    Just info -> Map.insert depth info letConds
                    Nothing -> case value of
                        Bound idx
                            | Just info <- Map.lookup (depth - 1 - idx) letConds ->
                                Map.insert depth info letConds
                        _ -> letConds
             in go depth sizeMap conSizes bounded letConds functionFields annotation
                    ++ go depth sizeMap conSizes bounded letConds functionFields value
                    ++ go (depth + 1) sizeMap' conSizes bounded' letConds' functionFields body
        Case scrutinee motive alternatives ->
            go depth sizeMap conSizes bounded letConds functionFields scrutinee
                ++ go depth sizeMap conSizes bounded letConds functionFields motive
                ++ concatMap (altEdges depth sizeMap conSizes bounded letConds functionFields scrutinee []) alternatives
        ByRun body -> go depth sizeMap conSizes bounded letConds functionFields body
        _ -> []
    altEdges depth sizeMap conSizes bounded letConds functionFields scrutinee applied alternative = case alternative of
        ConstructorAlt ref@(ConstructorRef owner outcome) count body ->
            let scrutSize = case scrutinee of
                    Bound idx -> Map.lookup (depth - 1 - idx) sizeMap
                    _ -> Nothing
                sizeMap' = case scrutSize of
                    Just (origin, _) ->
                        foldr (`Map.insert` (origin, StrictlySmaller)) sizeMap [depth .. depth + count - 1]
                    Nothing -> sizeMap
                conSizes' = case scrutSize of
                    Just size -> Map.insert (ref, [depth .. depth + count - 1]) size conSizes
                    Nothing -> conSizes
                functionFields' = case scrutSize of
                    Just _ -> foldr (Set.insert . (depth +)) functionFields (recursiveFunctionFieldPositions env ref count)
                    Nothing -> functionFields
                guardInfo = case intLowerBound depth scrutinee of
                    Just info -> Just info
                    Nothing -> case scrutinee of
                        Bound idx -> Map.lookup (depth - 1 - idx) letConds
                        _ -> Nothing
                bounded' = case guardInfo of
                    Just (lvl, required)
                        | owner == Identifier "Bool"
                        , count == 0
                        , outcome == required ->
                            Set.insert lvl bounded
                    _ -> bounded
             in appliedEdges (depth + count) sizeMap' conSizes' bounded' letConds functionFields' applied body
        _ -> appliedEdges depth sizeMap conSizes bounded letConds functionFields applied (alternativeBody alternative)
    {- | the edges of an alternative body whose case is applied to arguments.
    the application of a case to arguments is the case whose alternatives are applied to them, so a
    function that an alternative opens with a lambda for an argument stands for that argument itself:
    it keeps the size relation of the argument and is a function field when the argument is one. a body
    that is not a lambda, and every argument beyond the lambdas, change nothing. -}
    appliedEdges depth sizeMap conSizes bounded letConds functionFields applied body = case (applied, body) of
        ((relation, isFunctionField) : rest, Lambda _ domain inner) ->
            let sizeMap' = case relation of
                    Just size -> Map.insert depth size sizeMap
                    Nothing -> sizeMap
                functionFields' = if isFunctionField then Set.insert depth functionFields else functionFields
             in go depth sizeMap conSizes bounded letConds functionFields domain
                    ++ appliedEdges (depth + 1) sizeMap' conSizes bounded letConds functionFields' rest inner
        _ -> go depth sizeMap conSizes bounded letConds functionFields body
    -- | tells whether an argument is a variable that holds a function field of a matched value.
    appliedFunctionField depth functionFields argument = case argument of
        Bound idx -> Set.member (depth - 1 - idx) functionFields
        _ -> False
