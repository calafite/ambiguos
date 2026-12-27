{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-07
-- modified: 2026-12-26

{- | the untrusted adapter from elaborated surface expressions into core terms.

annotations are discarded, and forms the kernel cannot check are rejected
explicitly rather than partially accepted.
-}
module Core.Lower (
    LowerError (..),
    lowerTerm,
    lowerContextTerm,
    lowerCheckedTerm,
    lowerCheckedTermIn,
    lowerCheckedTermWithType,
    lowerCheckedType,
    lowerCaseEnvironment,
    lowerCheckedContext,
    lowerCheckedContextCollecting,
    lowerGlobalEnv,
    lowerDataDeclarations,
    coreToSurface,
    coreDefRefs,
) where

import AST (CaseBranch (..), Expression, Guard (..), GuardedRhs (..), Identifier (..), Pattern (..), PrimType (..), Statement (..), UniverseLevel (..), Visibility (..), explicitPatterns, hiddenPatternNames, typeRank)
import qualified AST
import Control.Monad (filterM, foldM, unless, when, zipWithM)
import qualified Core.Check as Core
import Core.Error (CoreError (LevelComparisonExhausted, PropEliminationForbidden))
import Core.IndexEquation (ConstructorShape (..), Equation (..), equationType, reflexivityMatch, simplerMatch)
import Core.Level (Level, levelNumeral, levelParameters)
import Core.Lift (LocalGroup, groupAt, liftedDefinitions, localGroup, replaceMembers)
import Core.Syntax (DataDecl (..), GlobalEnv (..), Term)
import qualified Core.Syntax as Core
import qualified Core.Term as Core
import Data.Either (partitionEithers)
import Data.Graph (SCC (..), stronglyConnComp)
import Data.List (elemIndex, sort)
import qualified Data.List as List
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe, isJust, isNothing, listToMaybe, maybeToList)
import Data.Set (Set)
import qualified Data.Set as Set
import qualified Data.Text as Text
import PatternMatch (compileCaseBranchesOr, defaultPatternBinder, throughDefault)
import Substitution (freeVariables, freshLocalIdentifier, freshLocalIdentifiers, patternBindings, substitute, substituteAll, substituteBranch)
import TypeChecker.Types (Context (..), DataInfo (..), emptyContext, extendContextDefinition, extendContextMutualDefinitions, extendContextType, resolveAlias, typeConstructorContext, weakHeadNormalType)
import TypeChecker.UniformParameters (uniformPrefixCount)

data LowerError
    = UnsupportedExpression !Expression
    | UnsupportedUniverse !UniverseLevel
    | UnsupportedCoreSort !Level
    | MissingLambdaDomain !Identifier
    | MissingLetType !Identifier
    | MissingConstructorType !Identifier !Identifier
    | AmbiguousConstructorOwner !Identifier ![Identifier]
    | AmbiguousGlobalReference !Identifier
    | MissingCaseTargetType !Identifier
    | MissingCaseMotive !Expression
    | UnsupportedCaseTarget !Expression
    | UnsupportedDependentCase !Expression
    | UnsupportedCaseBranch !CaseBranch
    | CaseConstructorMismatch !Identifier !Identifier
    | UnsupportedConstructorBinders !Identifier
    | UnsupportedCaseIndex !Expression
    | ShadowedCaseIndex !Identifier
    | UnsupportedReflBranches ![CaseBranch]
    | UnliftedLocals ![Identifier] !LocalGroup
    | CoreLevelComparisonExhausted
    deriving (Eq, Show)

-- | the groups of recursive local functions that are definitions already, with their names there.
type Lifted = [(LocalGroup, [Identifier])]

data NameMode
    = ValueMode
    | TypeMode
    deriving (Eq)

{- | lowers under a local scope listed innermost first, treating free names as
definitions.
-}
lowerTerm :: [Identifier] -> Expression -> Either LowerError Term
lowerTerm = lowerWith (Right . Left . Core.DefinitionRef)

{- | lowers a checked-context expression, resolving free names to datatype,
constructor, primitive, or definition references. ambiguous shared names
require elaborator reference tags that this helper does not receive.
-}
lowerContextTerm :: Context -> [Identifier] -> Expression -> Either LowerError Term
lowerContextTerm context locals expression = do
    resolve <- contextResolver context
    lowerWith (Right . resolve) locals expression

contextResolver :: Context -> Either LowerError (Identifier -> Either Core.GlobalRef Term)
contextResolver context = do
    let declared = Map.difference (contextData context) (contextData emptyContext)
        owners = Map.fromListWith (++) [(constructor, [owner]) | (owner, info) <- Map.toList declared, (constructor, _) <- dataConstructors info]
    mapM_
        (\(constructor, many) -> Left (AmbiguousConstructorOwner constructor (sort many)))
        (take 1 [(constructor, many) | (constructor, many) <- Map.toAscList owners, length many > 1])
    let dataNames = Map.keysSet declared
        primitiveNames = Map.keysSet (contextTypes emptyContext)
    pure $ \rawName ->
        let name = resolveAlias context rawName
         in case primitiveTerm context primitiveNames name of
                Just primTerm -> Right primTerm
                Nothing
                    | Set.member name dataNames -> Left (Core.DataRef name)
                    | otherwise -> case Map.lookup name owners of
                        Just [owner] -> Left (Core.ConstructorRef owner name)
                        _ -> Left (Core.DefinitionRef name)

primitiveTerm :: Context -> Set Identifier -> Identifier -> Maybe Term
primitiveTerm context primitiveNames name
    | Set.member name primitiveNames = case Map.lookup name (contextValues context) of
        Just (AST.PrimType primitive) -> Just (Core.PrimitiveType primitive)
        Just (AST.PrimOp operation) -> Just (Core.PrimitiveOp operation)
        _ -> Nothing
    | otherwise = Nothing

{- | lower an expression under the given scope, resolving free names with the
supplied resolver. forms the core cannot represent fail with a lowering error.
-}
lowerWith :: (Identifier -> Either LowerError (Either Core.GlobalRef Term)) -> [Identifier] -> Expression -> Either LowerError Term
lowerWith resolve = go
  where
    go locals expression = case expression of
        AST.Variable name -> case elemIndex name locals of
            Just index -> Right (Core.Bound index)
            Nothing -> either Core.Global id <$> resolve name
        AST.Universe PropLevel -> Right Core.Prop
        AST.Universe (UFixed level) | level >= typeRank -> Right (Core.typeAt (level - typeRank))
        AST.Universe level -> Left (UnsupportedUniverse level)
        AST.Lambda visibility name (Just domain) body ->
            Core.Lambda visibility <$> go locals domain <*> go (name : locals) body
        AST.Lambda _ name Nothing _ -> Left (MissingLambdaDomain name)
        AST.Application visibility function argument ->
            Core.Application visibility <$> go locals function <*> go locals argument
        AST.Pi visibility name domain codomain ->
            Core.Pi visibility <$> go locals domain <*> go (name : locals) codomain
        AST.Let name (Just annotation) value body ->
            Core.Let <$> go locals annotation <*> go locals value <*> go (name : locals) body
        AST.Let name Nothing _ _ -> Left (MissingLetType name)
        AST.Literal literal -> Right (Core.Literal literal)
        AST.PrimType primitive -> Right (Core.PrimitiveType primitive)
        AST.PrimOp operation -> Right (Core.PrimitiveOp operation)
        AST.Identity -> Right Core.Identity
        AST.Reflexivity -> Right Core.Reflexivity
        AST.J -> Right Core.J
        AST.Quotient constant -> Right (Core.Quotient constant)
        AST.Axiom constant -> Right (Core.Axiom constant)
        AST.Access constant -> Right (Core.Access constant)
        AST.VoidType -> Right Core.Void
        AST.Abort -> Right Core.Abort
        AST.ByRun body -> Core.ByRun <$> go locals body
        AST.Located _ inner -> go locals inner
        AST.Annotation term _ -> go locals term
        AST.Case{} -> Left (UnsupportedExpression expression)
        AST.Hole _ -> Left (UnsupportedExpression expression)
        AST.MetaVar _ -> Left (UnsupportedExpression expression)
        AST.Projection{} -> Left (UnsupportedExpression expression)
        AST.RecordLiteral{} -> Left (UnsupportedExpression expression)
        AST.Tuple _ -> Left (UnsupportedExpression expression)

lowerGlobalEnv :: Map Identifier Expression -> Map Identifier Expression -> Either LowerError GlobalEnv
lowerGlobalEnv types definitions =
    (\loweredTypes loweredDefinitions -> Core.emptyGlobalEnv{Core.globalTypes = loweredTypes, Core.globalDefinitions = loweredDefinitions})
        <$> traverse (lowerTerm []) types
        <*> traverse (lowerTerm []) definitions

{- | lowers checked-context data declarations, rebuilding their types from
parameters and universes while retaining constructor types and dependencies.
the first failure is returned.
-}
lowerDataDeclarations :: Context -> Either LowerError (Map Identifier DataDecl)
lowerDataDeclarations context = case lowerDataDeclarationsCollecting context of
    ([], declarations) -> Right declarations
    ((_, failure) : _, _) -> Left failure

{- | lowers every data declaration and keeps going after a failure. a datatype
whose kind does not lower is left out, and one with a constructor that does not
lower keeps its kind and its other constructors, so the rest of the context can
still be checked. every failure is returned with the name of its datatype.
-}
lowerDataDeclarationsCollecting :: Context -> ([(Identifier, LowerError)], Map Identifier DataDecl)
lowerDataDeclarationsCollecting context =
    (kindFailures ++ concatMap fst lowered, Map.fromList (map snd lowered))
  where
    declared = Map.difference (contextData context) (contextData emptyContext)
    dataNames = Map.keysSet declared
    surfaceTypeOf info =
        foldr (\(visibility, parameter, domain) codomain -> AST.Pi visibility parameter domain codomain) (dataUniverse info) (dataParams info)
    typeDependencies info = Set.toAscList (Set.intersection dataNames (Set.map (resolveAlias context) (freeVariables (surfaceTypeOf info))))
    ordered = concatMap (foldr (:) []) (stronglyConnComp [(entry, name, typeDependencies info) | entry@(name, info) <- Map.toList declared])
    (kindFailures, kindEnvironment) = foldl lowerKind ([], Core.emptyGlobalEnv) ordered
    lowerKind (failures, environment) (name, info) =
        case lowerCheckedTermWith True environment TypeMode context [] [] Nothing (surfaceTypeOf info) of
            Left failure -> (failures ++ [(name, failure)], environment)
            Right dataType ->
                let declaration = DataDecl dataType (uniformPrefixCount context name info) Map.empty
                 in (failures, environment{Core.globalDataDeclarations = Map.insert name declaration (Core.globalDataDeclarations environment)})
    lowered =
        [ (map ((,) name) failures, (name, declaration{Core.coreDataConstructors = Map.fromList constructors}))
        | (name, declaration) <- Map.toList (Core.globalDataDeclarations kindEnvironment)
        , Just info <- [Map.lookup name declared]
        , let (failures, constructors) = partitionEithers (map (lowerConstructor name . fst) (dataConstructors info))
        ]
    lowerConstructor name constructor =
        (,) constructor
            <$> maybe
                (Left (MissingConstructorType name constructor))
                (lowerCheckedTermWith True kindEnvironment TypeMode context [] [] Nothing)
                (Map.lookup constructor (contextTypes context))

{- | lowers an elaborated term and tracks local binders by identity. supported
cases require unconditional branches with flat variable patterns or
primitive literals; unsupported dependent forms are rejected for core checks.
-}
lowerCheckedTerm :: Context -> [Identifier] -> Expression -> Either LowerError Term
lowerCheckedTerm context0 locals0 expression0 =
    lowerCheckedTermWith False Core.emptyGlobalEnv ValueMode context0 locals0 (initialCoreLocals context0 locals0) Nothing expression0

-- | lower an elaborated expression against a supplied core environment and expected type.
lowerCheckedTermIn :: GlobalEnv -> Context -> [Identifier] -> Maybe Term -> Expression -> Either LowerError Term
lowerCheckedTermIn env context locals expected expression = do
    coreLocals <- initialCoreLocalsWith True env context locals
    lowerCheckedTermWith True env ValueMode context locals coreLocals expected expression

{- | lowers an elaborated expression against an optional expected type, using
the lenient case environment. the listed locals are the binders in scope,
innermost first.
-}
lowerCheckedTermWithType :: Context -> [Identifier] -> Maybe Expression -> Expression -> Either LowerError Term
lowerCheckedTermWithType context locals expected expression = do
    let (motiveTypes, scrutineeTerms) = case expression of
            AST.Case scrutinee motive _ ->
                let typeRoots = case motive of
                        Nothing -> []
                        Just (_, motiveType) -> [motiveType]
                 in (typeRoots, [scrutinee])
            _ -> ([], [])
        typeTerms = maybeToList expected ++ motiveTypes
    env <- lowerCaseEnvironment context locals typeTerms scrutineeTerms
    coreLocals <- initialCoreLocalsWith True env context locals
    expectedCore <- traverse (lowerCheckedTermWith True env TypeMode context locals coreLocals Nothing) expected
    lowerCheckedTermWith True env ValueMode context locals coreLocals expectedCore expression

-- | lowers a type in the same way, where a name that a datatype shares with a constructor is the datatype.
lowerCheckedType :: Context -> [Identifier] -> Expression -> Either LowerError Term
lowerCheckedType context locals expression = do
    env <- lowerCaseEnvironment context locals [expression] []
    coreLocals <- initialCoreLocalsWith True env context locals
    lowerCheckedTermWith True env TypeMode context locals coreLocals Nothing expression

{- | builds the environment used to check one case in the middle of
elaboration: every datatype declaration plus the types and bodies needed by the
case, result type and local types. bodies are left out when they do not lower,
partial constants are never unfolded, and names in the local scope are excluded.
explicit roots are extended through the types of referenced names.
-}
lowerCaseEnvironment :: Context -> [Identifier] -> [Expression] -> [Expression] -> Either LowerError GlobalEnv
lowerCaseEnvironment context locals typeTerms scrutineeTerms = do
    declarations <- lowerDataDeclarations context
    let declaredData = Map.difference (contextData context) (contextData emptyContext)
        constructorNames = Set.fromList [con | info <- Map.elems declaredData, (con, _) <- dataConstructors info]
        primitiveNames = Map.keysSet (contextTypes emptyContext)
        aliasNames = Map.keysSet (contextAliases context)
        dataNames = Map.keysSet (contextData context)
        localTypes = concatMap (maybeToList . (`Map.lookup` contextTypes context)) locals
        referencedTypes = Set.unions (map freeVariables (typeTerms ++ localTypes))
        referencedScrutineeNames = Set.unions (map freeVariables scrutineeTerms) `Set.difference` localSet
        caseRoots = closeTypeNames referencedTypes referencedScrutineeNames
        ordinaryTypes =
            Map.fromList
                [ (name, loweredTy)
                | (name, ty) <- Map.toList (contextTypes context)
                , Set.notMember name primitiveNames
                , Set.notMember name dataNames
                , Set.notMember name constructorNames
                , Set.notMember name aliasNames
                , Set.notMember name localSet
                , Right loweredTy <- [lowerContextTerm context [] ty]
                ]
        caseEnvironment =
            Core.emptyGlobalEnv
                { Core.globalTypes = ordinaryTypes
                , Core.globalDataDeclarations = declarations
                , Core.globalDataConstructorOrder = Map.map (map fst . dataConstructors) declaredData
                }
    pure
        caseEnvironment
            { Core.globalDefinitions =
                Map.restrictKeys
                    (dataDefinitionBodies context caseEnvironment caseRoots)
                    (Map.keysSet ordinaryTypes `Set.difference` localSet)
            }
  where
    localSet = Set.fromList locals
    closeTypeNames typeNames termNames =
        let inspectedNames = Set.union typeNames termNames
            dependencies =
                Set.unions
                    [ freeVariables typeExpression
                    | name <- Set.toList inspectedNames
                    , Just typeExpression <- [Map.lookup (resolveAlias context name) (contextTypes context)]
                    ]
            expanded =
                Set.difference
                    (Set.map (resolveAlias context) (Set.difference (Set.union typeNames dependencies) localSet))
                    localSet
         in if expanded == typeNames then typeNames else closeTypeNames expanded termNames

{- | lower the bodies of total definitions reached by datatype declarations and
by the explicit roots and types needed for one case. a body that does not lower
is left out, so the case check meets an unknown name instead of a wrong one.
partial constants are never unfolded.
-}
dataDefinitionBodies :: Context -> GlobalEnv -> Set Identifier -> Map Identifier Term
dataDefinitionBodies context coreEnvironment caseRoots =
    Map.fromList [(name, body) | name <- Set.toList reachable, Right body <- [lowerBody name]]
  where
    declared = Map.difference (contextData context) (contextData emptyContext)
    candidates = Map.keysSet (contextValues context) `Set.difference` Map.keysSet (contextPartialWitnesses context)
    dataMentions info =
        Set.unions
            ( freeVariables (dataUniverse info)
                : [freeVariables domain | (_, _, domain) <- dataParams info ++ dataIndices info]
                ++ map (freeVariables . snd) (dataConstructors info)
            )
    dataRoots = Set.map (resolveAlias context) (Set.unions (map dataMentions (Map.elems declared)))
    roots = Set.union dataRoots caseRoots
    reachable = close (Set.intersection candidates roots) Set.empty
    close frontier seen = case Set.minView (frontier `Set.difference` seen) of
        Nothing -> seen
        Just (name, rest) ->
            let mentioned = maybe Set.empty (Set.map (resolveAlias context) . freeVariables) (Map.lookup name (contextValues context))
             in close (Set.union rest (Set.intersection candidates mentioned)) (Set.insert name seen)
    lowerBody name = case (Map.lookup name (contextValues context), Map.lookup name (Core.globalTypes coreEnvironment)) of
        (Just body, Just bodyType) -> lowerCheckedTermWith True coreEnvironment ValueMode context [] [] (Just bodyType) body
        _ -> Left (MissingLetType name)

lowerCheckedContext :: Context -> Either LowerError GlobalEnv
lowerCheckedContext context = case lowerCheckedContextCollecting context of
    ([], environment) -> Right environment
    ((_, failure) : _, _) -> Left failure

{- | lowers a checked context and keeps going after a failure. a datatype or a
constructor that does not lower is left out. a definition whose type does not
lower is left out, and one whose body does not lower keeps its type and loses
its body, so the rest of the context can still be checked. every failure is
returned with the name of the declaration it belongs to, in lowering order.
-}
lowerCheckedContextCollecting :: Context -> ([(Maybe Identifier, LowerError)], GlobalEnv)
lowerCheckedContextCollecting context = ([(Just name, failure) | (name, failure) <- dataFailures] ++ itemFailures, environment)
  where
    (dataFailures, declarations) = lowerDataDeclarationsCollecting context
    (itemFailures, environment) = lowerItemsCollecting context declarations

-- | lowers every ordinary item and run fact over lowered data declarations.
lowerItemsCollecting :: Context -> Map Identifier DataDecl -> ([(Maybe Identifier, LowerError)], GlobalEnv)
lowerItemsCollecting context declarations = (itemFailures ++ factFailures, finalEnvironment)
  where
    declaredData = Map.difference (contextData context) (contextData emptyContext)
    constructorNames = Set.fromList [con | info <- Map.elems declaredData, (con, _) <- dataConstructors info]
    primitiveNames = Map.keysSet (contextTypes emptyContext)
    aliasNames = Map.keysSet (contextAliases context)
    dataNames = Map.keysSet (contextData context)
    ordinaryNames =
        [ name
        | name <- Map.keys (contextTypes context)
        , Set.notMember name primitiveNames
        , Set.notMember name dataNames
        , Set.notMember name constructorNames
        , Set.notMember name aliasNames
        ]
    ordinarySet = Set.fromList ordinaryNames
    conToData = Map.fromList [(con, owner) | (owner, info) <- Map.toList declaredData, (con, _) <- dataConstructors info]
    dataOrdinaryDeps =
        Map.fromList
            [ ( owner
              , Set.intersection
                    ordinarySet
                    (Set.unions (coreDefRefs (Core.coreDataType decl) : map coreDefRefs (Map.elems (Core.coreDataConstructors decl))))
              )
            | (owner, decl) <- Map.toList declarations
            ]
    itemDeps name =
        let typeVars = maybe Set.empty freeVariables (Map.lookup name (contextTypes context))
            valVars = case Map.lookup name (contextPartialWitnesses context) of
                Just witness -> freeVariables witness
                Nothing -> maybe Set.empty freeVariables (Map.lookup name (contextValues context))
            rawVars = Set.map (resolveAlias context) (Set.union typeVars valVars)
            directOrdinary = Set.intersection ordinarySet rawVars
            viaData =
                Set.unions
                    [ Map.findWithDefault Set.empty owner dataOrdinaryDeps
                    | v <- Set.toList rawVars
                    , owner <- maybeToList (if Map.member v dataOrdinaryDeps then Just v else Map.lookup v conToData)
                    ]
         in Set.toAscList (Set.union directOrdinary viaData)
    itemSccs = stronglyConnComp [(name, name, itemDeps name) | name <- ordinaryNames]
    baseEnv =
        Core.emptyGlobalEnv
            { Core.globalDataDeclarations = declarations
            , Core.globalDataConstructorOrder = Map.map (map fst . dataConstructors) (Map.difference (contextData context) (contextData emptyContext))
            , Core.globalReductionBudget = fromMaybe Core.defaultReductionBudget (contextCoreBudget context)
            }

    (itemFailures, envWithItems) = foldl lowerGroup ([], baseEnv) itemSccs
    (factFailures, finalEnvironment) = foldl lowerFact ([], envWithItems) (contextRunFacts context)

    lowerGroup (failures, env) scc =
        let names = sccNames scc
            (typeFailures, envWithTypes) = foldl (attempt lowerTypeEntry) (failures, env) names
            typed = [name | name <- names, Map.member name (Core.globalTypes envWithTypes)]
         in foldl (attempt lowerBodyEntry) (typeFailures, envWithTypes) typed

    attempt entry (failures, env) name = case entry env name of
        Left failure -> (failures ++ [(Just name, failure)], env)
        Right env' -> (failures, env')

    lowerFact (failures, env) (factName, boolExpr, _) =
        case lowerCheckedTermWith True env ValueMode context [] [] (Just (Core.Global (Core.DataRef (Identifier "Bool")))) boolExpr of
            Left failure -> (failures ++ [(Just factName, failure)], env)
            Right coreBool -> (failures, env{Core.globalRunFacts = Map.insert factName coreBool (Core.globalRunFacts env)})

    lowerTypeEntry env name = do
        ty <- maybe (Left (MissingLetType name)) Right (Map.lookup name (contextTypes context))
        coreTy <- lowerCheckedTermWith True env TypeMode context [] [] Nothing ty
        pure env{Core.globalTypes = Map.insert name coreTy (Core.globalTypes env)}

    -- lower the body of one item: a partial constant keeps both its witness
    -- and its real body, an ordinary definition keeps its body, and a bare
    -- constant stays an axiom for the closed check to report.
    lowerBodyEntry env name
        | Map.member name (contextPartialWitnesses context) = do
            witness <- maybe (Left (MissingLetType name)) Right (Map.lookup name (contextPartialWitnesses context))
            let expectedCore = Map.lookup name (Core.globalTypes env)
            coreWitness <- lowerCheckedTermWith True env ValueMode context [] [] expectedCore witness
            (lifted, coreBody) <- lowerPartialBody env name
            pure
                lifted
                    { Core.globalPartialWitnesses = Map.insert name coreWitness (Core.globalPartialWitnesses lifted)
                    , Core.globalPartialBodies = Map.insert name coreBody (Core.globalPartialBodies lifted)
                    }
        | Map.member name (contextValues context) = do
            val <- maybe (Left (MissingLetType name)) Right (Map.lookup name (contextValues context))
            let expectedCore = Map.lookup name (Core.globalTypes env)
            (lifted, coreVal) <- lowerWithLocalFunctions context name env expectedCore val
            pure lifted{Core.globalDefinitions = Map.insert name coreVal (Core.globalDefinitions lifted)}
        | otherwise = Right env

    -- lower the real body of a partial constant against its declared type so
    -- the core can verify it without ever unfolding it.
    lowerPartialBody env name = do
        body <- maybe (Left (MissingLetType name)) Right (Map.lookup name (contextValues context))
        lowerWithLocalFunctions context name env (Map.lookup name (Core.globalTypes env)) body

    sccNames (AcyclicSCC n) = [n]
    sccNames (CyclicSCC ns) = ns

initialCoreLocals :: Context -> [Identifier] -> [Maybe Term]
initialCoreLocals context locals = case locals of
    [] -> []
    name : rest ->
        let outer = initialCoreLocals context rest
            entry = Map.lookup name (contextTypes context) >>= either (const Nothing) Just . lowerContextTerm context rest
         in entry : outer

-- | lower the types of local binders in order, propagating level comparison exhaustion.
initialCoreLocalsWith :: Bool -> GlobalEnv -> Context -> [Identifier] -> Either LowerError [Maybe Term]
initialCoreLocalsWith allowAmbiguous env context locals = case locals of
    [] -> Right []
    name : rest -> do
        outer <- initialCoreLocalsWith allowAmbiguous env context rest
        entry <- case Map.lookup name (contextTypes context) of
            Nothing -> Right Nothing
            Just ty -> case lowerCheckedTermWith allowAmbiguous env TypeMode context rest outer Nothing ty of
                Left CoreLevelComparisonExhausted -> Left CoreLevelComparisonExhausted
                Left _ -> Right Nothing
                Right lowered -> Right (Just lowered)
        pure (entry : outer)

{- | lowers the closed value of a definition, and makes its recursive local functions definitions of their own.
the lowering stops at a group of local functions that has no global name yet. the group gets one, its
definitions go to the environment, and the value is lowered again, until every group has a name. a name
contains a space, so no program can write it.
-}
lowerWithLocalFunctions :: Context -> Identifier -> GlobalEnv -> Maybe Term -> Expression -> Either LowerError (GlobalEnv, Term)
lowerWithLocalFunctions context owner environment0 expected value = attempt environment0 []
  where
    attempt environment lifted = case lowerCheckedTermLifting (Just lifted) True environment ValueMode context [] [] expected value of
        Left (UnliftedLocals names group) ->
            let globals = liftedNames environment names
             in attempt (foldl define environment (liftedDefinitions globals group)) ((group, globals) : lifted)
        result -> (,) environment <$> result
    define environment (name, definitionType, body) =
        environment
            { Core.globalTypes = Map.insert name definitionType (Core.globalTypes environment)
            , Core.globalDefinitions = Map.insert name body (Core.globalDefinitions environment)
            }
    liftedNames environment names = foldr (\name others -> firstFree environment others (globalName name) : others) [] names
    globalName name = unIdentifier name <> " in " <> unIdentifier owner
    firstFree environment others name = case [candidate | suffix <- "" : [Text.pack (", copy " ++ show copy) | copy <- [2 :: Int ..]], let candidate = Identifier (name <> suffix), Map.notMember candidate (Core.globalTypes environment), candidate `notElem` others] of
        candidate : _ -> candidate
        [] -> Identifier name

{- | the lowering for a term that has no definition of its own, such as a type or an expression at the prompt.
a recursive local function has no place to go there, so it stays unread.
-}
lowerCheckedTermWith :: Bool -> GlobalEnv -> NameMode -> Context -> [Identifier] -> [Maybe Term] -> Maybe Term -> Expression -> Either LowerError Term
lowerCheckedTermWith = lowerCheckedTermLifting Nothing

{- | lower an elaborated term in value or type mode, tracking local binders with
their core types and the expected type when known. every unsupported form is a
lowering error, so nothing is silently dropped. a recursive local function that has no global name
yet is an error too, which tells the caller what to define.
-}
lowerCheckedTermLifting ::
    Maybe Lifted ->
    Bool ->
    GlobalEnv ->
    NameMode ->
    Context ->
    [Identifier] ->
    [Maybe Term] ->
    Maybe Term ->
    Expression ->
    Either LowerError Term
lowerCheckedTermLifting lifting allowAmbiguous coreEnv mode0 context0 locals0 coreLocals0 expectedCore0 expression0 = do
    resolve <- contextResolver context0
    let declared = Map.difference (contextData context0) (contextData emptyContext)
        ownersMap = Map.fromListWith (++) [(constructor, [owner]) | (owner, info) <- Map.toList declared, (constructor, _) <- dataConstructors info]
        dataNames = Map.keysSet declared
        primitiveNames = Map.keysSet (contextTypes emptyContext)
        constructorSpellings = Set.fromList [constructor | info <- Map.elems declared, (constructor, _) <- dataConstructors info]

        resolveGlobal mode rawName =
            let name = resolveAlias context0 rawName
             in case primitiveTerm context0 primitiveNames name of
                    Just primTerm -> Right primTerm
                    Nothing
                        | not allowAmbiguous ->
                            if Map.member name declared && Set.member name constructorSpellings
                                then Left (AmbiguousGlobalReference name)
                                else Right (either Core.Global id (resolve name))
                        | mode == TypeMode ->
                            if Set.member name dataNames
                                then Right (Core.Global (Core.DataRef name))
                                else case Map.lookup name ownersMap of
                                    Just [owner] -> Right (Core.Global (Core.ConstructorRef owner name))
                                    _ -> Right (Core.Global (Core.DefinitionRef name))
                        | otherwise ->
                            case Map.lookup name ownersMap of
                                Just [owner] -> Right (Core.Global (Core.ConstructorRef owner name))
                                _
                                    | Set.member name dataNames -> Right (Core.Global (Core.DataRef name))
                                    | otherwise -> Right (Core.Global (Core.DefinitionRef name))

        {- keeps proposition and universe terms in type mode while lowering. -}
        effectiveModeFor mode expectedCore = case mode of
            TypeMode -> Right TypeMode
            ValueMode -> do
                normalized <- whnfExpected coreEnv expectedCore
                pure $ case normalized of
                    Just Core.Prop -> TypeMode
                    Just (Core.Sort _) -> TypeMode
                    _ -> ValueMode

        isDataHead expr = case fst (applicationSpine expr) of
            AST.Variable name -> Set.member (resolveAlias context0 name) dataNames
            _ -> False

        typeTerm context locals coreLocals expr
            | allowAmbiguous = go TypeMode context locals coreLocals Nothing expr
            | otherwise = lowerContextTerm context locals expr

        go mode context locals coreLocals expectedCore expression = do
            effMode <- effectiveModeFor mode expectedCore
            case expression of
                    AST.Variable name -> case elemIndex name locals of
                        Just index -> Right (Core.Bound index)
                        Nothing -> resolveGlobal effMode name
                    AST.Universe PropLevel -> Right Core.Prop
                    AST.Universe (UFixed level) | level >= typeRank -> Right (Core.typeAt (level - typeRank))
                    AST.Universe level -> Left (UnsupportedUniverse level)
                    AST.Tuple []
                        | allowAmbiguous ->
                            Right
                                ( Core.Global
                                    ( if effMode == TypeMode
                                        then Core.DataRef (Identifier "Unit")
                                        else Core.ConstructorRef (Identifier "Unit") (Identifier "Unit")
                                    )
                                )
                    AST.Tuple [inner]
                        | allowAmbiguous ->
                            go effMode context locals coreLocals expectedCore inner
                    AST.Lambda visibility name (Just domain) body -> do
                        coreDomain <- typeTerm context locals coreLocals domain
                        normalizedExpected <- whnfExpected coreEnv expectedCore
                        let bodyExpected = case normalizedExpected of
                                Just (Core.Pi _ _ codom) -> Just codom
                                _ -> Nothing
                            extContext = extendContextType name domain context
                        coreBody <- go ValueMode extContext (name : locals) (Just coreDomain : coreLocals) bodyExpected body
                        pure (Core.Lambda visibility coreDomain coreBody)
                    AST.Lambda visibility name Nothing body
                        | allowAmbiguous -> do
                            normalizedExpected <- whnfExpected coreEnv expectedCore
                            case normalizedExpected of
                                Just (Core.Pi _ coreDomain coreCodom) -> do
                                    ensureSurface coreDomain
                                    let surfaceDomain = coreToSurface (Set.union (Set.fromList (contextLocals context ++ locals)) (Map.keysSet (contextTypes context))) locals coreDomain
                                        extContext = extendContextType name surfaceDomain context
                                    coreBody <- go ValueMode extContext (name : locals) (Just coreDomain : coreLocals) (Just coreCodom) body
                                    pure (Core.Lambda visibility coreDomain coreBody)
                                _ -> Left (MissingLambdaDomain name)
                    AST.Lambda _ name Nothing _ -> Left (MissingLambdaDomain name)
                    AST.Application visibility function argument
                        | allowAmbiguous && needsResultType expression ->
                            maybe (Left (MissingCaseMotive expression)) (lowerInPlace context locals coreLocals expression) expectedCore
                        | otherwise -> do
                            coreFunction <- go (if effMode == TypeMode && isDataHead function then TypeMode else ValueMode) context locals coreLocals Nothing function
                            lowerArgument effMode context locals coreLocals coreFunction visibility argument
                    AST.Pi visibility name domain codomain -> do
                        coreDomain <- typeTerm context locals coreLocals domain
                        let extContext = extendContextType name domain context
                        coreCodomain <- typeTerm extContext (name : locals) (Just coreDomain : coreLocals) codomain
                        pure (Core.Pi visibility coreDomain coreCodomain)
                    AST.Let name (Just annotation) value body -> do
                        coreAnnotation <- typeTerm context locals coreLocals annotation
                        coreValue <- go ValueMode context locals coreLocals (Just coreAnnotation) value
                        let extContext = extendContextDefinition name annotation value context
                            bodyExpected = fmap (Core.shift 1 0) expectedCore
                        coreBody <- go effMode extContext (name : locals) (Just coreAnnotation : coreLocals) bodyExpected body
                        pure (Core.Let coreAnnotation coreValue coreBody)
                    AST.Let name Nothing value body
                        | allowAmbiguous -> do
                            coreValue <- go ValueMode context locals coreLocals Nothing value
                            inferred <- inferCoreChecked coreEnv coreLocals coreValue
                            case inferred of
                                Just coreAnnotation -> do
                                    ensureSurface coreAnnotation
                                    let surfaceAnnotation = coreToSurface (Set.union (Set.fromList (contextLocals context ++ locals)) (Map.keysSet (contextTypes context))) locals coreAnnotation
                                        extContext = extendContextDefinition name surfaceAnnotation value context
                                        bodyExpected = fmap (Core.shift 1 0) expectedCore
                                    coreBody <- go effMode extContext (name : locals) (Just coreAnnotation : coreLocals) bodyExpected body
                                    pure (Core.Let coreAnnotation coreValue coreBody)
                                Nothing -> Left (MissingLetType name)
                    AST.Let name Nothing _ _ -> Left (MissingLetType name)
                    AST.Located _ inner -> go effMode context locals coreLocals expectedCore inner
                    AST.Annotation term _ -> go effMode context locals coreLocals expectedCore term
                    AST.Case target motive branches ->
                        lowerCaseEntry context locals coreLocals expectedCore expression target motive (throughDefault branches)
                    AST.Literal literal -> Right (Core.Literal literal)
                    AST.PrimType primitive -> Right (Core.PrimitiveType primitive)
                    AST.PrimOp operation -> Right (Core.PrimitiveOp operation)
                    AST.Identity -> Right Core.Identity
                    AST.Reflexivity -> Right Core.Reflexivity
                    AST.J -> Right Core.J
                    AST.Quotient constant -> Right (Core.Quotient constant)
                    AST.Axiom constant -> Right (Core.Axiom constant)
                    AST.Access constant -> Right (Core.Access constant)
                    AST.VoidType -> Right Core.Void
                    AST.Abort -> Right Core.Abort
                    AST.ByRun body ->
                        Core.ByRun <$> go ValueMode context locals coreLocals (Just (Core.Global (Core.DataRef (Identifier "Bool")))) body
                    AST.Hole _ -> Left (UnsupportedExpression expression)
                    AST.MetaVar _ -> Left (UnsupportedExpression expression)
                    AST.Projection{} -> Left (UnsupportedExpression expression)
                    AST.RecordLiteral{} -> Left (UnsupportedExpression expression)
                    AST.Tuple _ -> Left (UnsupportedExpression expression)

        -- the application of a lowered function, whose type says what is expected of the argument.
        lowerArgument mode context locals coreLocals coreFunction visibility argument = do
            inferred <- inferCoreChecked coreEnv coreLocals coreFunction
            normalized <- whnfExpected coreEnv inferred
            Core.Application visibility coreFunction <$> case normalized of
                Just (Core.Pi _ coreDomain _) -> go ValueMode context locals coreLocals (Just coreDomain) argument
                _ -> go (if allowAmbiguous then mode else ValueMode) context locals coreLocals Nothing argument

        -- a function that is applied where it is written, whose body has the type that is expected of the
        -- application. a term that the core does not accept is dropped and counts as unread.
        lowerInPlace context locals coreLocals expression expected = do
            let (function, arguments) = visibleSpine expression
            coreFunction <- lowerWithResult context locals coreLocals expected (length arguments) function
            built <- foldM (\applied (visibility, argument) -> lowerArgument ValueMode context locals coreLocals applied visibility argument) coreFunction arguments
            needsEquation <- needsIndexEquationChecked coreEnv coreLocals built
            if needsEquation then Left (MissingCaseMotive expression) else Right built

        -- a function whose result after the given number of arguments has a known type.
        lowerWithResult context locals coreLocals result count function = case stripLocations function of
            body | count == 0 -> go ValueMode context locals coreLocals (Just result) body
            AST.Lambda visibility name (Just domain) body -> do
                coreDomain <- typeTerm context locals coreLocals domain
                Core.Lambda visibility coreDomain <$> lowerWithResult (extendContextType name domain context) (name : locals) (Just coreDomain : coreLocals) (Core.shift 1 0 result) (count - 1) body
            other -> go ValueMode context locals coreLocals Nothing other

        lowerCaseEntry context locals coreLocals expectedCore expression target motive branches =
            case stripLocations target of
                AST.Variable name
                    | name `elem` locals || (not allowAmbiguous && Map.member name (contextTypes context)) ->
                        lowerDirectCase context locals coreLocals expectedCore expression name target motive branches
                _
                    | allowAmbiguous ->
                        lowerLetCase context locals coreLocals expectedCore expression target motive branches
                _ -> Left (UnsupportedCaseTarget target)

        lowerLetCase context locals coreLocals expectedCore expression target motive branches = do
            coreScrutinee <- go ValueMode context locals coreLocals (if needsResultType target then typeOfPatterns branches else Nothing) target
            inferred <- inferCoreChecked coreEnv coreLocals coreScrutinee
            scrutineeType <- case inferred of
                Just ty -> whnfOrKeep coreEnv ty >>= withReducedEnds coreEnv
                Nothing -> Left (UnsupportedCaseTarget target)
            ensureSurface scrutineeType
            let taken = Set.unions [Set.fromList (contextLocals context ++ locals), Map.keysSet (contextTypes context), freeVariables target, maybe Set.empty (freeVariables . snd) motive]
                scrutVar = freshLocalIdentifier (Identifier "_scrut") taken
                surfaceType = coreToSurface taken locals scrutineeType
                context' = extendContextType scrutVar surfaceType context
                locals' = scrutVar : locals
                coreLocals' = Just scrutineeType : coreLocals
                expectedCore' = fmap (Core.shift 1 0) expectedCore
            innerCase <- lowerDirectCase context' locals' coreLocals' expectedCore' expression scrutVar (AST.Variable scrutVar) motive branches
            pure (Core.Let scrutineeType coreScrutinee innerCase)

        -- the type that the patterns of a match tell, when it is a primitive one or a datatype without parameters.
        typeOfPatterns branches = listToMaybe [matched | branch <- branches, Just matched <- [typeOfPattern (branchPattern branch)]]
        typeOfPattern pattern = case pattern of
            PatAs _ inner -> typeOfPattern inner
            PatLit (AST.LitInt _) -> Just (Core.PrimitiveType AST.PTInt)
            PatLit (AST.LitChar _) -> Just (Core.PrimitiveType AST.PTChar)
            PatLit (AST.LitFloat _) -> Just (Core.PrimitiveType AST.PTFloat)
            PatCon constructor _
                | [owner] <- owners constructor
                , Just declaration <- Map.lookup owner (Core.globalDataDeclarations coreEnv)
                , Core.Sort _ <- Core.coreDataType declaration ->
                    Just (Core.Global (Core.DataRef owner))
            _ -> Nothing

        lowerDirectCase context locals coreLocals expectedCore expression targetName target motive branches
            | unread : _ <- filter (not . isFlatBranch) branches
            , not (isIdentity (Map.lookup targetName (contextTypes context))) = do
                expected <- maybe (Right expectedCore) (\(name, result) -> Just <$> typeTerm context locals coreLocals (substitute name target result)) motive
                trueGuards <- knownTrueGuards context locals coreLocals branches
                case go ValueMode context locals coreLocals expected (compileCaseBranchesOr (`Set.member` trueGuards) (AST.Hole Nothing) targetName branches) of
                    Left (UnsupportedExpression (AST.Hole Nothing)) -> Left (UnsupportedCaseBranch unread)
                    result -> result
            | otherwise = case lowerFlatCase context locals coreLocals expectedCore expression targetName target motive branches of
                Left failure | allowAmbiguous && needsEquations failure -> lowerWithEquations failure context locals coreLocals expectedCore targetName target motive branches
                result -> result
          where
            needsEquations failure = case failure of
                UnsupportedCaseIndex _ -> True
                UnsupportedReflBranches _ -> True
                _ -> False
            isIdentity = maybe False ((== AST.Identity) . fst . applicationSpine . weakHeadNormalType (typeConstructorContext context))

        -- | collect guard variable names that normalize to true in the core, propagating level limit exhaustion.
        knownTrueGuards context locals coreLocals branches = do
            let guardNames = Set.toList (Set.fromList [name | branch <- branches, GuardedRhs guards _ <- branchRhss branch, BoolGuard (AST.Variable name) <- guards])
            matched <-
                filterM
                    ( \name -> case go ValueMode context locals coreLocals Nothing (AST.Variable name) of
                        Left CoreLevelComparisonExhausted -> Left CoreLevelComparisonExhausted
                        Left _ -> Right False
                        Right lowered -> (== Just (Core.Global (Core.ConstructorRef (Identifier "Bool") (Identifier "True")))) <$> whnfChecked coreEnv lowered
                    )
                    guardNames
            pure (Set.fromList matched)

        -- a match at an index that is not a variable, or on an equation whose right end is none, is written
        -- with simpler matches. a term that the core does not accept is dropped, and the failure stays.
        lowerWithEquations failure context locals coreLocals expectedCore targetName target motive branches = do
            targetType <- maybe (Left failure) (Right . weakHeadNormalType (typeConstructorContext context)) (Map.lookup targetName (contextTypes context))
            expected <- maybe (maybe (Left failure) Right expectedCore) (\(name, result) -> typeTerm context locals coreLocals (substitute name target result)) motive
            let names = Set.unions ([Set.fromList (contextLocals context ++ locals), Map.keysSet (contextTypes context), freeVariables targetType, freeVariables (AST.Case target motive branches)] ++ map (Set.fromList . patternBindings . branchPattern) branches)
                ends = stripLocations . weakHeadNormalType context
                accepted lowered = do
                    built <- lowered
                    needsEquation <- needsIndexEquationChecked coreEnv coreLocals built
                    if needsEquation then Left failure else Right built
                shapeOf name = do
                    dataName <- listToMaybe (owners name)
                    ConstructorShape <$> Map.lookup name (contextTypes context) <*> (Core.coreDataParameterCount <$> Map.lookup dataName (Core.globalDataDeclarations coreEnv))
                proofNamed branch = case reflBinder (branchPattern branch) of
                    Just (Just name) -> branch{branchPattern = PatCon (Identifier "Refl") [], branchRhss = [GuardedRhs guards (substitute name target body) | GuardedRhs guards body <- branchRhss branch], branchWhere = map (substWhereStmt (substitute name target)) (branchWhere branch)}
                    _ -> branch
            case visibleSpine targetType of
                (AST.Identity, [(_, domain), (_, left), (_, right)]) ->
                    let equation = Equation domain (ends left) (ends right) target
                     in maybe (Left failure) (accepted . go ValueMode context locals coreLocals (Just expected)) (simplerMatch shapeOf (Set.fromList locals) names equation (map proofNamed branches))
                (AST.Variable dataName, arguments)
                    | Just info <- Map.lookup dataName declared -> accepted (lowerOverIndices failure context locals coreLocals names expected dataName info arguments target branches)
                _ -> Left failure

        -- the match at new variables for the indices that are not variables, where every alternative takes
        -- the equations between its own indices and those of the value, applied to the indices, the value
        -- and the proofs that the equations hold.
        lowerOverIndices failure context locals coreLocals names expected dataName info arguments target branches = do
            unless (length arguments == length binders && not (null unknown)) (Left failure)
            ((innerContext, innerLocals, innerCoreLocals), domains) <- foldM bindLocal ((context, locals, coreLocals), []) ([(name, domain) | (name, domain, _) <- unknown] ++ [(valueName, family)])
            statements <- mapM (typeTerm innerContext innerLocals innerCoreLocals . equationType) equations
            let underProofs = foldr (\(position, statement) rest -> Core.Pi Explicit (Core.shift position 0 statement) rest) (Core.shift (length domains + length statements) 0 expected) (zip [0 ..] statements)
            match <- go ValueMode innerContext innerLocals innerCoreLocals (Just underProofs) (AST.Case (AST.Variable valueName) Nothing (alternativesWithProofs proofNames target [(constructor, fieldsOf constructor) | (constructor, _) <- dataConstructors info] (drop (2 * length indices) generated) branches))
            values <- mapM (\(_, domain, index) -> typeTerm context locals coreLocals domain >>= \coreDomain -> go ValueMode context locals coreLocals (Just coreDomain) index) unknown
            value <- go ValueMode context locals coreLocals Nothing target
            reflexivities <- mapM (\(_, domain, index) -> go ValueMode context locals coreLocals Nothing (AST.Application Explicit (AST.Application Explicit AST.Reflexivity domain) index)) unknown
            pure (Core.applyMany (foldl (flip (Core.Lambda Explicit)) match domains) (map ((,) Explicit) (values ++ value : reflexivities)))
          where
            parameterCount = maybe (uniformPrefixCount context dataName info) Core.coreDataParameterCount (Map.lookup dataName (Core.globalDataDeclarations coreEnv))
            binders = dataParams info ++ dataIndices info
            (parameterBinders, indexBinders) = splitAt parameterCount binders
            (parameters, indices) = splitAt parameterCount (map snd arguments)
            sources = optionalIndexVariables (Set.fromList (contextLocals context ++ locals)) indices
            valueName = freshLocalIdentifier (Identifier "_value") names
            generated = freshLocalIdentifiers (map (const (Identifier "_index")) indices ++ map (const (Identifier "_same")) indices ++ repeat (Identifier "_field")) (Set.insert valueName names)
            indexNames = take (length indices) generated
            proofNames = take (length unknown) (drop (length indices) generated)
            general = [maybe (AST.Variable name) (const index) source | (name, index, source) <- zip3 indexNames indices sources]
            unknown = [(name, domain, index) | (name, domain, index, Nothing) <- List.zip4 indexNames (indexDomains parameterBinders indexBinders parameters general) indices sources]
            family = foldl (\function ((visibility, _), argument) -> AST.Application visibility function argument) (AST.Variable dataName) (zip arguments (parameters ++ general))
            equations = [Equation domain (AST.Variable name) index (AST.Variable proof) | ((name, domain, index), proof) <- zip unknown proofNames]
            fieldsOf constructor = maybe [] (drop parameterCount . typeVisibilities) (Map.lookup constructor (contextTypes context))
            typeVisibilities ty = case weakHeadNormalType context ty of
                AST.Pi visibility _ _ codomain -> visibility : typeVisibilities codomain
                _ -> []
            bindLocal ((outerContext, outerLocals, outerCoreLocals), domains) (name, domain) = do
                coreDomain <- typeTerm outerContext outerLocals outerCoreLocals domain
                pure ((extendContextType name domain outerContext, name : outerLocals, Just coreDomain : outerCoreLocals), coreDomain : domains)

        lowerFlatCase context locals coreLocals expectedCore expression targetName target motive branches = do
            targetType <- maybe (Left (MissingCaseTargetType targetName)) Right (Map.lookup targetName (contextTypes context))
            let whnfTarget = weakHeadNormalType (typeConstructorContext context) targetType
                (headType, typeArguments) = applicationSpine whnfTarget
                declaredVisibilities = case visibleSpine targetType of
                    (AST.Identity, arguments) -> all ((== Explicit) . fst) arguments
                    _ -> True
                identitySpine = case visibleSpine whnfTarget of
                    (AST.Identity, [(Explicit, typeA), (Explicit, left), (Explicit, right)]) | declaredVisibilities -> Just (typeA, left, right)
                    _ -> Nothing
                scrutinee = go ValueMode context locals coreLocals Nothing target
            case (motive, expectedCore) of
                (Nothing, Nothing) -> Left (MissingCaseMotive expression)
                _
                    | headType == AST.VoidType && null branches -> do
                        result <- maybe (maybe (Left (MissingCaseMotive expression)) Right expectedCore) (\(name, result) -> typeTerm context locals coreLocals (substitute name target result)) motive
                        (\value -> Core.applyMany Core.Abort [(Explicit, result), (Explicit, value)]) <$> scrutinee
                    | isJust identitySpine ->
                        maybe (Left (UnsupportedCaseTarget target)) (\spine -> lowerRefl context locals coreLocals expectedCore motive spine branches targetName target) identitySpine
                    | literalType headType typeArguments && (headType /= AST.Variable (Identifier "List") || any isLiteralBranch branches) -> do
                        loweredType <- typeTerm context locals coreLocals whnfTarget
                        loweredMotive <- case (motive, expectedCore) of
                            (Just (motiveName, motiveResult), _) ->
                                let generalizedResult = if motiveName == targetName then motiveResult else substitute targetName (AST.Variable motiveName) motiveResult
                                 in Core.Lambda AST.Explicit loweredType <$> typeTerm (extendContextType motiveName targetType context) (motiveName : locals) (Just loweredType : coreLocals) generalizedResult
                            (_, Just expCore) ->
                                let motiveBody = case elemIndex targetName locals of
                                        Just tIdx -> remapFreeBounds (\orig -> if orig == tIdx then 0 else orig + 1) expCore
                                        Nothing -> Core.shift 1 0 expCore
                                 in Right (Core.Lambda AST.Explicit loweredType motiveBody)
                        alternatives <- mapM (literalAlternative context locals coreLocals expectedCore loweredMotive motive target) branches
                        Core.Case <$> scrutinee <*> pure loweredMotive <*> pure alternatives
                    | AST.Variable dataName <- headType
                    , Just info <- Map.lookup dataName declared -> do
                        let effectiveParamCount = maybe (uniformPrefixCount context dataName info) Core.coreDataParameterCount (Map.lookup dataName (Core.globalDataDeclarations coreEnv))
                            allBinders = dataParams info ++ dataIndices info
                            (paramBinders, indexBindersInfo) = splitAt effectiveParamCount allBinders
                            (parameterArguments, indexArguments) = splitAt effectiveParamCount typeArguments
                        unless (length typeArguments == length allBinders) (Left (UnsupportedDependentCase expression))
                        (loweredParams, indexCoreBinders) <- resolveIndexBinders context locals coreLocals dataName info effectiveParamCount paramBinders indexBindersInfo parameterArguments
                        indexModes <- mapM (\(_, dom) -> indexModeFor <$> whnfOrKeep coreEnv dom) indexCoreBinders
                        let maybeSources = optionalIndexVariables (Set.fromList (contextLocals context ++ locals)) indexArguments
                            maybeTargetIdx = elemIndex targetName locals
                            indexSourcePairs = [(i, srcIdx) | (i, Just srcName) <- zip [0 ..] maybeSources, Just srcIdx <- [elemIndex srcName locals], Just srcIdx /= maybeTargetIdx]
                            canAbstract = isJust maybeTargetIdx && (null indexBindersInfo || all isJust maybeSources)
                        (maybeIndexSources, depVars, abstractTarget, loweredMotive) <- case (motive, expectedCore) of
                            (Just (motiveName, motiveResult), _) -> do
                                indexSources <- indexVariables (Set.fromList (contextLocals context ++ locals)) indexArguments
                                let used = Set.unions [Set.fromList (contextLocals context ++ locals), Set.fromList [motiveName, targetName], freeVariables motiveResult, Set.unions (map freeVariables typeArguments)]
                                    (indexNames, _) = foldl (\(names, taken) (_, binder, _) -> let name = freshLocalIdentifier (if binder == AST.Identifier "_" then AST.Identifier "index" else binder) taken in (names ++ [name], Set.insert name taken)) ([], used) indexBindersInfo
                                    indexBinders = zip3 [visibility | (visibility, _, _) <- indexBindersInfo] indexNames (indexDomains paramBinders indexBindersInfo parameterArguments (map AST.Variable indexNames))
                                    family = foldl (\function (visibility, argument) -> AST.Application visibility function argument) (AST.Variable dataName) (zip (map (\(v, _, _) -> v) allBinders) (parameterArguments ++ map AST.Variable indexNames))
                                    generalized = foldl (\body (source, name) -> substitute source (AST.Variable name) body) (if motiveName == targetName then motiveResult else substitute targetName (AST.Variable motiveName) motiveResult) [(source, name) | (source, name) <- zip indexSources indexNames, source /= motiveName]
                                    motiveExpression = foldr (\(visibility, name, domain) body -> AST.Lambda visibility name (Just domain) body) (AST.Lambda AST.Explicit motiveName (Just family) generalized) indexBinders
                                lm <- typeTerm context locals coreLocals motiveExpression
                                pure (map Just indexSources, [], True, lm)
                            (_, Just expCore) -> do
                                let computedDepVars = case (canAbstract, maybeTargetIdx) of
                                        (True, Just tIdx) ->
                                            let scrutSet = Set.fromList (tIdx : map snd indexSourcePairs)
                                                maxScrut = Set.findMax scrutSet
                                                step (acc, depSet) j
                                                    | Set.member j scrutSet = (acc, depSet)
                                                    | j < length coreLocals
                                                    , Just rawTy <- coreLocals !! j =
                                                        let tyInScope = Core.shift (j + 1) 0 rawTy
                                                         in if not (Set.disjoint (Core.freeIndices tyInScope) depSet)
                                                                then ((j, locals !! j, tyInScope) : acc, Set.insert j depSet)
                                                                else (acc, depSet)
                                                    | otherwise = (acc, depSet)
                                             in reverse (fst (foldl step ([], scrutSet) [maxScrut - 1, maxScrut - 2 .. 0]))
                                        _ -> []
                                    lm = buildInferredDataMotive dataName indexCoreBinders loweredParams maybeTargetIdx indexSourcePairs canAbstract computedDepVars expCore
                                pure (maybeSources, computedDepVars, canAbstract, lm)
                        alternatives <- case branches of
                            [onlyBranch]
                                | null depVars
                                , null indexBindersInfo
                                , isJust (defaultPatternBinder (branchPattern onlyBranch)) ->
                                    (: []) <$> literalAlternative context locals coreLocals expectedCore loweredMotive motive target onlyBranch
                            _ -> lowerDataBranches context locals coreLocals expectedCore motive loweredMotive dataName info effectiveParamCount indexBindersInfo indexModes parameterArguments loweredParams maybeIndexSources targetName depVars abstractTarget branches
                        built <- (\c -> Core.applyMany c [(Explicit, Core.Bound j) | (j, _, _) <- depVars]) <$> (Core.Case <$> scrutinee <*> pure loweredMotive <*> pure alternatives)
                        case [argument | (argument, Nothing) <- zip indexArguments maybeSources] of
                            argument : _ | allowAmbiguous -> do
                                needsEquation <- needsIndexEquationChecked coreEnv coreLocals built
                                if needsEquation then Left (UnsupportedCaseIndex argument) else Right built
                            _ -> Right built
                    | otherwise -> Left (UnsupportedCaseTarget (weakHeadNormalType context targetType))

        -- | choose lowering mode for an index argument from its normalized domain.
        indexModeFor dom = case dom of
            Core.Prop -> TypeMode
            Core.Sort _ -> TypeMode
            _ -> ValueMode

        lowerParameterArguments context locals coreLocals dataName paramBinders parameterArguments =
            case Map.lookup dataName (Core.globalDataDeclarations coreEnv) of
                Just decl -> peelAndLower (Core.coreDataType decl) parameterArguments
                Nothing -> mapM (\(vis, arg) -> (,) vis <$> go TypeMode context locals coreLocals Nothing arg) (zip (map (\(v, _, _) -> v) paramBinders) parameterArguments)
          where
            peelAndLower _ [] = Right []
            peelAndLower ty (arg : rest) = do
                normalized <- whnfChecked coreEnv ty
                case normalized of
                    Just (Core.Pi vis dom cod) -> do
                        coreArg <- go ValueMode context locals coreLocals (Just dom) arg
                        restArgs <- peelAndLower (Core.substituteTop coreArg cod) rest
                        pure ((vis, coreArg) : restArgs)
                    _ -> mapM (\a -> (,) Explicit <$> go TypeMode context locals coreLocals Nothing a) (arg : rest)

        resolveIndexBinders context locals coreLocals dataName info effectiveParamCount paramBinders indexBindersInfo parameterArguments = do
            decl <- case Map.lookup dataName (Core.globalDataDeclarations coreEnv) of
                Just d -> Right d
                Nothing -> do
                    let surfaceType = foldr (\(vis, p, d) cod -> AST.Pi vis p d cod) (dataUniverse info) (dataParams info)
                    dt <- typeTerm context [] [] surfaceType
                    pure (DataDecl dt effectiveParamCount Map.empty)
            loweredParams <- lowerParameterArguments context locals coreLocals dataName paramBinders parameterArguments
            indexTelescope <- instantiateCorePis coreEnv (map snd loweredParams) (Core.coreDataType decl)
            (indexCoreBinders, _) <- peelCorePis coreEnv (length indexBindersInfo) indexTelescope
            pure (loweredParams, indexCoreBinders)

        buildInferredDataMotive dataName indexCoreBinders loweredParams maybeTargetIdx indexSourcePairs canAbstract depVars expCore =
            let indexCount = length indexCoreBinders
                familyArgs =
                    [(vis, Core.shift indexCount 0 arg) | (vis, arg) <- loweredParams]
                        ++ [(vis, Core.Bound (indexCount - 1 - i)) | (i, (vis, _)) <- zip [0 ..] indexCoreBinders]
                familyCore = Core.applyMany (Core.Global (Core.DataRef dataName)) familyArgs
                motiveBody = case (canAbstract, maybeTargetIdx) of
                    (True, Just tIdx) ->
                        let m = length depVars
                            depIndices = [j | (j, _, _) <- depVars]
                            idxLookup = [(srcIdx, i) | (i, srcIdx) <- indexSourcePairs]
                            abstractAt r term = remapFreeBounds mapIdx term
                              where
                                mapIdx orig
                                    | orig == tIdx = r
                                    | Just i <- lookup orig idxLookup = r + (indexCount - i)
                                    | Just s <- elemIndex orig (take r depIndices) = r - 1 - s
                                    | otherwise = orig + indexCount + 1 + r
                         in foldr
                                (\(r, (_, _, tyInScope)) acc -> Core.Pi Explicit (abstractAt r tyInScope) acc)
                                (abstractAt m expCore)
                                (zip [0 ..] depVars)
                    _ -> Core.shift (indexCount + 1) 0 expCore
             in foldr (\(vis, dom) acc -> Core.Lambda vis dom acc) (Core.Lambda Explicit familyCore motiveBody) indexCoreBinders

        lowerRefl context locals coreLocals expectedCore motive (typeA, left, right) branches targetName target = do
            let bound = Set.fromList (contextLocals context ++ locals)
                rightSource = case stripLocations (weakHeadNormalType context right) of
                    AST.Variable name | Set.member name bound -> Just name
                    _ -> Nothing
                targetIdx = elemIndex targetName locals
                rightIdx = rightSource >>= \name -> if name == targetName then Nothing else elemIndex name locals
                depVars = case (motive, expectedCore, targetIdx) of
                    (Nothing, Just _, Just tIdx) ->
                        let scrutSet = Set.fromList (tIdx : maybeToList rightIdx)
                            maxScrut = Set.findMax scrutSet
                            step (acc, depSet) j
                                | Set.member j scrutSet = (acc, depSet)
                                | j < length coreLocals
                                , Just rawTy <- coreLocals !! j =
                                    let tyInScope = Core.shift (j + 1) 0 rawTy
                                     in if not (Set.disjoint (Core.freeIndices tyInScope) depSet)
                                            then ((j, locals !! j, tyInScope) : acc, Set.insert j depSet)
                                            else (acc, depSet)
                                | otherwise = (acc, depSet)
                         in reverse (fst (foldl step ([], scrutSet) [maxScrut - 1, maxScrut - 2 .. 0]))
                    _ -> []
            (singleBranch, binder, body, wheres) <- case branches of
                [br@(CaseBranch pattern [GuardedRhs [] reflBody] branchWheres)] | Just named <- reflBinder pattern -> Right (br, named, reflBody, branchWheres)
                [single] -> Left (UnsupportedCaseBranch single)
                _ -> Left (UnsupportedReflBranches branches)
            loweredMotive <- case (motive, expectedCore) of
                (Just (motiveName, motiveResult), _) -> do
                    let used = Set.unions [bound, Set.fromList [targetName, motiveName], freeVariables motiveResult, freeVariables typeA, freeVariables left, freeVariables right]
                        rightName = freshLocalIdentifier (AST.Identifier "right") used
                        identityOf endpoint = AST.Application Explicit (AST.Application Explicit (AST.Application Explicit AST.Identity typeA) left) endpoint
                        targetAbstracted = if motiveName == targetName then motiveResult else substitute targetName (AST.Variable motiveName) motiveResult
                        generalized = case rightSource of
                            Just name | name /= motiveName -> substitute name (AST.Variable rightName) targetAbstracted
                            _ -> targetAbstracted
                        motiveExpression = AST.Lambda Explicit rightName (Just typeA) (AST.Lambda Explicit motiveName (Just (identityOf (AST.Variable rightName))) generalized)
                    typeTerm context locals coreLocals motiveExpression
                (_, Just expCore) -> do
                    coreTypeA <- typeTerm context locals coreLocals typeA
                    coreLeft <- go ValueMode context locals coreLocals Nothing left
                    let proofDomain = Core.applyMany Core.Identity [(Explicit, Core.shift 1 0 coreTypeA), (Explicit, Core.shift 1 0 coreLeft), (Explicit, Core.Bound 0)]
                        m = length depVars
                        depIndices = [j | (j, _, _) <- depVars]
                        abstractAt r term = remapFreeBounds abstractRefl term
                          where
                            abstractRefl orig
                                | Just orig == targetIdx = r
                                | Just orig == rightIdx = r + 1
                                | Just s <- elemIndex orig (take r depIndices) = r - 1 - s
                                | otherwise = orig + 2 + r
                        motiveBody =
                            foldr
                                (\(r, (_, _, tyInScope)) acc -> Core.Pi Explicit (abstractAt r tyInScope) acc)
                                (abstractAt m expCore)
                                (zip [0 ..] depVars)
                    pure (Core.Lambda Explicit coreTypeA (Core.Lambda Explicit proofDomain motiveBody))
                (_, Nothing) -> Left (MissingCaseMotive (AST.Case target motive branches))
            branchExpected <-
                if isJust motive || isJust expectedCore
                    then do
                        coreTypeA <- typeTerm context locals coreLocals typeA
                        coreLeft <- go ValueMode context locals coreLocals Nothing left
                        let coreRefl = Core.applyMany Core.Reflexivity [(Explicit, coreTypeA), (Explicit, coreLeft)]
                        whnfChecked coreEnv (Core.applyMany loweredMotive [(Explicit, coreLeft), (Explicit, coreRefl)])
                    else pure Nothing
            let reflexivity = AST.Application Explicit (AST.Application Explicit AST.Reflexivity typeA) left
                named = maybe body (\name -> substitute name reflexivity body) binder
                afterProof = if binder == Just targetName then named else substitute targetName reflexivity named
                refined = case rightSource of
                    Just name | binder /= Just name -> substitute name left afterProof
                    _ -> afterProof
                substWheres f = map (substWhereStmt f) wheres
                namedWheres = maybe wheres (\name -> substWheres (substitute name reflexivity)) binder
                afterProofWheres = if binder == Just targetName then namedWheres else map (substWhereStmt (substitute targetName reflexivity)) namedWheres
                refinedWheres = case rightSource of
                    Just name | binder /= Just name -> map (substWhereStmt (substitute name left)) afterProofWheres
                    _ -> afterProofWheres
            loweredBody <-
                if null depVars
                    then lowerBranchBodyWithWheres singleBranch refinedWheres refined context locals coreLocals branchExpected
                    else do
                        peeled <- peelConvoy (length depVars) (fromMaybe Core.typeSort branchExpected)
                        case peeled of
                            Just (convoyDomains, finalExpected) -> do
                                mapM_ ensureSurface convoyDomains
                                let extendConvoy (bCtx, bLocals, bCoreLocals) ((_, depName, _), dom) =
                                        let taken = Set.union (Set.fromList (contextLocals bCtx ++ bLocals)) (Map.keysSet (contextTypes bCtx))
                                            surfaceDom = coreToSurface taken bLocals dom
                                         in (extendContextType depName surfaceDom bCtx, depName : bLocals, Just dom : bCoreLocals)
                                    (finalCtx, finalLocals, finalCoreLocals) = foldl extendConvoy (context, locals, coreLocals) (zip depVars convoyDomains)
                                innerBody <- lowerBranchBodyWithWheres singleBranch refinedWheres refined finalCtx finalLocals finalCoreLocals (Just finalExpected)
                                pure (foldr (\dom acc -> Core.Lambda Explicit dom acc) innerBody convoyDomains)
                            Nothing -> lowerBranchBodyWithWheres singleBranch refinedWheres refined context locals coreLocals branchExpected
            loweredProof <- go ValueMode context locals coreLocals Nothing target
            let built = Core.applyMany (Core.Case loweredProof loweredMotive [Core.ReflAlt loweredBody]) [(Explicit, Core.Bound j) | (j, _, _) <- depVars]
            when (allowAmbiguous && isNothing rightSource) $ do
                needsEquation <- needsIndexEquationChecked coreEnv coreLocals built
                when needsEquation (Left (UnsupportedCaseIndex right))
            pure built

        reflBinder pattern = case pattern of
            PatCon constructor [PatWild, PatWild] | constructor == AST.Identifier "Refl" -> Just Nothing
            PatCon constructor [] | constructor == AST.Identifier "Refl" -> Just Nothing
            PatWild -> Just Nothing
            PatVar name -> Just (Just name)
            PatAs name (PatCon constructor []) | constructor == AST.Identifier "Refl" -> Just (Just name)
            PatAs name PatWild -> Just (Just name)
            _ -> Nothing

        literalType headType typeArguments = case (headType, map stripLocations typeArguments) of
            (AST.PrimType primitive, []) -> primitive `elem` [PTInt, PTFloat, PTChar]
            (AST.Variable list, [AST.PrimType PTChar]) -> list == AST.Identifier "List"
            (AST.Quotient AST.QuotientType, [_, _]) -> True
            _ -> False

        isLiteralBranch (CaseBranch pat _ _) = case pat of
            PatLit _ -> True
            PatAs _ (PatLit _) -> True
            _ -> False

        lowerDataBranches context locals coreLocals expectedCore motive loweredMotive dataName info effectiveParamCount indexBindersInfo indexModes parameterArguments loweredParams maybeIndexSources targetName depVars abstractTarget branches =
            case reverse branches of
                lastBranch@(CaseBranch pat [GuardedRhs [] defBody] defWheres) : revInit
                    | Just maybeVar <- defaultPatternBinder pat
                    , allowAmbiguous -> do
                        let initBranches = reverse revInit
                        initAlts <- mapM (constructorAlternative context locals coreLocals expectedCore motive loweredMotive dataName info effectiveParamCount indexBindersInfo indexModes parameterArguments loweredParams maybeIndexSources targetName depVars abstractTarget) initBranches
                        let matchedCons = [con | CaseBranch (PatCon con _) _ _ <- initBranches]
                            remainingCons = [con | (con, _) <- dataConstructors info, con `notElem` matchedCons]
                        expandedAlts <- mapM (expandDefaultAlternative context locals coreLocals expectedCore motive loweredMotive dataName effectiveParamCount indexBindersInfo indexModes parameterArguments loweredParams maybeIndexSources targetName depVars abstractTarget lastBranch maybeVar defBody defWheres) remainingCons
                        pure (initAlts ++ expandedAlts)
                _ ->
                    mapM (constructorAlternative context locals coreLocals expectedCore motive loweredMotive dataName info effectiveParamCount indexBindersInfo indexModes parameterArguments loweredParams maybeIndexSources targetName depVars abstractTarget) branches

        expandDefaultAlternative context locals coreLocals expectedCore motive loweredMotive dataName effectiveParamCount indexBindersInfo indexModes parameterArguments loweredParams maybeIndexSources targetName depVars abstractTarget branch maybeVar defBody defWheres constructor = do
            constructorType <- maybe (Left (CaseConstructorMismatch dataName constructor)) Right (Map.lookup constructor (contextTypes context))
            (paramVisibilities, remaining) <- maybe (Left (UnsupportedConstructorBinders constructor)) Right (peelLeadingParameters parameterArguments constructorType)
            let reserved = Set.unions [Set.fromList (contextLocals context ++ locals), Map.keysSet (contextTypes context), Set.fromList [s | Just s <- maybeIndexSources], maybe Set.empty Set.singleton maybeVar, freeVariables defBody]
            (binders, result) <- replayAllBinders context reserved remaining
            let (_, resultArguments) = applicationSpine result
                refinements = [(source, refinement) | (Just source, refinement) <- zip maybeIndexSources (drop effectiveParamCount resultArguments)]
                conWithParams = foldl (\fn (vis, arg) -> AST.Application vis fn arg) (AST.Variable constructor) (zip paramVisibilities parameterArguments)
                reconstructed = foldl (\fn (vis, fname, _) -> AST.Application vis fn (AST.Variable fname)) conWithParams binders
                substVar = maybe id (\x -> substitute x reconstructed) maybeVar
                substTarget = if isJust motive || abstractTarget then substitute targetName reconstructed else id
                applyAll = (\e -> foldl (\acc (src, ref) -> substitute src ref acc) e refinements) . substTarget . substVar
                refinedBody = applyAll defBody
                refinedWheres = map (substWhereStmt applyAll) defWheres
            buildConstructorAlt context locals coreLocals expectedCore motive loweredMotive dataName constructor indexBindersInfo indexModes paramVisibilities loweredParams binders resultArguments depVars abstractTarget branch refinedWheres refinedBody

        constructorAlternative context locals coreLocals expectedCore motive loweredMotive dataName info effectiveParamCount indexBindersInfo indexModes parameterArguments loweredParams maybeIndexSources targetName depVars abstractTarget branch = case branch of
            CaseBranch (PatCon constructor patterns) [GuardedRhs [] body] wheres
                | Just maybeVars <- mapM patternBinder (explicitPatterns patterns) -> do
                    unless (constructor `elem` map fst (dataConstructors info) && [dataName] == owners constructor) (Left (CaseConstructorMismatch dataName constructor))
                    let hiddenNames = hiddenPatternNames patterns
                        explicitTaken0 = Set.fromList (contextLocals context ++ locals ++ hiddenNames ++ [v | Just v <- maybeVars] ++ [s | Just s <- maybeIndexSources])
                        (variables, _) =
                            foldr
                                ( \mv (acc, taken) -> case mv of
                                    Just v -> (v : acc, taken)
                                    Nothing ->
                                        let fresh = freshLocalIdentifier (Identifier "_pat") taken
                                         in (fresh : acc, Set.insert fresh taken)
                                )
                                ([], explicitTaken0)
                                (reverse maybeVars)
                        variablesOrdered = reverse variables
                    case [source | Just source <- maybeIndexSources, source `elem` variablesOrdered] of
                        source : _ -> Left (ShadowedCaseIndex source)
                        [] -> Right ()
                    constructorType <- maybe (Left (CaseConstructorMismatch dataName constructor)) Right (Map.lookup constructor (contextTypes context))
                    (paramVisibilities, remaining) <- maybe (Left (UnsupportedConstructorBinders constructor)) Right (peelLeadingParameters parameterArguments constructorType)
                    let localType = maybe (AST.Variable dataName) id (lookup constructor (dataConstructors info))
                        usedParameters = snd (foldr (\parameter@(_, name, domain) (needed, found) -> if Set.member name needed then (Set.union needed (freeVariables domain), parameter : found) else (needed, found)) (freeVariables localType, []) (dataParams info))
                        reserved = foldl (\taken (_, name, _) -> Set.insert (freshLocalIdentifier name taken) taken) (Set.fromList (contextLocals context ++ locals ++ hiddenNames ++ variablesOrdered)) usedParameters
                    (binders, result) <- replayBinders context constructor reserved hiddenNames variablesOrdered remaining
                    let (_, resultArguments) = applicationSpine result
                        refinements = [(source, refinement) | (Just source, refinement) <- zip maybeIndexSources (drop effectiveParamCount resultArguments)]
                        conWithParams = foldl (\fn (vis, arg) -> AST.Application vis fn arg) (AST.Variable constructor) (zip paramVisibilities parameterArguments)
                        reconstructed = foldl (\fn (vis, fname, _) -> AST.Application vis fn (AST.Variable fname)) conWithParams binders
                        substTarget =
                            if (isJust motive || abstractTarget) && targetName `notElem` variablesOrdered && targetName `notElem` map fst refinements
                                then substitute targetName reconstructed
                                else id
                        applyRefs = (\e -> foldl (\acc (source, refinement) -> substitute source refinement acc) e refinements) . substTarget
                        refinedBody = applyRefs body
                        refinedWheres = map (substWhereStmt applyRefs) wheres
                    buildConstructorAlt context locals coreLocals expectedCore motive loweredMotive dataName constructor indexBindersInfo indexModes paramVisibilities loweredParams binders resultArguments depVars abstractTarget branch refinedWheres refinedBody
            _ -> Left (UnsupportedCaseBranch branch)

        -- | extract explicit convoy binder domains from a normalized function type.
        peelConvoy 0 ty = Right (Just ([], ty))
        peelConvoy n ty = do
            normalized <- whnfChecked coreEnv ty
            case normalized of
                Just (Core.Pi Explicit dom cod) -> do
                    rest <- peelConvoy (n - 1) cod
                    pure $ case rest of
                        Just (doms, finalTy) -> Just (dom : doms, finalTy)
                        Nothing -> Nothing
                _ -> Right Nothing

        buildConstructorAlt context locals coreLocals expectedCore motive loweredMotive dataName constructor indexBindersInfo indexModes paramVisibilities loweredParams binders resultArguments depVars abstractTarget branch wheres body = do
            (bodyContext, bodyLocals, bodyCoreLocals) <- foldM_extendBinders context locals coreLocals binders
            let fieldCount = length binders
                indexVisibilities = [v | (v, _, _) <- indexBindersInfo]
                surfaceIndices = drop (length loweredParams) resultArguments
            coreIndicesMaybe <-
                if length surfaceIndices == length indexModes
                    then case zipWithM (\m idxExpr -> go m bodyContext bodyLocals bodyCoreLocals Nothing idxExpr) indexModes surfaceIndices of
                        Left CoreLevelComparisonExhausted -> Left CoreLevelComparisonExhausted
                        Left _ -> Right Nothing
                        Right coreIndices -> Right (Just coreIndices)
                    else Right Nothing
            let constructorValue =
                    Core.applyMany
                        (Core.applyMany (Core.Global (Core.ConstructorRef dataName constructor)) [(vis, Core.shift fieldCount 0 p) | (vis, (_, p)) <- zip paramVisibilities loweredParams])
                        [(vis, Core.Bound (fieldCount - 1 - pos)) | (pos, (vis, _, _)) <- zip [0 ..] binders]
                fallbackExpected = case (motive, expectedCore) of
                    (Nothing, Just expCore) -> Just (Core.shift fieldCount 0 expCore)
                    _ -> Nothing
            branchExpected <-
                if abstractTarget
                    then case coreIndicesMaybe of
                        Just coreIndices ->
                            whnfChecked coreEnv (Core.applyMany (Core.shift fieldCount 0 loweredMotive) (zip indexVisibilities coreIndices ++ [(Explicit, constructorValue)]))
                        Nothing -> Right fallbackExpected
                    else Right fallbackExpected
            let fieldNames = [fname | (_, fname, _) <- binders]
            loweredBody <-
                if null depVars
                    then lowerBranchBodyWithWheres branch wheres body bodyContext bodyLocals bodyCoreLocals branchExpected
                    else do
                        peeled <- peelConvoy (length depVars) (fromMaybe Core.typeSort branchExpected)
                        case peeled of
                            Just (convoyDomains, finalExpected) -> do
                                mapM_ ensureSurface convoyDomains
                                let extendConvoy (bCtx, bLocals, bCoreLocals) ((_, depName, _), dom) =
                                        let taken = Set.union (Set.fromList (contextLocals bCtx ++ bLocals)) (Map.keysSet (contextTypes bCtx))
                                            surfaceDom = coreToSurface taken bLocals dom
                                            binderName =
                                                if depName `elem` fieldNames
                                                    then freshLocalIdentifier (Identifier "_convoy") (Set.fromList (contextLocals bCtx ++ bLocals))
                                                    else depName
                                         in (extendContextType binderName surfaceDom bCtx, binderName : bLocals, Just dom : bCoreLocals)
                                    (finalCtx, finalLocals, finalCoreLocals) = foldl extendConvoy (bodyContext, bodyLocals, bodyCoreLocals) (zip depVars convoyDomains)
                                innerBody <- lowerBranchBodyWithWheres branch wheres body finalCtx finalLocals finalCoreLocals (Just finalExpected)
                                pure (foldr (\dom acc -> Core.Lambda Explicit dom acc) innerBody convoyDomains)
                            Nothing -> lowerBranchBodyWithWheres branch wheres body bodyContext bodyLocals bodyCoreLocals branchExpected
            pure (Core.ConstructorAlt (Core.ConstructorRef dataName constructor) fieldCount loweredBody)

        foldM_extendBinders context locals coreLocals [] = Right (context, locals, coreLocals)
        foldM_extendBinders context locals coreLocals ((_, name, domain) : rest) = do
            coreDomain <- case typeTerm context locals coreLocals domain of
                Left CoreLevelComparisonExhausted -> Left CoreLevelComparisonExhausted
                Left _ -> Right Nothing
                Right lowered -> Right (Just lowered)
            let context' = extendContextType name domain context
            foldM_extendBinders context' (name : locals) (coreDomain : coreLocals) rest

        -- the local definitions of a branch in the order of their use, and then its body.
        lowerBranchBodyWithWheres branch statements body context locals coreLocals branchExpected =
            maybe (Left (UnsupportedCaseBranch branch)) (\groups -> lowerLocalGroups branch groups body context locals coreLocals branchExpected) (definitionGroups statements)

        lowerLocalGroups _ [] body context locals coreLocals branchExpected =
            go ValueMode context locals coreLocals branchExpected body
        lowerLocalGroups branch (AcyclicSCC (name, maybeAnn, val) : rest) body context locals coreLocals branchExpected = do
            (coreAnn, coreVal, surfaceAnn) <- case maybeAnn of
                Just ann -> do
                    cAnn <- typeTerm context locals coreLocals ann
                    cVal <- go ValueMode context locals coreLocals (Just cAnn) val
                    pure (cAnn, cVal, ann)
                Nothing -> do
                    cVal <- go ValueMode context locals coreLocals Nothing val
                    inferred <- inferCoreChecked coreEnv coreLocals cVal
                    case inferred of
                        Just cAnn -> do
                            ensureSurface cAnn
                            let taken = Set.union (Set.fromList (contextLocals context ++ locals)) (Map.keysSet (contextTypes context))
                            pure (cAnn, cVal, coreToSurface taken locals cAnn)
                        Nothing -> Left (MissingLetType name)
            let context' = extendContextDefinition name surfaceAnn val context
                branchExpected' = fmap (Core.shift 1 0) branchExpected
            Core.Let coreAnn coreVal <$> lowerLocalGroups branch rest body context' (name : locals) (Just coreAnn : coreLocals) branchExpected'
        lowerLocalGroups branch (CyclicSCC members : rest) body context locals coreLocals branchExpected = do
            let names = [name | (name, _, _) <- members]
                count = length names
                refused = Left (UnsupportedCaseBranch branch)
            annotations <- traverse (\(_, annotation, _) -> maybe refused Right annotation) members
            when (any (not . Set.disjoint (Set.fromList names) . freeVariables) annotations) refused
            types <- traverse (typeTerm context locals coreLocals) annotations
            let inner = foldl (\scope (name, annotation) -> extendContextType name annotation scope) context (zip names annotations)
                innerLocals = reverse names ++ locals
                innerCoreLocals = reverse [Just (Core.shift place 0 memberType) | (place, memberType) <- zip [0 ..] types] ++ coreLocals
            bodies <- sequence [go ValueMode inner innerLocals innerCoreLocals (Just (Core.shift count 0 memberType)) value | ((_, _, value), memberType) <- zip members types]
            (captured, group) <- maybe refused Right (localGroup coreLocals (zip types bodies))
            globals <- case lifting of
                Nothing -> refused
                Just lifted -> maybe (Left (UnliftedLocals names group)) Right (lookup group lifted)
            let defined = extendContextMutualDefinitions [(False, name, annotation, value) | ((name, _, value), annotation) <- zip members annotations] context
            replaceMembers (groupAt globals captured) <$> lowerLocalGroups branch rest body defined innerLocals innerCoreLocals (fmap (Core.shift count 0) branchExpected)

        -- the checker names the hidden fields in the pattern. a pattern without those names was not checked
        -- yet, and its body cannot mention such a field.
        replayBinders context constructor taken hiddenNames variables expression = case (weakHeadNormalType context expression, variables) of
            (AST.Pi visibility binder domain codomain, _)
                | visibility /= Explicit ->
                    let (name, laterHidden) = fromMaybe (freshLocalIdentifier binder taken, []) (List.uncons hiddenNames)
                     in prepend (visibility, name, domain) <$> replayBinders context constructor (Set.insert name taken) laterHidden variables (substitute binder (AST.Variable name) codomain)
            (AST.Pi _ binder domain codomain, name : rest) ->
                prepend (Explicit, name, domain) <$> replayBinders context constructor taken hiddenNames rest (substitute binder (AST.Variable name) codomain)
            (AST.Pi{}, []) -> Left (UnsupportedConstructorBinders constructor)
            (_, _ : _) -> Left (UnsupportedConstructorBinders constructor)
            (result, []) -> Right ([], result)

        replayAllBinders context taken expression = case weakHeadNormalType context expression of
            AST.Pi visibility binder domain codomain ->
                let baseName = if binder == AST.Identifier "_" then Identifier "_f" else binder
                    name = freshLocalIdentifier baseName taken
                 in prepend (visibility, name, domain) <$> replayAllBinders context (Set.insert name taken) (substitute binder (AST.Variable name) codomain)
            result -> Right ([], result)

        prepend binder (binders, result) = (binder : binders, result)

        indexVariables bound = go' Set.empty
          where
            go' _ [] = Right []
            go' seen (argument : rest) = case stripLocations argument of
                AST.Variable name
                    | Set.member name bound && Set.notMember name seen -> (name :) <$> go' (Set.insert name seen) rest
                _ -> Left (UnsupportedCaseIndex argument)

        optionalIndexVariables bound = go' Set.empty
          where
            go' _ [] = []
            go' seen (argument : rest) = case stripLocations argument of
                AST.Variable name
                    | Set.member name bound && Set.notMember name seen -> Just name : go' (Set.insert name seen) rest
                _ -> Nothing : go' seen rest

        indexDomains paramBinders indexBindersInfo parameterArguments indexValues =
            let parameters = zip [name | (_, name, _) <- paramBinders] parameterArguments
                indices = zip [binder | (_, binder, _) <- indexBindersInfo] indexValues
             in [substituteAll (Map.delete (AST.Identifier "_") (Map.fromList (parameters ++ take position indices))) domain | (position, (_, _, domain)) <- zip [0 ..] indexBindersInfo]

        literalAlternative context locals coreLocals expectedCore loweredMotive motive target branch = case branch of
            CaseBranch (PatLit literal) [GuardedRhs [] body] wheres -> do
                branchExpected <-
                    if isJust motive || isJust expectedCore
                        then whnfChecked coreEnv (Core.Application Explicit loweredMotive (Core.Literal literal))
                        else pure Nothing
                Core.LiteralAlt literal <$> lowerBranchBodyWithWheres branch wheres body context locals coreLocals branchExpected
            CaseBranch PatWild [GuardedRhs [] body] wheres -> do
                branchExpected <- defaultBranchExpected context locals coreLocals expectedCore loweredMotive motive target
                Core.DefaultAlt <$> lowerBranchBodyWithWheres branch wheres body context locals coreLocals branchExpected
            CaseBranch (PatVar name) [GuardedRhs [] body] wheres -> do
                branchExpected <- defaultBranchExpected context locals coreLocals expectedCore loweredMotive motive target
                let body' = substitute name target body
                    wheres' = map (substWhereStmt (substitute name target)) wheres
                Core.DefaultAlt <$> lowerBranchBodyWithWheres branch wheres' body' context locals coreLocals branchExpected
            CaseBranch (PatAs name PatWild) [GuardedRhs [] body] wheres -> do
                branchExpected <- defaultBranchExpected context locals coreLocals expectedCore loweredMotive motive target
                let body' = substitute name target body
                    wheres' = map (substWhereStmt (substitute name target)) wheres
                Core.DefaultAlt <$> lowerBranchBodyWithWheres branch wheres' body' context locals coreLocals branchExpected
            CaseBranch (PatAs name (PatLit literal)) [GuardedRhs [] body] wheres -> do
                branchExpected <-
                    if isJust motive || isJust expectedCore
                        then whnfChecked coreEnv (Core.Application Explicit loweredMotive (Core.Literal literal))
                        else pure Nothing
                let body' = substitute name (AST.Literal literal) body
                    wheres' = map (substWhereStmt (substitute name (AST.Literal literal))) wheres
                Core.LiteralAlt literal <$> lowerBranchBodyWithWheres branch wheres' body' context locals coreLocals branchExpected
            _ -> Left (UnsupportedCaseBranch branch)

        -- | normalize the expected type for a default branch, propagating level limit exhaustion.
        defaultBranchExpected context locals coreLocals expectedCore loweredMotive motive target =
            if isJust motive || isJust expectedCore
                then case go ValueMode context locals coreLocals Nothing target of
                    Left CoreLevelComparisonExhausted -> Left CoreLevelComparisonExhausted
                    Left _ -> Right Nothing
                    Right scrutTerm -> whnfChecked coreEnv (Core.Application Explicit loweredMotive scrutTerm)
                else Right Nothing

        owners constructor = [owner | (owner, info) <- Map.toList declared, constructor `elem` map fst (dataConstructors info)]

    go mode0 context0 locals0 coreLocals0 expectedCore0 expression0

{- | tells whether a branch asks for one constructor or literal at most and always gives a result then.
any other match is compiled into matches of this form first. a match that no branch may fit has a hole
in that place, which the core does not read.
-}
isFlatBranch :: CaseBranch -> Bool
isFlatBranch branch = case branch of
    CaseBranch pattern [GuardedRhs [] _] _ -> case pattern of
        PatCon (Identifier "Refl") _ -> True
        PatCon _ fields -> all isFlatField fields
        PatLit _ -> True
        PatAs _ (PatLit _) -> True
        _ -> isJust (defaultPatternBinder pattern)
    _ -> False
  where
    isFlatField field = case field of
        PatHidden _ -> True
        _ -> isJust (patternBinder field)

{- | the alternatives of a match that also takes proofs of equations, one for each constructor.
a written branch first makes a match on every proof. a constructor without a branch takes the one that
fits every value, whose variable stands for the given target, and one without either is impossible: its
last proof is matched without a branch. a constructor is given with the visibility of its fields, and every
field gets a name from the given ones, because the equations mention the fields.
-}
alternativesWithProofs :: [Identifier] -> Expression -> [(Identifier, [Visibility])] -> [Identifier] -> [CaseBranch] -> [CaseBranch]
alternativesWithProofs proofs target constructors names branches = map alternative constructors
  where
    alternative (constructor, fields) = case ([(patterns, branch) | branch@(CaseBranch (PatCon name patterns) _ _) <- branches, name == constructor], [(name, branch) | branch <- branches, Just name <- [defaultPatternBinder (branchPattern branch)]]) of
        ((patterns, branch) : _, _) -> CaseBranch (PatCon constructor (nameFields names fields patterns)) (lastMatch [branch{branchPattern = reflexivity}]) []
        ([], (name, branch) : _) -> CaseBranch (PatCon constructor (nameFields names fields [])) (lastMatch [renamed name branch{branchPattern = reflexivity}]) []
        ([], []) -> CaseBranch (PatCon constructor (nameFields names fields [])) (lastMatch []) []
    reflexivity = PatCon (Identifier "Refl") []
    renamed name branch = maybe branch (\variable -> substituteBranch variable target branch) name
    lastMatch lastBranches =
        [GuardedRhs [] (foldr (\proof -> AST.Lambda Explicit proof Nothing) (foldr (reflexivityMatch . AST.Variable) (AST.Case (AST.Variable (last proofs)) Nothing lastBranches) (init proofs)) proofs)]

{- | the patterns of the fields of a constructor where every field has a name.
a field keeps the name that the written patterns give it, and any other field takes the next given name.
-}
nameFields :: [Identifier] -> [Visibility] -> [Pattern] -> [Pattern]
nameFields names fields patterns = snd (List.mapAccumL nameField (hiddenPatternNames patterns, explicitPatterns patterns) (zip names fields))
  where
    nameField (hidden, explicit) (fresh, visibility) = case (visibility, hidden, explicit) of
        (Explicit, _, pattern : rest) -> ((hidden, rest), if pattern == PatWild then PatVar fresh else pattern)
        (Explicit, _, []) -> ((hidden, []), PatVar fresh)
        (_, name : rest, _) -> ((rest, explicit), PatHidden name)
        (_, [], _) -> (([], explicit), PatHidden fresh)

-- | weak-head normalize a core term while propagating level comparison exhaustion.
whnfChecked :: GlobalEnv -> Term -> Either LowerError (Maybe Term)
whnfChecked env term = case Core.weakHeadNormalize env term of
    Left LevelComparisonExhausted -> Left CoreLevelComparisonExhausted
    Left _ -> Right Nothing
    Right normalized -> Right (Just normalized)

-- | weak-head normalize a core term, keeping it on ordinary failures and propagating level limits.
whnfOrKeep :: GlobalEnv -> Term -> Either LowerError Term
whnfOrKeep env term = fromMaybe term <$> whnfChecked env term

-- | weak-head normalize an optional expected core term, propagating level limits.
whnfExpected :: GlobalEnv -> Maybe Term -> Either LowerError (Maybe Term)
whnfExpected env = maybe (Right Nothing) (whnfChecked env)

{- | the type of an equation with both of its ends in weak head normal form, and any other type as it is.
the ends decide how a match on the equation is read, and the source form of a stuck match does not tell
which of its variables are hidden, so they are reduced before they become source terms.
-}
withReducedEnds :: GlobalEnv -> Term -> Either LowerError Term
withReducedEnds env ty = case Core.applicationSpine ty of
    (Core.Identity, [domain, left, right]) -> do
        ends <- mapM (\(visibility, end) -> (,) visibility <$> whnfOrKeep env end) [left, right]
        pure (Core.applyMany Core.Identity (domain : ends))
    _ -> Right ty

-- | the definitions that a term mentions.
coreDefRefs :: Term -> Set Identifier
coreDefRefs term = case term of
    Core.Global (Core.DefinitionRef name) -> Set.singleton name
    Core.Lambda _ dom body -> Set.union (coreDefRefs dom) (coreDefRefs body)
    Core.Application _ fn arg -> Set.union (coreDefRefs fn) (coreDefRefs arg)
    Core.Pi _ dom cod -> Set.union (coreDefRefs dom) (coreDefRefs cod)
    Core.Let ann val body -> Set.unions [coreDefRefs ann, coreDefRefs val, coreDefRefs body]
    Core.Case scrut motive alts ->
        Set.unions (coreDefRefs scrut : coreDefRefs motive : map (coreDefRefs . Core.alternativeBody) alts)
    Core.ByRun body -> coreDefRefs body
    _ -> Set.empty

remapFreeBounds :: (Int -> Int) -> Term -> Term
remapFreeBounds f = go 0
  where
    go d term = case term of
        Core.Bound i
            | i >= d -> Core.Bound (d + f (i - d))
            | otherwise -> term
        Core.Lambda vis dom body -> Core.Lambda vis (go d dom) (go (d + 1) body)
        Core.Application vis fn arg -> Core.Application vis (go d fn) (go d arg)
        Core.Pi vis dom cod -> Core.Pi vis (go d dom) (go (d + 1) cod)
        Core.Let ann val body -> Core.Let (go d ann) (go d val) (go (d + 1) body)
        Core.Case scrut motive alts ->
            Core.Case
                (go d scrut)
                (go d motive)
                [Core.withAlternativeBody alt (go (d + Core.alternativeBinders alt) (Core.alternativeBody alt)) | alt <- alts]
        Core.ByRun body -> Core.ByRun (go d body)
        _ -> term

{- | tell whether a match over an index that is not a variable needs what the index says.
the motive of such a match does not mention the index, so the core sees neither that a constructor is
impossible nor what a pattern says of the variables of the index. a failure of that match says that
this lowering cannot express it. the elimination rule for propositions does not depend on the motive,
so that failure is left for the core to report. the question needs the declarations of the program, so
it is asked only where the environment has them. a level comparison that is too large to decide is an error.
-}
needsIndexEquationChecked :: GlobalEnv -> [Maybe Term] -> Term -> Either LowerError Bool
needsIndexEquationChecked env maybeLocals built = case sequence maybeLocals of
    Nothing -> Right True
    Just locals -> case Core.infer env locals built of
        Right _ -> Right False
        Left LevelComparisonExhausted -> Left CoreLevelComparisonExhausted
        Left (PropEliminationForbidden _) -> Right False
        Left _ -> Right True

{- | the total definitions of a local block, those that a definition uses before it, and those that use each other together.
there are none when the block has another statement, such as a partial definition.
-}
definitionGroups :: [Statement] -> Maybe [SCC (Identifier, Maybe Expression, Expression)]
definitionGroups statements = stronglyConnComp <$> traverse node statements
  where
    node statement = case statement of
        AST.Definition False name annotation value -> Just ((name, annotation, value), name, Set.toList (freeVariables value <> maybe Set.empty freeVariables annotation))
        _ -> Nothing

-- | infer the type of a lowered core term when all local types are known, propagating level limits.
inferCoreChecked :: GlobalEnv -> [Maybe Term] -> Term -> Either LowerError (Maybe Term)
inferCoreChecked env maybeLocals term = case sequence maybeLocals of
    Nothing -> Right Nothing
    Just locals -> case Core.infer env locals term of
        Left LevelComparisonExhausted -> Left CoreLevelComparisonExhausted
        Left _ -> Right Nothing
        Right inferred -> Right (Just inferred)

-- | instantiate leading pi binders of a core type with lowered arguments.
instantiateCorePis :: GlobalEnv -> [Term] -> Term -> Either LowerError Term
instantiateCorePis _ [] term = Right term
instantiateCorePis env (arg : rest) term = do
    normalized <- whnfOrKeep env term
    case normalized of
        Core.Pi _ _ cod -> instantiateCorePis env rest (Core.substituteTop arg cod)
        other -> Right other

-- | peel a fixed number of leading pi binders from a core type.
peelCorePis :: GlobalEnv -> Int -> Term -> Either LowerError ([(Visibility, Term)], Term)
peelCorePis _ 0 term = Right ([], term)
peelCorePis env n term = do
    normalized <- whnfOrKeep env term
    case normalized of
        Core.Pi vis dom cod -> do
            (rest, res) <- peelCorePis env (n - 1) cod
            pure ((vis, dom) : rest, res)
        other -> Right ([], other)

{- | apply a substitution function to the annotation and body of a local definition.
other statements are returned unchanged.
-}
substWhereStmt :: (Expression -> Expression) -> Statement -> Statement
substWhereStmt f stmt = case stmt of
    AST.Definition isP name mTy val -> AST.Definition isP name (fmap f mTy) (f val)
    _ -> stmt

-- | reject levels that source syntax cannot represent without losing parameters.
ensureSurface :: Term -> Either LowerError ()
ensureSurface term = case term of
    Core.Sort level -> case surfaceRank level of
        Nothing -> Left (UnsupportedCoreSort level)
        Just _ -> Right ()
    Core.Lambda _ domain body -> ensureSurface domain >> ensureSurface body
    Core.Pi _ domain body -> ensureSurface domain >> ensureSurface body
    Core.Application _ function argument -> ensureSurface function >> ensureSurface argument
    Core.Let annotation value body -> ensureSurface annotation >> ensureSurface value >> ensureSurface body
    Core.Case scrutinee motive alternatives -> ensureSurface scrutinee >> ensureSurface motive >> mapM_ (ensureSurface . Core.alternativeBody) alternatives
    Core.ByRun body -> ensureSurface body
    _ -> Right ()

-- | convert a closed level into a source rank when it fits its integer type.
surfaceRank :: Level -> Maybe Int
surfaceRank level = do
    if Set.null (levelParameters level) then Just () else Nothing
    numeral <- levelNumeral level
    if numeral <= toInteger (maxBound :: Int) then Just (fromInteger numeral) else Nothing

{- | convert checked core back to source-shaped expressions for lowering helpers.
prop has no surface form in this slice, so it becomes a named hole and cannot
be mistaken for a numeric universe.
-}
coreToSurface :: Set Identifier -> [Identifier] -> Term -> Expression
coreToSurface taken0 locals0 = go (Set.union taken0 (Set.fromList disambiguated)) disambiguated
  where
    disambiguated = disambiguate Set.empty (Set.union taken0 (Set.fromList locals0)) locals0
    disambiguate _ _ [] = []
    disambiguate seen avoid (name : rest)
        | Set.member name seen =
            let fresh = freshLocalIdentifier name avoid
             in fresh : disambiguate (Set.insert fresh seen) (Set.insert fresh avoid) rest
        | otherwise = name : disambiguate (Set.insert name seen) avoid rest
    go taken locals term = case term of
        Core.Bound i
            | i >= 0, i < length locals -> AST.Variable (locals !! i)
            | otherwise -> AST.Variable (Identifier ("_b" <> Text.pack (show i)))
        Core.Global (Core.DefinitionRef name) -> AST.Variable name
        Core.Global (Core.DataRef name) -> AST.Variable name
        Core.Global (Core.ConstructorRef _ name) -> AST.Variable name
        Core.Sort level -> case surfaceRank level of
            Just 0 -> AST.Hole (Just (Identifier "Prop"))
            Just rank -> AST.Universe (UFixed rank)
            Nothing -> AST.Hole (Just (Identifier "UnrepresentableLevel"))
        Core.Lambda vis dom body ->
            let v = freshLocalIdentifier (Identifier "_x") taken
             in AST.Lambda vis v (Just (go taken locals dom)) (go (Set.insert v taken) (v : locals) body)
        Core.Application vis fn arg ->
            AST.Application vis (go taken locals fn) (go taken locals arg)
        Core.Pi vis dom cod ->
            let v = freshLocalIdentifier (Identifier "_x") taken
             in AST.Pi vis v (go taken locals dom) (go (Set.insert v taken) (v : locals) cod)
        Core.Let ann val body ->
            let v = freshLocalIdentifier (Identifier "_x") taken
             in AST.Let v (Just (go taken locals ann)) (go taken locals val) (go (Set.insert v taken) (v : locals) body)
        Core.Literal lit -> AST.Literal lit
        Core.PrimitiveType pt -> AST.PrimType pt
        Core.PrimitiveOp op -> AST.PrimOp op
        Core.Identity -> AST.Identity
        Core.Reflexivity -> AST.Reflexivity
        Core.J -> AST.J
        Core.Quotient constant -> AST.Quotient constant
        Core.Axiom constant -> AST.Axiom constant
        Core.Access constant -> AST.Access constant
        Core.Void -> AST.VoidType
        Core.Abort -> AST.Abort
        Core.ByRun body -> AST.ByRun (go taken locals body)
        Core.Case scrut _ alts ->
            AST.Case (go taken locals scrut) Nothing (map (altToSurface taken locals) alts)
    altToSurface taken locals alt = case alt of
        Core.ConstructorAlt (Core.ConstructorRef _ con) count body ->
            let (vs, taken') = allocFresh count taken []
             in CaseBranch (PatCon con (map PatVar vs)) [GuardedRhs [] (go taken' (reverse vs ++ locals) body)] []
        Core.ConstructorAlt _ count body ->
            let (vs, taken') = allocFresh count taken []
             in CaseBranch (PatCon (Identifier "_") (map PatVar vs)) [GuardedRhs [] (go taken' (reverse vs ++ locals) body)] []
        Core.LiteralAlt lit body ->
            CaseBranch (PatLit lit) [GuardedRhs [] (go taken locals body)] []
        Core.DefaultAlt body ->
            CaseBranch PatWild [GuardedRhs [] (go taken locals body)] []
        Core.ReflAlt body ->
            CaseBranch (PatCon (Identifier "Refl") []) [GuardedRhs [] (go taken locals body)] []
    allocFresh 0 taken acc = (reverse acc, taken)
    allocFresh n taken acc =
        let v = freshLocalIdentifier (Identifier "_p") taken
         in allocFresh (n - 1) (Set.insert v taken) (v : acc)

stripLocations :: Expression -> Expression
stripLocations expression = case expression of
    AST.Located _ inner -> stripLocations inner
    _ -> expression

{- | tell whether the type of a term is only known from its place: a match without a written type, also below a
definition or in a function that is applied where it is written.
-}
needsResultType :: Expression -> Bool
needsResultType expression = case visibleSpine expression of
    (AST.Case _ Nothing _, []) -> True
    (AST.Let _ _ _ body, []) -> needsResultType body
    (function@AST.Lambda{}, arguments@(_ : _)) -> maybe False needsResultType (bodyAfter (length arguments) function)
    _ -> False
  where
    bodyAfter count function = case stripLocations function of
        body | count == 0 -> Just body
        AST.Lambda _ _ _ body -> bodyAfter (count - 1) body
        _ -> Nothing

visibleSpine :: Expression -> (Expression, [(Visibility, Expression)])
visibleSpine expression = case stripLocations expression of
    AST.Application visibility function argument -> let (headTerm, arguments) = visibleSpine function in (headTerm, arguments ++ [(visibility, argument)])
    other -> (other, [])

applicationSpine :: Expression -> (Expression, [Expression])
applicationSpine expression = case stripLocations expression of
    AST.Application _ function argument -> let (headTerm, arguments) = applicationSpine function in (headTerm, arguments ++ [argument])
    other -> (other, [])

patternBinder :: Pattern -> Maybe (Maybe Identifier)
patternBinder pattern = case pattern of
    PatVar name -> Just (Just name)
    PatWild -> Just Nothing
    _ -> Nothing

peelLeadingParameters :: [Expression] -> Expression -> Maybe ([Visibility], Expression)
peelLeadingParameters [] expression = Just ([], expression)
peelLeadingParameters (argument : rest) expression = case stripLocations expression of
    AST.Pi visibility binder _ codomain -> do
        (visibilities, remaining) <- peelLeadingParameters rest (substitute binder argument codomain)
        pure (visibility : visibilities, remaining)
    _ -> Nothing
