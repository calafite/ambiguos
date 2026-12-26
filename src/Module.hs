{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-14
-- modified: 2026-12-26

module Module (
    ModuleError (..),
    loadModule,
    loadModuleWithContext,
    loadModuleWithGoals,
    parseModuleWithImports,
) where

import AST (Clause (..), Expression (..), Identifier (..), ImportSpec (..), RecordField (..), RecordInfo (..), Statement (..), Visibility (..))
import Control.Monad (filterM, foldM)
import Core.Gate (verifyModuleContext)
import qualified Data.List as List
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import Evaluation (Environment, Neutral (..), Value (..))
import Evaluation.Value (environmentEntries, environmentFromList, environmentLookup, environmentUnion, insertVar)
import Parser (FixityEnv, ParseError, defaultFixityEnv, parseImportsWith, parseProgramWith)
import StandardPrelude (isStandardPrelude)
import Substitution (alphaEquivalent, freshIdentifier)
import System.Directory (canonicalizePath, doesFileExist)
import System.FilePath (takeDirectory, takeExtension, (<.>), (</>))
import TypeChecker (Context (..), DataInfo (..), Goal, TypeDiagnostic, checkStatements, emptyContext, freshContext, instancesOverlap)
import TypeChecker.Primitives (numericOperators)

data ModuleError
    = ModuleNotFound [FilePath]
    | CircularImport [FilePath]
    | ModuleParseError FilePath ParseError
    | ModuleTypeError FilePath TypeDiagnostic
    | ModuleSignatureWithoutDefinition FilePath Identifier
    | ModuleUnsolvedGoals FilePath [Goal]
    | ModuleNameConflict FilePath Text
    | ModuleCoreValidationError FilePath Text
    deriving (Eq, Show)

data GlobalBindingId
    = BootstrapBindingId Int
    | InitialBindingId Int
    | ModuleBindingId FilePath Int
    deriving (Eq, Ord, Show)

data ModuleScope = ModuleScope
    { scopeContext :: Context
    , scopeBindings :: Map.Map Identifier GlobalBindingId
    }

type ModuleCache = Map.Map FilePath ModuleScope

type ImportState = (Either ModuleError (ModuleScope, [Goal]), ModuleCache)

-- | loads a module with the shared bootstrap context and returns its context.
loadModule :: FilePath -> IO (Either ModuleError Context)
loadModule = loadModuleWithContext emptyContext

-- | loads a module using the supplied context and discards unresolved goals.
loadModuleWithContext :: Context -> FilePath -> IO (Either ModuleError Context)
loadModuleWithContext initialCtx entry = do
    result <- loadModuleWithGoals initialCtx entry
    pure $ case result of
        Right (ctx, []) -> Right ctx
        Right (_, goals) -> Left (ModuleUnsolvedGoals entry goals)
        Left err -> Left err

-- | loads a module and preserves its unresolved goals for callers.
loadModuleWithGoals :: Context -> FilePath -> IO (Either ModuleError (Context, [Goal]))
loadModuleWithGoals initialCtx entry = do
    result <- fst <$> loadFile (scopeForContext initialCtx) (searchPathsFor entry) [] Map.empty entry
    pure (fmap (\(scope, goals) -> (scopeContext scope, goals)) result)

{- | parses a module with the operator fixities its imports bring into scope.
imports are loaded and typechecked, but the module itself is not. returns
the effective fixities and parsed statements.
-}
parseModuleWithImports :: FilePath -> IO (Either ModuleError (FixityEnv, [Statement]))
parseModuleWithImports entry = do
    let searchPaths = searchPathsFor entry
    pathResult <- resolve searchPaths entry
    case pathResult of
        Nothing -> pure (Left (ModuleNotFound [entry]))
        Just path -> do
            content <- TextIO.readFile path
            (result, _) <- prepareModule searchPaths [path] Map.empty (scopeForContext emptyContext) path content
            pure (fmap (\(scope, _, statements) -> (contextFixities (scopeContext scope), statements)) result)

-- | builds the search directories for a requested entry path.
searchPathsFor :: FilePath -> [FilePath]
searchPathsFor entry = List.nub (takeDirectory entry : ["."])

-- | resolves, caches, and checks one module over the given scope, while tracking import identities.
loadFile :: ModuleScope -> [FilePath] -> [FilePath] -> ModuleCache -> FilePath -> IO ImportState
loadFile initialCtx searchPaths stack cache requested = do
    pathResult <- resolve searchPaths requested
    case pathResult of
        Nothing -> pure (Left (ModuleNotFound [requested]), cache)
        Just path
            | path `elem` stack -> pure (Left (CircularImport (reverse (path : stack))), cache)
            | Just ctx <- Map.lookup path cache -> pure (Right (ctx, []), cache)
            | otherwise -> do
                content <- TextIO.readFile path
                prepared <- prepareModule searchPaths (path : stack) cache initialCtx path content
                case prepared of
                    (Left err, c) -> pure (Left err, c)
                    (Right (base, importGoals, statements), c) ->
                        case firstOrphanSignature statements of
                            Just name -> pure (Left (ModuleSignatureWithoutDefinition path name), c)
                            Nothing ->
                                case checkStatements (withStandardOperators content (scopeContext base)) statements of
                                    Left err -> pure (Left (ModuleTypeError path err), c)
                                    Right (ctx, declaredNames, localGoals) ->
                                        let assigned = assignModuleBindings path base ctx{contextTrustedNames = contextTrustedNames (scopeContext base)} declaredNames
                                            loaded = trustStandardPrelude path content assigned
                                         in case verifyModuleContext localGoals (scopeContext assigned) of
                                                Left message -> pure (Left (ModuleCoreValidationError path message), c)
                                                Right () -> pure (Right (loaded, importGoals ++ localGoals), Map.insert path loaded c)

{- | returns the first top-level signature without a matching definition.
all declarations are scanned together, so signatures for mutually recursive
functions remain valid even when their bodies follow both signatures.
-}
firstOrphanSignature :: [Statement] -> Maybe Identifier
firstOrphanSignature statements = List.find (`Set.notMember` definedNames) signatureNames
  where
    signatureNames = [name | TypeSignature name _ <- statements]
    definedNames = Set.fromList (concatMap statementDefinitions statements)

-- | returns the name defined by a top-level value or function statement.
statementDefinitions :: Statement -> [Identifier]
statementDefinitions (Definition _ name _ _) = [name]
statementDefinitions (FunctionClause (Clause name _ _ _)) = [name]
statementDefinitions (FunctionDefinition _ name _ _) = [name]
statementDefinitions _ = []

{- | a context in which the operators of the standard prelude have their usual reading while its own text is checked.
the names are taken out again before the prelude is verified, where nothing may be trusted yet.
-}
withStandardOperators :: Text -> Context -> Context
withStandardOperators content context
    | isStandardPrelude content = context{contextTrustedNames = Set.union (contextTrustedNames context) (Set.fromList numericOperators)}
    | otherwise = context

{- | mark every name the standard prelude declares as trusted, given the path and the text of a module.

the prelude is verified in full when it is loaded, before this runs, so a
program that only imports it does not count as one that uses the
propositions it mentions. only a module with the text of the prelude is
trusted, since a file name can be taken by any library.
-}
trustStandardPrelude :: FilePath -> Text -> ModuleScope -> ModuleScope
trustStandardPrelude path content scope
    | not (isStandardPrelude content) = scope
    | otherwise = scope{scopeContext = context{contextTrustedNames = Set.union (contextTrustedNames context) owned}}
  where
    context = scopeContext scope
    owned = Map.keysSet (Map.filter ownedHere (scopeBindings scope))
    ownedHere (ModuleBindingId owner _) = owner == path
    ownedHere _ = False

-- | parses a module after loading imports and their fixities.
prepareModule ::
    [FilePath] ->
    [FilePath] ->
    ModuleCache ->
    ModuleScope ->
    FilePath ->
    Text ->
    IO (Either ModuleError (ModuleScope, [Goal], [Statement]), ModuleCache)
prepareModule searchPaths stack cache startCtx path content = do
    let leadingImports = parseImportsWith (contextFixities (scopeContext startCtx)) content
    imported <- foldM (loadImport path searchPaths stack) (Right (startCtx, []), cache) leadingImports
    case imported of
        (Left err, c) -> pure (Left err, c)
        (Right (base, _), c) ->
            case parseProgramWith (contextFixities (scopeContext base)) content of
                Left err -> pure (Left (ModuleParseError path err), c)
                Right statements -> do
                    let lateImports = drop (length leadingImports) [stmt | stmt@ImportStmt{} <- statements]
                    completed <- foldM (loadImport path searchPaths stack) imported lateImports
                    pure $ case completed of
                        (Left err, c') -> (Left err, c')
                        (Right (scope, goals), c') -> (Right (scope, goals, statements), c')

-- | adds one imported module while retaining its binding identities.
loadImport :: FilePath -> [FilePath] -> [FilePath] -> ImportState -> Statement -> IO ImportState
loadImport importerPath searchPaths stack (Right (base, accGoals), c) (ImportStmt isQualified path mSpec mAlias) = do
    (result, c') <- loadFile (scopeForContext (freshContext (scopeContext base))) searchPaths stack c (modulePath path)
    case result of
        Left err -> pure (Left err, c')
        Right (importedScope, importGoals) ->
            let modPrefix = pathModuleIdentifier path mAlias
                contribution = importContribution isQualified modPrefix mSpec importedScope
             in case mergeContexts base contribution of
                    Left conflictMsg -> pure (Left (ModuleNameConflict importerPath conflictMsg), c')
                    Right merged -> pure (Right (merged, accGoals ++ importGoals), c')
  where
    -- \| converts an import path to its file-system path.
    modulePath = foldl (</>) "" . map (Text.unpack . unIdentifier)
loadImport _ _ _ state _ = pure state

-- | chooses the visible prefix for qualified entities in an import.
pathModuleIdentifier :: [Identifier] -> Maybe Identifier -> Text
pathModuleIdentifier _ (Just alias) = unIdentifier alias
pathModuleIdentifier path Nothing =
    case path of
        [] -> ""
        _ -> unIdentifier (last path)

-- | builds the importer's qualified entries and carries stable binding ids.
importContribution :: Bool -> Text -> Maybe ImportSpec -> ModuleScope -> ModuleScope
importContribution isQualified modPrefix mSpec importedScope =
    ModuleScope contributedContext contributedBindings
  where
    imported = scopeContext importedScope
    contributedContext =
        imported
            { contextTypes = withQualified (contextTypes imported) (const (`Map.lookup` contextTypes imported))
            , contextValues = withQualified (contextValues imported) (const (`Map.lookup` contextValues imported))
            , contextPartialWitnesses = withQualified (contextPartialWitnesses imported) (const (`Map.lookup` contextPartialWitnesses imported))
            , contextEnv = withQualifiedEnvironment (contextEnv imported)
            , contextRuntimeEnv = withQualifiedEnvironment (contextRuntimeEnv imported)
            , contextFixities = scopedFixities
            , contextAliases = Map.union qualifiedAliases (contextAliases imported)
            , contextHidden = Set.union (contextHidden imported) newlyHidden
            , contextTrustedNames = Set.union (contextTrustedNames imported) qualifiedTrusted
            }
    qualifiedTrusted = Set.fromList [qualified | (qualified, name) <- qualifiedNames, Set.member name (contextTrustedNames imported)]
    contributedBindings = Map.union qualifiedBindings (scopeBindings importedScope)
    exported = Set.difference (contextNames imported) (contextHidden imported)
    selected = Set.filter (importSpecAllows mSpec) exported
    unqualifiedNames
        | isQualified = Set.empty
        | otherwise = selected
    newlyHidden = Set.difference (contextNames imported) unqualifiedNames
    qualifiedNames
        | Text.null modPrefix = []
        | otherwise = [(qualify name, name) | name <- Set.toList selected]
    -- \| prefixes one source name with the current import namespace.
    qualify (Identifier name) = Identifier (modPrefix <> "." <> name)
    -- \| resolves an imported name to its canonical alias target.
    canonical name = Map.findWithDefault name name (contextAliases imported)
    qualifiedAliases = Map.fromList [(qualified, canonical name) | (qualified, name) <- qualifiedNames]
    qualifiedBindings =
        Map.fromList
            [ (qualified, bindingId)
            | (qualified, name) <- qualifiedNames
            , Just bindingId <- [Map.lookup name (scopeBindings importedScope)]
            ]
    -- \| adds qualified keys while preserving existing entries.
    withQualified :: Map.Map Identifier value -> (Identifier -> Identifier -> Maybe value) -> Map.Map Identifier value
    withQualified entries entryFor =
        Map.union entries (Map.fromList [(qualified, entry) | (qualified, name) <- qualifiedNames, Just entry <- [entryFor qualified name]])
    -- \| adds qualified value keys while retaining the original environment.
    withQualifiedEnvironment environment =
        foldl addQualified environment qualifiedNames
      where
        addQualified currentEnvironment (qualified, name) =
            case environmentLookup name currentEnvironment of
                Just value -> insertVar qualified value currentEnvironment
                Nothing
                    | Map.member name (contextTypes imported) ->
                        insertVar qualified (VNeutral (NVar (canonical name))) currentEnvironment
                    | otherwise -> currentEnvironment

    visibleFixities = Map.filterWithKey (\name _ -> Set.member name selected) (contextFixities imported)
    prefixedFixities
        | Text.null modPrefix = Map.empty
        | otherwise = Map.mapKeys qualify visibleFixities
    scopedFixities
        | isQualified && not (Text.null modPrefix) = prefixedFixities
        | otherwise = Map.union visibleFixities prefixedFixities

-- | applies selective and hiding import specifications to one name.
importSpecAllows :: Maybe ImportSpec -> Identifier -> Bool
importSpecAllows Nothing _ = True
importSpecAllows (Just (ImportSelective names)) name = name `elem` names
importSpecAllows (Just (ImportHiding names)) name = name `notElem` names

-- | collects names that identify bindings in a context.
allEntityNames :: Context -> Set.Set Identifier
allEntityNames context =
    Set.unions
        [ Map.keysSet (contextTypes context)
        , Map.keysSet (contextValues context)
        , Map.keysSet (contextPartialWitnesses context)
        , Map.keysSet (contextData context)
        , Map.keysSet (contextRecords context)
        ]

-- | seeds one loaded context with shared bootstrap and caller-supplied ids.
scopeForContext :: Context -> ModuleScope
scopeForContext context =
    ModuleScope context (Map.union aliasBindings ownedBindings)
  where
    builtins = allEntityNames emptyContext
    bootstrapBindings = Map.fromList (zip (Set.toAscList builtins) (map BootstrapBindingId [0 ..]))
    aliases = Map.keysSet (contextAliases context)
    ownedNames = Set.difference (allEntityNames context) aliases
    initialNames = Set.difference ownedNames builtins
    initialBindings = Map.fromList (zip (Set.toAscList initialNames) (map InitialBindingId [0 ..]))
    ownedBindings = Map.union bootstrapBindings initialBindings
    aliasBindings =
        Map.fromList
            [ (alias, bindingId)
            | (alias, target) <- Map.toList (contextAliases context)
            , Just bindingId <- [Map.lookup target ownedBindings]
            ]

-- | assigns fresh module-owned ids to names added by one checked source file.
assignModuleBindings :: FilePath -> ModuleScope -> Context -> [Identifier] -> ModuleScope
assignModuleBindings canonicalPath base context declaredNames =
    ModuleScope context bindingsWithAliases
  where
    priorBindings = scopeBindings base
    aliasNames = Map.keysSet (contextAliases context)
    availableNames = Set.difference (Set.difference (allEntityNames context) aliasNames) (Map.keysSet priorBindings)
    declaredLocalNames = filter (`Set.member` availableNames) (List.nub declaredNames)
    remainingNames = Set.toAscList (Set.difference availableNames (Set.fromList declaredLocalNames))
    orderedNames = declaredLocalNames ++ remainingNames
    newBindings =
        Map.fromList
            [ (name, ModuleBindingId canonicalPath slot)
            | (slot, name) <- zip [0 ..] orderedNames
            ]
    ownedBindings = Map.union priorBindings newBindings
    bindingsWithAliases =
        Map.union
            ( Map.fromList
                [ (alias, bindingId)
                | (alias, target) <- Map.toList (contextAliases context)
                , Just bindingId <- [Map.lookup target ownedBindings]
                ]
            )
            ownedBindings

-- | every name a context defines, including its imported qualified keys.
contextNames :: Context -> Set.Set Identifier
contextNames context =
    Set.unions
        [ Map.keysSet (contextTypes context)
        , Map.keysSet (contextData context)
        , Map.keysSet (contextRecords context)
        ]

-- | merges module contexts only when every overlapping name has one origin.
mergeContexts :: ModuleScope -> ModuleScope -> Either Text ModuleScope
mergeContexts a b = do
    mapM_ checkNameConflict sharedNames
    mapM_ checkAliasConflict sharedAliases
    let mergedContext =
            Context
                { contextTypes = mergeScoped contextTypes
                , contextValues = mergeScoped contextValues
                , contextPartialWitnesses = mergeScoped contextPartialWitnesses
                , contextEnv = mergeEnvironment contextEnv
                , contextRuntimeEnv = mergeEnvironment contextRuntimeEnv
                , contextLocals = contextLocals contextA ++ contextLocals contextB
                , contextData = mergeScoped contextData
                , contextFixities = Map.unions [declaredFixities, contextFixities contextA, contextFixities contextB]
                , contextRecords = mergeScoped contextRecords
                , contextInstances = Map.unionWith (\xs ys -> List.nub (xs ++ ys)) (contextInstances contextA) (contextInstances contextB)
                , contextClassDefaults = Map.union (contextClassDefaults contextA) (contextClassDefaults contextB)
                , contextClassSuperclasses = Map.union (contextClassSuperclasses contextA) (contextClassSuperclasses contextB)
                , contextAliases = Map.union (contextAliases contextA) (contextAliases contextB)
                , contextHidden = Set.difference (Set.union (contextHidden contextA) (contextHidden contextB)) (Set.union (visible contextA) (visible contextB))
                , contextRunFacts = mergeRunFactLists (contextRunFacts contextA) (contextRunFacts contextB)
                , contextEscaped = contextEscaped contextA ++ contextEscaped contextB
                , contextActiveDefinitions = Set.union (contextActiveDefinitions contextA) (contextActiveDefinitions contextB)
                , contextNextMeta = max (contextNextMeta contextA) (contextNextMeta contextB)
                , contextCoreBudget = contextCoreBudget contextA
                , contextTrustedNames = Set.union (contextTrustedNames contextA) (contextTrustedNames contextB)
                }
        mergedScope = ModuleScope mergedContext (Map.union (scopeBindings a) (scopeBindings b))
    mapM_ (checkInstanceCoherence mergedContext) sharedClasses
    pure mergedScope
  where
    contextA = scopeContext a
    contextB = scopeContext b
    sharedNames = Set.toList (Set.intersection (allEntityNames contextA) (allEntityNames contextB))
    sharedAliases = Set.toList (Set.intersection (Map.keysSet (contextAliases contextA)) (Map.keysSet (contextAliases contextB)))
    sharedClasses = Set.toList (Set.intersection (Map.keysSet (contextInstances contextA)) (Map.keysSet (contextInstances contextB)))

    -- \| rejects any name that two different declarations would share.
    checkNameConflict name
        | sameBinding && sameDefinition = Right ()
        | sameBinding = Left (inconsistentDeclarationMessage name identityA)
        | otherwise = Left (clashingDeclarationsMessage name identityA identityB)
      where
        identityA = Map.lookup name (scopeBindings a)
        identityB = Map.lookup name (scopeBindings b)
        sameBinding = case (identityA, identityB) of
            (Just leftId, Just rightId) -> leftId == rightId
            _ -> False
        sameDefinition =
            sameMaybe alphaEquivalent (Map.lookup name (contextTypes contextA)) (Map.lookup name (contextTypes contextB))
                && sameMaybe alphaEquivalent (Map.lookup name (contextValues contextA)) (Map.lookup name (contextValues contextB))
                && sameMaybe alphaEquivalent (Map.lookup name (contextPartialWitnesses contextA)) (Map.lookup name (contextPartialWitnesses contextB))
                && sameMaybe dataInfoEquivalent (Map.lookup name (contextData contextA)) (Map.lookup name (contextData contextB))
                && sameMaybe recordInfoEquivalent (Map.lookup name (contextRecords contextA)) (Map.lookup name (contextRecords contextB))
                && sameMaybe (==) (Map.lookup name (contextAliases contextA)) (Map.lookup name (contextAliases contextB))
                && sameMaybe (==) (Map.lookup name (contextClassSuperclasses contextA)) (Map.lookup name (contextClassSuperclasses contextB))
                && sameMaybe (liftListEq (\(methodA, exprA) (methodB, exprB) -> methodA == methodB && alphaEquivalent exprA exprB)) (Map.lookup name (contextClassDefaults contextA)) (Map.lookup name (contextClassDefaults contextB))

    -- \| rejects an alias reused for a different canonical binding.
    checkAliasConflict name
        | Map.lookup name (contextAliases contextA) == Map.lookup name (contextAliases contextB)
            && sameMaybe (==) (Map.lookup name (scopeBindings a)) (Map.lookup name (scopeBindings b)) =
            Right ()
        | otherwise = Left ("Conflicting imported alias '" <> unIdentifier name <> "'")

    -- \| checks whether instances from both imports overlap.
    checkInstanceCoherence merged clsName =
        let instsA = Map.findWithDefault [] clsName (contextInstances contextA)
            instsB = Map.findWithDefault [] clsName (contextInstances contextB)
         in sequence_
                [ case (Map.lookup instA (contextTypes contextA), Map.lookup instB (contextTypes contextB)) of
                    (Just tyA, Just tyB)
                        | instancesOverlap merged tyA tyB ->
                            Left ("Conflicting or overlapping instances for class '" <> unIdentifier clsName <> "'")
                    _ -> Right ()
                | instA <- instsA
                , instB <- instsB
                , instA /= instB
                ]

    -- \| compares optional entries while requiring matching presence.
    sameMaybe _ Nothing Nothing = True
    sameMaybe eq (Just x) (Just y) = eq x y
    sameMaybe _ _ _ = False

    -- \| compares lists pairwise after checking their lengths.
    liftListEq eq xs ys = length xs == length ys && and (zipWith eq xs ys)

    -- \| checks whether two data declarations have equivalent shapes.
    dataInfoEquivalent d1 d2 =
        length (dataParams d1) == length (dataParams d2)
            && map (\(visibility, _, _) -> visibility) (dataParams d1) == map (\(visibility, _, _) -> visibility) (dataParams d2)
            && length (dataIndices d1) == length (dataIndices d2)
            && map (\(visibility, _, _) -> visibility) (dataIndices d1) == map (\(visibility, _, _) -> visibility) (dataIndices d2)
            && alphaEquivalent (telescopeType (dataParams d1 ++ dataIndices d1) (dataUniverse d1)) (telescopeType (dataParams d2 ++ dataIndices d2) (dataUniverse d2))
            && length (dataConstructors d1) == length (dataConstructors d2)
            && and
                [ constructorA == constructorB && alphaEquivalent (telescopeType (dataParams d1) typeA) (telescopeType (dataParams d2) typeB)
                | ((constructorA, typeA), (constructorB, typeB)) <- zip (dataConstructors d1) (dataConstructors d2)
                ]
      where
        -- \| rebuilds a type by wrapping its binders around the result.
        telescopeType binders result = foldr (\(visibility, parameter, domain) codomain -> Pi visibility parameter domain codomain) result binders

    -- \| checks whether two record declarations have equivalent shapes.
    recordInfoEquivalent r1 r2 =
        recordName r1 == recordName r2
            && recordConName r1 == recordConName r2
            && length (recordParams r1) == length (recordParams r2)
            && map (\(visibility, _, _) -> visibility) (recordParams r1) == map (\(visibility, _, _) -> visibility) (recordParams r2)
            && map recordFieldName (recordFields r1) == map recordFieldName (recordFields r2)
            && alphaEquivalent (recordShape r1) (recordShape r2)
      where
        -- \| rebuilds a record's full type from its parameters and fields.
        recordShape record =
            foldr
                (\(visibility, parameter, domain) codomain -> Pi visibility parameter domain codomain)
                (foldr (\(RecordField fieldName fieldType) codomain -> Pi Explicit fieldName fieldType codomain) (recordUniverse record) (recordFields record))
                (recordParams record)

    -- \| combines run facts while assigning distinct diagnostic names.
    mergeRunFactLists baseFacts incomingFacts = foldl addFact baseFacts incomingFacts
      where
        -- \| adds one run fact unless an equivalent fact is already present.
        addFact accumulated (name, expression, steps)
            | any (\(existingName, existingExpression, existingSteps) -> existingName == name && existingSteps == steps && alphaEquivalent existingExpression expression) accumulated = accumulated
            | otherwise =
                let used = Set.fromList [existingName | (existingName, _, _) <- accumulated]
                    uniqueName = if Set.member name used then freshIdentifier name used else name
                 in accumulated ++ [(uniqueName, expression, steps)]

    -- \| collects names that are visible to source code.
    visible context = Set.difference (contextNames context) (contextHidden context)

    -- \| merges each context map with visible entries taking precedence.
    mergeScoped :: (Context -> Map.Map Identifier value) -> Map.Map Identifier value
    mergeScoped field =
        let (hiddenA, visibleA) = Map.partitionWithKey (\name _ -> Set.member name (contextHidden contextA)) (field contextA)
            (hiddenB, visibleB) = Map.partitionWithKey (\name _ -> Set.member name (contextHidden contextB)) (field contextB)
         in Map.unions [visibleA, visibleB, hiddenA, hiddenB]

    -- \| merges environment entries with visible names taking precedence.
    mergeEnvironment :: (Context -> Environment) -> Environment
    mergeEnvironment field =
        let entriesA = environmentEntries (field contextA)
            entriesB = environmentEntries (field contextB)
            selectedEntries entries context =
                [(name, value) | (name, value) <- entries, Set.notMember name (contextHidden context)]
            hiddenEntries entries context =
                [(name, value) | (name, value) <- entries, Set.member name (contextHidden context)]
            visibleA = environmentFromList (selectedEntries entriesA contextA)
            visibleB = environmentFromList (selectedEntries entriesB contextB)
            hiddenA = environmentFromList (hiddenEntries entriesA contextA)
            hiddenB = environmentFromList (hiddenEntries entriesB contextB)
         in environmentUnion visibleA (environmentUnion visibleB (environmentUnion hiddenA hiddenB))

    declaredFixities =
        Map.differenceWith
            (\imported builtin -> if imported == builtin then Nothing else Just imported)
            (contextFixities contextB)
            defaultFixityEnv

{- | names the module, session or builtin environment that owns a declaration.
a declaration without a recorded identity is reported as such rather than hidden.
-}
declarationOwner :: Maybe GlobalBindingId -> Text
declarationOwner identity = case identity of
    Just (ModuleBindingId path _) -> Text.pack path
    Just (InitialBindingId _) -> "the current session"
    Just (BootstrapBindingId _) -> "the builtin environment"
    Nothing -> "an unrecorded origin"

{- | reports two different declarations that would share one global name.
globals are keyed by name alone, so both would be read as the same entity.
-}
clashingDeclarationsMessage :: Identifier -> Maybe GlobalBindingId -> Maybe GlobalBindingId -> Text
clashingDeclarationsMessage name first second =
    "Conflicting definitions for imported name '"
        <> unIdentifier name
        <> "': declared by both '"
        <> declarationOwner first
        <> "' and '"
        <> declarationOwner second
        <> "'"

-- | reports one declaration that reached the importer in two different shapes.
inconsistentDeclarationMessage :: Identifier -> Maybe GlobalBindingId -> Text
inconsistentDeclarationMessage name owner =
    "Inconsistent definitions for imported name '"
        <> unIdentifier name
        <> "' from '"
        <> declarationOwner owner
        <> "'"

-- | resolves a module request to its canonical filesystem path.
resolve :: [FilePath] -> FilePath -> IO (Maybe FilePath)
resolve searchPaths requested = do
    let relative = if takeExtension requested == ".amb" then requested else requested <.> "amb"
        candidates = [dir </> relative | dir <- searchPaths]
    existing <- filterM doesFileExist candidates
    case existing of
        path : _ -> Just <$> canonicalizePath path
        [] -> pure Nothing
