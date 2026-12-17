{-# LANGUAGE OverloadedStrings #-}

module Module
    ( ModuleError (..)
    , loadModule
    , loadModuleWithContext
    , loadModuleWithGoals
    , parseModuleWithImports
    ) where

import AST (Expression (..), Identifier (..), ImportSpec (..), RecordField (..), RecordInfo (..), Statement (..), Visibility (..))
import Control.Monad (filterM, foldM)
import qualified Data.List as List
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import Evaluation (Neutral (..), Value (..))
import Parser (FixityEnv, ParseError, defaultFixityEnv, parseImportsWith, parseProgramWith)
import Substitution (alphaEquivalent, freshIdentifier)
import System.Directory (doesFileExist)
import System.FilePath ((<.>), (</>), takeDirectory, takeExtension)
import TypeChecker (Context (..), DataInfo (..), Goal, TypeDiagnostic, checkStatements, emptyContext, instancesOverlap)

data ModuleError
    = ModuleNotFound [FilePath]
    | CircularImport [FilePath]
    | ModuleParseError FilePath ParseError
    | ModuleTypeError FilePath TypeDiagnostic
    | ModuleUnsolvedGoals FilePath [Goal]
    | ModuleNameConflict FilePath Text
    deriving (Eq, Show)

type ModuleCache = Map.Map FilePath Context

type ImportState = (Either ModuleError (Context, [Goal]), ModuleCache)

loadModule :: FilePath -> IO (Either ModuleError Context)
loadModule = loadModuleWithContext emptyContext

loadModuleWithContext :: Context -> FilePath -> IO (Either ModuleError Context)
loadModuleWithContext initialCtx entry = do
    result <- loadModuleWithGoals initialCtx entry
    pure $ case result of
        Right (ctx, []) -> Right ctx
        Right (_, goals) -> Left (ModuleUnsolvedGoals entry goals)
        Left err -> Left err

loadModuleWithGoals :: Context -> FilePath -> IO (Either ModuleError (Context, [Goal]))
loadModuleWithGoals initialCtx entry =
    fst <$> loadFile initialCtx (searchPathsFor entry) [] Map.empty entry

-- | Parses a module with the operator fixities its imports bring into scope.
-- The imports are loaded and typechecked; the module itself is not. Returns
-- the fixity environment in effect before the module's own fixity
-- declarations, together with the parsed statements.
parseModuleWithImports :: FilePath -> IO (Either ModuleError (FixityEnv, [Statement]))
parseModuleWithImports entry = do
    let searchPaths = searchPathsFor entry
    pathResult <- resolve searchPaths entry
    case pathResult of
        Nothing -> pure (Left (ModuleNotFound [entry]))
        Just path -> do
            content <- TextIO.readFile path
            (result, _) <- prepareModule searchPaths [path] Map.empty emptyContext path content
            pure (fmap (\(base, _, statements) -> (contextFixities base, statements)) result)

searchPathsFor :: FilePath -> [FilePath]
searchPathsFor entry = List.nub (takeDirectory entry : ["."])

-- | Loads a module and its imports. The start context only applies to the
-- entry module (empty stack); imported modules start from 'emptyContext'.
loadFile :: Context -> [FilePath] -> [FilePath] -> ModuleCache -> FilePath -> IO ImportState
loadFile initialCtx searchPaths stack cache requested = do
    pathResult <- resolve searchPaths requested
    case pathResult of
        Nothing -> pure (Left (ModuleNotFound [requested]), cache)
        Just path
            | path `elem` stack -> pure (Left (CircularImport (reverse (path : stack))), cache)
            | Just ctx <- Map.lookup path cache -> pure (Right (ctx, []), cache)
            | otherwise -> do
                content <- TextIO.readFile path
                let startCtx = if null stack then initialCtx else emptyContext
                prepared <- prepareModule searchPaths (path : stack) cache startCtx path content
                case prepared of
                    (Left err, c) -> pure (Left err, c)
                    (Right (base, importGoals, statements), c) ->
                        case checkStatements base statements of
                            Left err -> pure (Left (ModuleTypeError path err), c)
                            Right (ctx, _, localGoals) ->
                                pure (Right (ctx, importGoals ++ localGoals), Map.insert path ctx c)

-- | Loads a module's imports, then parses the module with the fixities they
-- export. The source is parsed at most twice: once to find the imports
-- (import syntax does not depend on fixities) and once with the merged
-- fixity environment. Imports seen only by the second parse (possible when
-- the first stopped at a fixity-dependent syntax error) are still loaded,
-- but their fixities cannot affect the parse.
prepareModule
    :: [FilePath]
    -> [FilePath]
    -> ModuleCache
    -> Context
    -> FilePath
    -> Text
    -> IO (Either ModuleError (Context, [Goal], [Statement]), ModuleCache)
prepareModule searchPaths stack cache startCtx path content = do
    let leadingImports = parseImportsWith (contextFixities startCtx) content
    imported <- foldM (loadImport path searchPaths stack) (Right (startCtx, []), cache) leadingImports
    case imported of
        (Left err, c) -> pure (Left err, c)
        (Right (base, _), c) ->
            case parseProgramWith (contextFixities base) content of
                Left err -> pure (Left (ModuleParseError path err), c)
                Right statements -> do
                    let lateImports = drop (length leadingImports) [stmt | stmt@ImportStmt{} <- statements]
                    completed <- foldM (loadImport path searchPaths stack) imported lateImports
                    pure $ case completed of
                        (Left err, c') -> (Left err, c')
                        (Right (ctx, goals), c') -> (Right (ctx, goals, statements), c')

loadImport :: FilePath -> [FilePath] -> [FilePath] -> ImportState -> Statement -> IO ImportState
loadImport importerPath searchPaths stack (Right (base, accGoals), c) (ImportStmt isQualified path mSpec mAlias) = do
    (result, c') <- loadFile emptyContext searchPaths stack c (modulePath path)
    case result of
        Left err -> pure (Left err, c')
        Right (importedCtx, importGoals) ->
            let modPrefix = pathModuleIdentifier path mAlias
                contribution = importContribution isQualified modPrefix mSpec importedCtx
             in case mergeContexts base contribution of
                    Left conflictMsg -> pure (Left (ModuleNameConflict importerPath conflictMsg), c')
                    Right merged -> pure (Right (merged, accGoals ++ importGoals), c')
  where
    modulePath = foldl (</>) "" . map (Text.unpack . unIdentifier)
loadImport _ _ _ state _ = pure state

pathModuleIdentifier :: [Identifier] -> Maybe Identifier -> Text
pathModuleIdentifier _ (Just alias) = unIdentifier alias
pathModuleIdentifier path Nothing =
    case path of
        [] -> ""
        _ -> unIdentifier (last path)

-- | What an import adds to the importer's context.
--
-- Every entity of the imported module is kept under its canonical,
-- module-internal name, because that is how the module's own signatures,
-- constructor types and definitions (already evaluated) refer to it, and how
-- data types and constructors are identified during evaluation. Names the
-- import does not bring into scope unqualified (all of them for a qualified
-- import; the unlisted or hidden ones for a selective or hiding import) are
-- recorded in 'contextHidden': they back the imported entities but source
-- code cannot name them.
--
-- A qualified name @Prefix.name@ is a pointer to the canonical entity: it
-- shares the entity's type and value (a definition's own closure, a
-- constructor, or a neutral reference to the canonical data type), and
-- 'contextAliases' maps it to the canonical name for name-level lookups.
-- Operator fixities follow the scoping of the names: a qualified import
-- keys them by the qualified name only.
importContribution :: Bool -> Text -> Maybe ImportSpec -> Context -> Context
importContribution isQualified modPrefix mSpec imported =
    imported
        { contextTypes = withQualified (contextTypes imported) (const (`Map.lookup` contextTypes imported))
        , contextValues = withQualified (contextValues imported) (const (`Map.lookup` contextValues imported))
        , contextPartialWitnesses = withQualified (contextPartialWitnesses imported) (const (`Map.lookup` contextPartialWitnesses imported))
        , contextEnv = withQualified (contextEnv imported) (pointerValue (contextEnv imported))
        , contextRuntimeEnv = withQualified (contextRuntimeEnv imported) (pointerValue (contextRuntimeEnv imported))
        , contextFixities = scopedFixities
        , contextAliases = Map.union qualifiedAliases (contextAliases imported)
        , contextHidden = Set.union (contextHidden imported) newlyHidden
        }
  where
    exported = Set.difference (contextNames imported) (contextHidden imported)
    selected = Set.filter (importSpecAllows mSpec) exported
    unqualifiedNames
        | isQualified = Set.empty
        | otherwise = selected
    newlyHidden = Set.difference (contextNames imported) unqualifiedNames
    qualifiedNames
        | Text.null modPrefix = []
        | otherwise = [(qualify name, name) | name <- Set.toList selected]
    qualify (Identifier name) = Identifier (modPrefix <> "." <> name)
    canonical name = Map.findWithDefault name name (contextAliases imported)
    qualifiedAliases = Map.fromList [(qualified, canonical name) | (qualified, name) <- qualifiedNames]
    withQualified :: Map.Map Identifier v -> (Identifier -> Identifier -> Maybe v) -> Map.Map Identifier v
    withQualified entries entryFor =
        Map.union entries (Map.fromList [(qualified, entry) | (qualified, name) <- qualifiedNames, Just entry <- [entryFor qualified name]])
    -- Data types and postulates have no value of their own: their qualified
    -- name evaluates to a neutral reference to the canonical name.
    pointerValue env _ name = case Map.lookup name env of
        Just value -> Just value
        Nothing
            | Map.member name (contextTypes imported) -> Just (VNeutral (NVar (canonical name)))
            | otherwise -> Nothing
    visibleFixities = Map.filterWithKey (\name _ -> Set.member name selected) (contextFixities imported)
    prefixedFixities
        | Text.null modPrefix = Map.empty
        | otherwise = Map.mapKeys qualify visibleFixities
    scopedFixities
        | isQualified && not (Text.null modPrefix) = prefixedFixities
        | otherwise = Map.union visibleFixities prefixedFixities

importSpecAllows :: Maybe ImportSpec -> Identifier -> Bool
importSpecAllows Nothing _ = True
importSpecAllows (Just (ImportSelective names)) name = name `elem` names
importSpecAllows (Just (ImportHiding names)) name = name `notElem` names

-- | Every name a context defines: terms, data types and records.
contextNames :: Context -> Set.Set Identifier
contextNames ctx =
    Set.unions
        [ Map.keysSet (contextTypes ctx)
        , Map.keysSet (contextData ctx)
        , Map.keysSet (contextRecords ctx)
        ]

-- | Names merge first-binding-wins, except that a name in scope on either
-- side wins over a name that only backs imported entities, so a qualified
-- import never shadows a later unqualified one. Fixities an imported module
-- declared (those differing from the built-in defaults) take precedence over
-- the importer's current fixities, so that e.g. a library redeclaring a
-- default operator's fixity is honoured; built-in defaults never override
-- anything.
mergeContexts :: Context -> Context -> Either Text Context
mergeContexts a b = do
    mapM_ checkNameConflict sharedNames
    mapM_ checkAliasConflict sharedAliases
    let merged = Context
            { contextTypes = mergeScoped contextTypes
            , contextValues = mergeScoped contextValues
            , contextPartialWitnesses = mergeScoped contextPartialWitnesses
            , contextEnv = mergeScoped contextEnv
            , contextRuntimeEnv = mergeScoped contextRuntimeEnv
            , contextLocals = contextLocals a ++ contextLocals b
            , contextData = mergeScoped contextData
            , contextFixities = Map.unions [declaredFixities, contextFixities a, contextFixities b]
            , contextRecords = mergeScoped contextRecords
            , contextInstances = Map.unionWith (\xs ys -> List.nub (xs ++ ys)) (contextInstances a) (contextInstances b)
            , contextClassDefaults = Map.union (contextClassDefaults a) (contextClassDefaults b)
            , contextClassSuperclasses = Map.union (contextClassSuperclasses a) (contextClassSuperclasses b)
            , contextAliases = Map.union (contextAliases a) (contextAliases b)
            , contextHidden = Set.difference (Set.union (contextHidden a) (contextHidden b)) (Set.union (visible a) (visible b))
            , contextRunFacts = mergeRunFactLists (contextRunFacts a) (contextRunFacts b)
            , contextActiveDefinitions = Set.union (contextActiveDefinitions a) (contextActiveDefinitions b)
            }
    mapM_ (checkInstanceCoherence merged) sharedClasses
    pure merged
  where
    allEntityNames ctx =
        Set.unions
            [ Map.keysSet (contextTypes ctx)
            , Map.keysSet (contextValues ctx)
            , Map.keysSet (contextPartialWitnesses ctx)
            , Map.keysSet (contextData ctx)
            , Map.keysSet (contextRecords ctx)
            ]
    sharedNames = Set.toList (Set.intersection (allEntityNames a) (allEntityNames b))
    sharedAliases = Set.toList (Set.intersection (Map.keysSet (contextAliases a)) (Map.keysSet (contextAliases b)))
    sharedClasses = Set.toList (Set.intersection (Map.keysSet (contextInstances a)) (Map.keysSet (contextInstances b)))

    checkNameConflict n =
        if sameMaybe alphaEquivalent (Map.lookup n (contextTypes a)) (Map.lookup n (contextTypes b))
            && sameMaybe alphaEquivalent (Map.lookup n (contextValues a)) (Map.lookup n (contextValues b))
            && sameMaybe alphaEquivalent (Map.lookup n (contextPartialWitnesses a)) (Map.lookup n (contextPartialWitnesses b))
            && sameMaybe dataInfoEquivalent (Map.lookup n (contextData a)) (Map.lookup n (contextData b))
            && sameMaybe recordInfoEquivalent (Map.lookup n (contextRecords a)) (Map.lookup n (contextRecords b))
            && sameMaybe (==) (Map.lookup n (contextAliases a)) (Map.lookup n (contextAliases b))
            && sameMaybe (==) (Map.lookup n (contextClassSuperclasses a)) (Map.lookup n (contextClassSuperclasses b))
            && sameMaybe (liftListEq (\(m1, e1) (m2, e2) -> m1 == m2 && alphaEquivalent e1 e2)) (Map.lookup n (contextClassDefaults a)) (Map.lookup n (contextClassDefaults b))
            then Right ()
            else Left ("Conflicting definitions for imported name '" <> unIdentifier n <> "'")

    checkAliasConflict n
        | Map.lookup n (contextAliases a) == Map.lookup n (contextAliases b) = Right ()
        | otherwise = Left ("Conflicting imported alias '" <> unIdentifier n <> "'")

    checkInstanceCoherence merged clsName =
        let instsA = Map.findWithDefault [] clsName (contextInstances a)
            instsB = Map.findWithDefault [] clsName (contextInstances b)
         in sequence_
                [ case (Map.lookup instA (contextTypes a), Map.lookup instB (contextTypes b)) of
                    (Just tyA, Just tyB)
                        | instancesOverlap merged tyA tyB ->
                            Left ("Conflicting or overlapping instances for class '" <> unIdentifier clsName <> "'")
                    _ -> Right ()
                | instA <- instsA
                , instB <- instsB
                , instA /= instB
                ]

    sameMaybe _ Nothing Nothing = True
    sameMaybe eq (Just x) (Just y) = eq x y
    sameMaybe _ _ _ = False

    liftListEq eq xs ys = length xs == length ys && and (zipWith eq xs ys)

    dataInfoEquivalent d1 d2 =
        length (dataParams d1) == length (dataParams d2)
            && map (\(v, _, _) -> v) (dataParams d1) == map (\(v, _, _) -> v) (dataParams d2)
            && length (dataIndices d1) == length (dataIndices d2)
            && map (\(v, _, _) -> v) (dataIndices d1) == map (\(v, _, _) -> v) (dataIndices d2)
            && alphaEquivalent (telescopeType (dataParams d1 ++ dataIndices d1) (dataUniverse d1)) (telescopeType (dataParams d2 ++ dataIndices d2) (dataUniverse d2))
            && length (dataConstructors d1) == length (dataConstructors d2)
            && and
                [ c1 == c2 && alphaEquivalent (telescopeType (dataParams d1) t1) (telescopeType (dataParams d2) t2)
                | ((c1, t1), (c2, t2)) <- zip (dataConstructors d1) (dataConstructors d2)
                ]
      where
        telescopeType binders result = foldr (\(vis, param, dom) cod -> Pi vis param dom cod) result binders

    recordInfoEquivalent r1 r2 =
        recordName r1 == recordName r2
            && recordConName r1 == recordConName r2
            && length (recordParams r1) == length (recordParams r2)
            && map (\(v, _, _) -> v) (recordParams r1) == map (\(v, _, _) -> v) (recordParams r2)
            && map recordFieldName (recordFields r1) == map recordFieldName (recordFields r2)
            && alphaEquivalent (recordShape r1) (recordShape r2)
      where
        recordShape r =
            foldr
                (\(vis, param, dom) cod -> Pi vis param dom cod)
                (foldr (\(RecordField fn ft) cod -> Pi Explicit fn ft cod) (recordUniverse r) (recordFields r))
                (recordParams r)

    mergeRunFactLists baseFacts incomingFacts = foldl addFact baseFacts incomingFacts
      where
        addFact acc (name, expr, steps)
            | any (\(n, e, s) -> n == name && s == steps && alphaEquivalent e expr) acc = acc
            | otherwise =
                let used = Set.fromList [n | (n, _, _) <- acc]
                    uniqueName = if Set.member name used then freshIdentifier name used else name
                 in acc ++ [(uniqueName, expr, steps)]
    visible ctx = Set.difference (contextNames ctx) (contextHidden ctx)
    mergeScoped :: (Context -> Map.Map Identifier v) -> Map.Map Identifier v
    mergeScoped field =
        let (hiddenA, visibleA) = Map.partitionWithKey (\name _ -> Set.member name (contextHidden a)) (field a)
            (hiddenB, visibleB) = Map.partitionWithKey (\name _ -> Set.member name (contextHidden b)) (field b)
         in Map.unions [visibleA, visibleB, hiddenA, hiddenB]
    declaredFixities =
        Map.differenceWith
            (\imported builtin -> if imported == builtin then Nothing else Just imported)
            (contextFixities b)
            defaultFixityEnv

resolve :: [FilePath] -> FilePath -> IO (Maybe FilePath)
resolve searchPaths requested = do
    let relative = if takeExtension requested == ".amb" then requested else requested <.> "amb"
        candidates = [dir </> relative | dir <- searchPaths]
    existing <- filterM doesFileExist candidates
    pure (case existing of x : _ -> Just x; [] -> Nothing)
