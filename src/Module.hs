{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE RankNTypes #-}

module Module
    ( ModuleError (..)
    , loadModule
    , loadModuleWithContext
    , loadModuleWithGoals
    , parseModuleWithImports
    ) where

import AST (Identifier (..), ImportSpec (..), Statement (..))
import Control.Monad (filterM, foldM)
import qualified Data.List as List
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import Parser (FixityEnv, ParseError, defaultFixityEnv, parseImportsWith, parseProgramWith)
import System.Directory (doesFileExist)
import System.FilePath ((<.>), (</>), takeDirectory, takeExtension)
import TypeChecker (Context (..), Goal, TypeDiagnostic, checkStatements, emptyContext)

data ModuleError
    = ModuleNotFound [FilePath]
    | CircularImport [FilePath]
    | ModuleParseError FilePath ParseError
    | ModuleTypeError FilePath TypeDiagnostic
    deriving (Eq, Show)

type ModuleCache = Map.Map FilePath Context

type ImportState = (Either ModuleError (Context, [Goal]), ModuleCache)

loadModule :: FilePath -> IO (Either ModuleError Context)
loadModule = loadModuleWithContext emptyContext

loadModuleWithContext :: Context -> FilePath -> IO (Either ModuleError Context)
loadModuleWithContext initialCtx entry =
    fmap fst <$> loadModuleWithGoals initialCtx entry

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
    imported <- foldM (loadImport searchPaths stack) (Right (startCtx, []), cache) leadingImports
    case imported of
        (Left err, c) -> pure (Left err, c)
        (Right (base, _), c) ->
            case parseProgramWith (contextFixities base) content of
                Left err -> pure (Left (ModuleParseError path err), c)
                Right statements -> do
                    let lateImports = drop (length leadingImports) [stmt | stmt@ImportStmt{} <- statements]
                    completed <- foldM (loadImport searchPaths stack) imported lateImports
                    pure $ case completed of
                        (Left err, c') -> (Left err, c')
                        (Right (ctx, goals), c') -> (Right (ctx, goals, statements), c')

loadImport :: [FilePath] -> [FilePath] -> ImportState -> Statement -> IO ImportState
loadImport searchPaths stack (Right (base, accGoals), c) (ImportStmt isQualified path mSpec mAlias) = do
    (result, c') <- loadFile emptyContext searchPaths stack c (modulePath path)
    case result of
        Left err -> pure (Left err, c')
        Right (importedCtx, importGoals) ->
            let filteredCtx = filterImport mSpec importedCtx
                modPrefix = pathModuleIdentifier path mAlias
                qualifiedCtx = qualifyImport isQualified modPrefix filteredCtx
                merged = mergeContexts base qualifiedCtx
             in pure (Right (merged, accGoals ++ importGoals), c')
  where
    modulePath = foldl (</>) "" . map (Text.unpack . unIdentifier)
loadImport _ _ state _ = pure state

pathModuleIdentifier :: [Identifier] -> Maybe Identifier -> Text
pathModuleIdentifier _ (Just alias) = unIdentifier alias
pathModuleIdentifier path Nothing =
    case path of
        [] -> ""
        _ -> unIdentifier (last path)

-- | Selective and hiding imports restrict operator fixities exactly like the
-- names themselves: an operator brought in keeps its fixity, a hidden or
-- unlisted operator loses it.
filterImport :: Maybe ImportSpec -> Context -> Context
filterImport Nothing ctx = ctx
filterImport (Just (ImportSelective names)) ctx = restrictContext (`elem` names) ctx
filterImport (Just (ImportHiding names)) ctx = restrictContext (`notElem` names) ctx

restrictContext :: (Identifier -> Bool) -> Context -> Context
restrictContext wanted ctx =
    let keep k _ = wanted k
     in ctx
        { contextTypes = Map.filterWithKey keep (contextTypes ctx)
        , contextValues = Map.filterWithKey keep (contextValues ctx)
        , contextEnv = Map.filterWithKey keep (contextEnv ctx)
        , contextRuntimeEnv = Map.filterWithKey keep (contextRuntimeEnv ctx)
        , contextData = Map.filterWithKey keep (contextData ctx)
        , contextRecords = Map.filterWithKey keep (contextRecords ctx)
        , contextFixities = Map.filterWithKey keep (contextFixities ctx)
        }

-- | Qualified imports key fixities by the qualified name only, so the bare
-- operator keeps the importer's own (or default) fixity; unqualified imports
-- keep the bare fixities and add qualified copies.
qualifyImport :: Bool -> Text -> Context -> Context
qualifyImport isQualified modPrefix ctx
    | Text.null modPrefix = ctx
    | isQualified = mapContext prefixMap
    | otherwise = mapContext (\m -> Map.union m (prefixMap m))
  where
    prefixMap :: Map.Map Identifier v -> Map.Map Identifier v
    prefixMap = Map.mapKeys (\(Identifier k) -> Identifier (modPrefix <> "." <> k))
    mapContext :: (forall v. Map.Map Identifier v -> Map.Map Identifier v) -> Context
    mapContext f =
        ctx
            { contextTypes = f (contextTypes ctx)
            , contextValues = f (contextValues ctx)
            , contextEnv = f (contextEnv ctx)
            , contextRuntimeEnv = f (contextRuntimeEnv ctx)
            , contextData = f (contextData ctx)
            , contextRecords = f (contextRecords ctx)
            , contextFixities = f (contextFixities ctx)
            }

-- | Names merge first-binding-wins. Fixities an imported module declared
-- (those differing from the built-in defaults) take precedence over the
-- importer's current fixities, so that e.g. a library redeclaring a default
-- operator's fixity is honoured; built-in defaults never override anything.
mergeContexts :: Context -> Context -> Context
mergeContexts a b = Context
    { contextTypes = Map.union (contextTypes a) (contextTypes b)
    , contextValues = Map.union (contextValues a) (contextValues b)
    , contextEnv = Map.union (contextEnv a) (contextEnv b)
    , contextRuntimeEnv = Map.union (contextRuntimeEnv a) (contextRuntimeEnv b)
    , contextLocals = contextLocals a ++ contextLocals b
    , contextData = Map.union (contextData a) (contextData b)
    , contextFixities = Map.unions [declaredFixities, contextFixities a, contextFixities b]
    , contextRecords = Map.union (contextRecords a) (contextRecords b)
    , contextInstances = Map.unionWith (\xs ys -> List.nub (xs ++ ys)) (contextInstances a) (contextInstances b)
    , contextClassDefaults = Map.union (contextClassDefaults a) (contextClassDefaults b)
    , contextClassSuperclasses = Map.union (contextClassSuperclasses a) (contextClassSuperclasses b)
    }
  where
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
