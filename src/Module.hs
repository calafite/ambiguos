{-# LANGUAGE OverloadedStrings #-}

module Module
    ( ModuleError (..)
    , loadModule
    , loadModuleWithContext
    , loadModuleWithGoals
    ) where

import AST (Identifier (..), ImportSpec (..), Statement (..))
import Control.Monad (foldM)
import qualified Data.List as List
import qualified Data.Map.Strict as Map
import qualified Data.Text.IO as TextIO
import qualified Data.Text as Text
import Parser (ParseError, parseProgramWith, defaultFixityEnv)
import System.Directory (doesFileExist)
import System.FilePath ((</>), (<.>), takeDirectory, takeExtension)
import TypeChecker (Context (..), Goal, TypeDiagnostic, checkStatement, emptyContext)

data ModuleError
    = ModuleNotFound [FilePath]
    | CircularImport [FilePath]
    | ModuleParseError FilePath ParseError
    | ModuleTypeError FilePath TypeDiagnostic
    deriving (Eq, Show)

loadModule :: FilePath -> IO (Either ModuleError Context)
loadModule = loadModuleWithContext emptyContext

loadModuleWithContext :: Context -> FilePath -> IO (Either ModuleError Context)
loadModuleWithContext initialCtx entry =
    fmap fst <$> loadModuleWithGoals initialCtx entry

loadModuleWithGoals :: Context -> FilePath -> IO (Either ModuleError (Context, [Goal]))
loadModuleWithGoals initialCtx entry = do
    let searchPaths = unique (takeDirectory entry : ["."])
    result <- load searchPaths [] Map.empty entry
    pure (fst result)
  where
    unique [] = []
    unique (x : xs) = x : unique (filter (/= x) xs)

    load searchPaths stack cache requested = do
        pathResult <- resolve searchPaths requested
        case pathResult of
            Nothing -> pure (Left (ModuleNotFound [requested]), cache)
            Just path
                | path `elem` stack -> pure (Left (CircularImport (reverse (path : stack))), cache)
                | Just ctx <- Map.lookup path cache -> pure (Right (ctx, []), cache)
                | otherwise -> do
                    content <- TextIO.readFile path
                    case parseProgramWith defaultFixityEnv content of
                        Left err -> pure (Left (ModuleParseError path err), cache)
                        Right statements -> do
                            let startCtx = if null stack then initialCtx else emptyContext
                            imported <- foldM (loadImport searchPaths path (path : stack)) (Right (startCtx, []), cache) statements
                            case imported of
                                (Left err, c) -> pure (Left err, c)
                                (Right (base, importGoals), c) ->
                                    case verify base statements of
                                        Left err -> pure (Left (ModuleTypeError path err), c)
                                        Right (ctx, localGoals) ->
                                            pure (Right (ctx, importGoals ++ localGoals), Map.insert path ctx c)

    loadImport searchPaths _ stack (Right (base, accGoals), c) (ImportStmt isQualified path mSpec mAlias) = do
        (result, c') <- load searchPaths stack c (modulePath path)
        case result of
            Left err -> pure (Left err, c')
            Right (importedCtx, importGoals) ->
                let filteredCtx = filterImport mSpec importedCtx
                    modPrefix = pathModuleIdentifier path mAlias
                    qualifiedCtx = qualifyImport isQualified modPrefix filteredCtx
                    merged = mergeContexts base qualifiedCtx
                 in pure (Right (merged, accGoals ++ importGoals), c')
    loadImport _ _ _ (Left err, c) _ = pure (Left err, c)
    loadImport _ _ _ state _ = pure state

    pathModuleIdentifier _ (Just alias) = unIdentifier alias
    pathModuleIdentifier path Nothing =
        case path of
            [] -> ""
            _ -> unIdentifier (last path)

    filterImport Nothing ctx = ctx
    filterImport (Just (ImportSelective names)) ctx =
        let keep k _ = k `elem` names
         in ctx
            { contextTypes = Map.filterWithKey keep (contextTypes ctx)
            , contextValues = Map.filterWithKey keep (contextValues ctx)
            , contextEnv = Map.filterWithKey keep (contextEnv ctx)
            , contextRuntimeEnv = Map.filterWithKey keep (contextRuntimeEnv ctx)
            , contextData = Map.filterWithKey keep (contextData ctx)
            , contextRecords = Map.filterWithKey keep (contextRecords ctx)
            }
    filterImport (Just (ImportHiding names)) ctx =
        let keep k _ = k `notElem` names
         in ctx
            { contextTypes = Map.filterWithKey keep (contextTypes ctx)
            , contextValues = Map.filterWithKey keep (contextValues ctx)
            , contextEnv = Map.filterWithKey keep (contextEnv ctx)
            , contextRuntimeEnv = Map.filterWithKey keep (contextRuntimeEnv ctx)
            , contextData = Map.filterWithKey keep (contextData ctx)
            , contextRecords = Map.filterWithKey keep (contextRecords ctx)
            }

    qualifyImport isQualified modPrefix ctx
        | Text.null modPrefix = ctx
        | isQualified =
            let prefixKey (Identifier k) v = (Identifier (modPrefix <> "." <> k), v)
                prefixMap m = Map.fromList [prefixKey k v | (k, v) <- Map.toList m]
             in ctx
                { contextTypes = prefixMap (contextTypes ctx)
                , contextValues = prefixMap (contextValues ctx)
                , contextEnv = prefixMap (contextEnv ctx)
                , contextRuntimeEnv = prefixMap (contextRuntimeEnv ctx)
                , contextData = prefixMap (contextData ctx)
                , contextRecords = prefixMap (contextRecords ctx)
                }
        | otherwise =
            let prefixKey (Identifier k) v = (Identifier (modPrefix <> "." <> k), v)
                addPrefix m = Map.union m (Map.fromList [prefixKey k v | (k, v) <- Map.toList m])
             in ctx
                { contextTypes = addPrefix (contextTypes ctx)
                , contextValues = addPrefix (contextValues ctx)
                , contextEnv = addPrefix (contextEnv ctx)
                , contextRuntimeEnv = addPrefix (contextRuntimeEnv ctx)
                , contextData = addPrefix (contextData ctx)
                , contextRecords = addPrefix (contextRecords ctx)
                }

    verify base statements = foldM step (base, []) statements
      where
        step (ctx, accGoals) stmt = do
            (updated, _, stmtGoals) <- checkStatement ctx stmt
            pure (updated, accGoals ++ stmtGoals)

    mergeContexts a b = Context
        { contextTypes = Map.union (contextTypes a) (contextTypes b)
        , contextValues = Map.union (contextValues a) (contextValues b)
        , contextEnv = Map.union (contextEnv a) (contextEnv b)
        , contextRuntimeEnv = Map.union (contextRuntimeEnv a) (contextRuntimeEnv b)
        , contextLocals = contextLocals a ++ contextLocals b
        , contextData = Map.union (contextData a) (contextData b)
        , contextFixities = Map.union (contextFixities a) (contextFixities b)
        , contextRecords = Map.union (contextRecords a) (contextRecords b)
        , contextInstances = Map.unionWith (\xs ys -> List.nub (xs ++ ys)) (contextInstances a) (contextInstances b)
        , contextClassDefaults = Map.union (contextClassDefaults a) (contextClassDefaults b)
        , contextClassSuperclasses = Map.union (contextClassSuperclasses a) (contextClassSuperclasses b)
        }

    resolve searchPaths requested = do
        let relative = if takeExtension requested == ".amb" then requested else requested <.> "amb"
            candidates = [ dir </> relative | dir <- searchPaths ]
        existing <- filterM doesFileExist candidates
        pure (case existing of x : _ -> Just x; [] -> Nothing)

    modulePath = foldl (</>) "" . map (Text.unpack . unIdentifier)

    filterM _ [] = pure []
    filterM p (x:xs) = do
        yes <- p x
        rest <- filterM p xs
        pure (if yes then x:rest else rest)
