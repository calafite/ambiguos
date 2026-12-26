{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- author: Walter Linhares
-- created: 2026-11-29
-- modified: 2026-12-26

module Repl.Load (
    loadFileFrom,
    renderModuleError,
    renderModuleErrorWithSource,
    cmdLoadFile,
    cmdReload,
) where

import AST (Identifier (..))
import qualified Control.Exception as Exception
import Control.Monad.IO.Class (liftIO)
import Data.IORef (IORef, modifyIORef', readIORef)
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import qualified Module
import Parser (renderParseErrorWithSource)
import Repl.Display (bold, green, red)
import Repl.State (ReplState (..), withLoadedFile)
import System.Console.Haskeline (InputT, outputStrLn)
import TypeChecker (Context, freshContext, renderGoals, renderTypeDiagnostic)

cmdLoadFile :: IORef ReplState -> FilePath -> Bool -> IO Bool
cmdLoadFile contextRef filePath reset = do
    ReplState{replContext = ctx} <- readIORef contextRef
    let startCtx = if reset then freshContext ctx else ctx
    mNew <- loadFileFrom startCtx filePath
    case mNew of
        Just newCtx -> do
            modifyIORef' contextRef (withLoadedFile filePath newCtx)
            pure True
        Nothing -> pure False

cmdReload :: IORef ReplState -> InputT IO ()
cmdReload contextRef = do
    mState <- liftIO (readIORef contextRef)
    case replLastFile mState of
        Nothing -> outputStrLn "No file to reload."
        Just fp -> do
            reloaded <- liftIO (cmdLoadFile contextRef fp True)
            if reloaded then outputStrLn "Reloaded." else pure ()

loadFileFrom :: Context -> FilePath -> IO (Maybe Context)
loadFileFrom initialContext filePath = do
    moduleResult <- Module.loadModuleWithContext initialContext filePath
    case moduleResult of
        Right loadedContext -> do
            TextIO.putStrLn (green "✓" <> " Verified " <> bold (Text.pack filePath) <> " (module loader)")
            pure (Just loadedContext)
        Left err -> do
            rendered <- renderModuleErrorWithSource filePath err
            TextIO.putStrLn (red "✗ " <> rendered)
            pure Nothing

renderModuleErrorWithSource :: FilePath -> Module.ModuleError -> IO Text
renderModuleErrorWithSource fallbackPath moduleError = case moduleError of
    Module.ModuleParseError filePath parseError -> do
        mSource <- readSourceMaybe filePath
        pure (renderParseErrorWithSource (Just filePath) mSource parseError)
    Module.ModuleTypeError filePath diagnostic -> do
        mSource <- readSourceMaybe filePath
        pure (renderTypeDiagnostic (Just filePath) mSource diagnostic)
    other -> pure (renderModuleError fallbackPath other)
  where
    readSourceMaybe path =
        Exception.catch
            (Just <$> TextIO.readFile path)
            (\(_ :: Exception.IOException) -> pure Nothing)

{- | render a module loading failure as plain text. the fallback path names the
file when the error carries none; core verification failures keep their own prefix.
-}
renderModuleError :: FilePath -> Module.ModuleError -> Text
renderModuleError fallbackPath moduleError = case moduleError of
    Module.ModuleNotFound paths ->
        case paths of
            [] -> "Module not found: '" <> Text.pack fallbackPath <> "'"
            _ -> "Module not found: " <> Text.intercalate ", " (map (\p -> "'" <> Text.pack p <> "'") paths)
    Module.CircularImport paths ->
        "Circular module import detected: " <> Text.intercalate " -> " (map Text.pack paths)
    Module.ModuleParseError filePath parseError ->
        renderParseErrorWithSource (Just filePath) Nothing parseError
    Module.ModuleTypeError filePath diagnostic ->
        renderTypeDiagnostic (Just filePath) Nothing diagnostic
    Module.ModuleSignatureWithoutDefinition filePath name ->
        Text.pack filePath <> ": signature for '" <> unIdentifier name <> "' has no definition"
    Module.ModuleUnsolvedGoals filePath goals ->
        Text.pack filePath <> ": unsolved goal(s):\n" <> renderGoals goals
    Module.ModuleNameConflict filePath message ->
        Text.pack filePath <> ": " <> message
    Module.ModuleCoreValidationError filePath message ->
        Text.pack filePath <> ": core verification failed: " <> message
