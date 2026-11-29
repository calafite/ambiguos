{-# LANGUAGE OverloadedStrings #-}

module Repl.Load (
    loadFileFrom,
    renderModuleError,
    cmdLoadFile,
    cmdReload
  ) where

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
import TypeChecker (Context, emptyContext, renderTypeDiagnostic)

cmdLoadFile :: IORef ReplState -> FilePath -> Bool -> IO Bool
cmdLoadFile contextRef filePath reset = do
    ReplState{replContext = ctx} <- readIORef contextRef
    let startCtx = if reset then emptyContext else ctx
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
            TextIO.putStrLn (red "✗ " <> renderModuleError filePath err)
            pure Nothing

renderModuleError :: FilePath -> Module.ModuleError -> Text
renderModuleError _fallbackPath moduleError = case moduleError of
    Module.ModuleParseError filePath parseError ->
        renderParseErrorWithSource (Just filePath) Nothing parseError
    Module.ModuleTypeError filePath diagnostic ->
        renderTypeDiagnostic (Just filePath) Nothing diagnostic
    other -> Text.pack (show other)
