{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE ScopedTypeVariables #-}

module Main (main) where

import qualified Control.Exception as Exception
import Data.IORef (IORef, newIORef)
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import Repl.Commands (CommandOutcome (..), ReplCommand (..), findCommand)
import Repl.Completion (replCompletion)
import Repl.Display (bold, dim, magenta, printWelcomeBanner, red)
import Repl.Input (readMultiLine)
import Repl.Load (loadFileFrom)
import Repl.State (ReplState, emptyReplState, withLoadedFile)
import Repl.Statement (processStatement)
import System.Console.Haskeline (
    InputT,
    Settings (..),
    getInputLine,
    outputStrLn,
    runInputT
  )
import qualified System.Directory as Directory
import System.Environment (getArgs)
import TypeChecker (emptyContext)

main :: IO ()
main = do
    args <- getArgs
    case args of
        [] -> do
            printWelcomeBanner
            runReplWithHaskeline emptyReplState
        [filePath] -> do
            TextIO.putStrLn (dim "●" <> " Verifying " <> bold (Text.pack filePath) <> dim "...")
            result <- loadFileFrom emptyContext filePath
            case result of
                Just contextWithFile -> do
                    TextIO.putStrLn ("\n" <> bold (magenta "Ambiguos") <> dim " interactive REPL ready.")
                    TextIO.putStrLn (dim "Type expressions or 'quit' to exit.\n")
                    runReplWithHaskeline (withLoadedFile filePath contextWithFile emptyReplState)
                Nothing ->
                    TextIO.putStrLn (red "✗ " <> "Verification aborted.")
        _ ->
            TextIO.putStrLn (dim "Usage: " <> bold "ambiguos [file.amb]")

runReplWithHaskeline :: ReplState -> IO ()
runReplWithHaskeline initialState = do
    contextRef <- newIORef initialState
    homeDir <- Exception.catch Directory.getHomeDirectory (\(_ :: Exception.IOException) -> pure ".")
    let historyPath = homeDir ++ "/.ambiguos_history"
        settings =
            Settings
                { complete = replCompletion contextRef
                , historyFile = Just historyPath
                , autoAddHistory = True
                }
    runInputT settings (replLoop contextRef)

replLoop :: IORef ReplState -> InputT IO ()
replLoop contextRef = do
    mLine <- getInputLine "\ESC[1m\ESC[35mλ\ESC[0m \ESC[36m›\ESC[0m "
    case mLine of
        Nothing -> outputStrLn "\nTerminating session."
        Just rawStr -> do
            outcome <- dispatchInput contextRef (Text.pack rawStr)
            case outcome of
                ContinueSession -> replLoop contextRef
                EndSession -> pure ()

dispatchInput :: IORef ReplState -> Text -> InputT IO CommandOutcome
dispatchInput contextRef rawInput =
    case findCommand rawInput of
        Just (command, argument) -> commandAction command contextRef argument
        Nothing -> do
            mFull <- readMultiLine rawInput
            case mFull of
                Just completeInput -> do
                    processStatement contextRef completeInput
                    pure ContinueSession
                Nothing -> pure EndSession
