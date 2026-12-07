{-# LANGUAGE OverloadedStrings #-}

module Repl.Commands (
    ReplCommand (..),
    CommandForm (..),
    CommandOutcome (..),
    replCommands,
    findCommand
  ) where

import AST (Expression, Identifier (..), Visibility (..), isInternalName)
import qualified Control.Exception as Exception
import Control.Monad (unless, void)
import Control.Monad.IO.Class (liftIO)
import Data.Char (isSpace)
import Data.IORef (IORef, modifyIORef', readIORef)
import qualified Data.List as List
import qualified Data.Map.Strict as Map
import Data.Maybe (listToMaybe, mapMaybe)
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import Evaluation (normalize)
import Parser (parseExpressionWith, renderParseErrorWithSource)
import Pretty (PrettyConfig, prettyExpressionWith, prettyIdentifier)
import Repl.Display (
    bold,
    outputError,
    outputGoals,
    outputInferredType,
    outputText,
    red,
    warningGoalsHeading
  )
import Repl.Input (readPasteMode)
import Repl.Load (cmdLoadFile, cmdReload)
import Repl.State (ReplState (..), withShowImplicits)
import Repl.Statement (processStatement)
import System.Console.Haskeline (InputT, outputStr, outputStrLn)
import qualified System.Process as Process
import TypeChecker (
    Context (..),
    DataInfo (..),
    Goal (..),
    caseSplitGoal,
    lookupContext,
    renderGoalWith,
    renderGoalsWith,
    renderTypeDiagnostic,
    synthesize
  )

data CommandOutcome
    = ContinueSession
    | EndSession

data CommandForm
    = FirstWordCommand
    | TrimmedLineCommand
    | ExactLineCommand
    | LinePrefixCommand

data ReplCommand = ReplCommand
    { commandNames   :: [Text]
    , commandForm    :: CommandForm
    , commandUsage   :: Text
    , commandSummary :: Text
    , commandAction  :: IORef ReplState -> Text -> InputT IO CommandOutcome
    }

replCommands :: [ReplCommand]
replCommands =
    [ ReplCommand [":load", ":l"] FirstWordCommand ":load <file>"
        "load and verify a file, resetting context (alias: :l)"
        (\contextRef cmdArg -> continuing (withArgument (cmdLoadArgument contextRef True) cmdArg))
    , ReplCommand [":add", ":a"] FirstWordCommand ":add <file>"
        "load and verify a file, layering onto context (alias: :a)"
        (\contextRef cmdArg -> continuing (withArgument (cmdLoadArgument contextRef False) cmdArg))
    , ReplCommand [":reload", ":r"] FirstWordCommand ":reload | :r"
        "reload replLastFile from an empty context"
        (\contextRef _ -> continuing (cmdReload contextRef))
    , ReplCommand [":type", ":t"] FirstWordCommand ":type <expr> | :t <expr>"
        "synthesize and print the normalized type of <expr>"
        (\contextRef cmdArg -> continuing (withArgument (cmdType contextRef) cmdArg))
    , ReplCommand [":info", ":i"] FirstWordCommand ":info <ident> | :i <ident>"
        "show information about an identifier"
        (\contextRef cmdArg -> continuing (withArgument (cmdInfo contextRef) cmdArg))
    , ReplCommand [":browse", ":env"] FirstWordCommand ":browse | :env"
        "list all data types and symbols in scope"
        (\contextRef _ -> continuing (cmdBrowse contextRef))
    , ReplCommand [":goals"] FirstWordCommand ":goals"
        "re-print unsolved goals from the last statement"
        (\contextRef _ -> continuing (cmdGoals contextRef))
    , ReplCommand [":hole"] FirstWordCommand ":hole [name]"
        "inspect a specific hole ?name or all unsolved goals"
        (\contextRef cmdArg -> continuing (cmdHole contextRef (Text.strip cmdArg)))
    , ReplCommand [":split"] FirstWordCommand ":split <var> [?hole]"
        "case-split a local variable in a goal"
        (\contextRef cmdArg -> continuing (withArgument (cmdSplit contextRef) cmdArg))
    , ReplCommand [":set"] FirstWordCommand ":set +implicits | -implicits"
        "show or hide implicit arguments in output"
        (\contextRef cmdArg -> continuing (cmdSet contextRef (Text.strip cmdArg)))
    , ReplCommand [":help", ":?"] FirstWordCommand ":help | :?"
        "show this help message"
        (\_ _ -> continuing cmdHelp)
    , ReplCommand [":!"] LinePrefixCommand ":!<command>"
        "execute a system shell command"
        (\_ cmdArg -> continuing (liftIO (runShellCommand (Text.unpack (Text.strip cmdArg)))))
    , ReplCommand [":paste"] TrimmedLineCommand ":paste"
        "paste mode (empty line or Ctrl-D to finish)"
        (\contextRef _ -> continuing (cmdPaste contextRef))
    , ReplCommand ["quit"] ExactLineCommand "quit"
        "exit the interactive session"
        (\_ _ -> outputStrLn "Terminating session." >> pure EndSession)
    ]

continuing :: InputT IO () -> InputT IO CommandOutcome
continuing action = action >> pure ContinueSession

withArgument :: (Text -> InputT IO ()) -> Text -> InputT IO ()
withArgument action cmdArg = unless (Text.null cmdArg) $ action (Text.strip cmdArg)

findCommand :: Text -> Maybe (ReplCommand, Text)
findCommand rawInput = listToMaybe (mapMaybe (matchCommand rawInput) replCommands)

matchCommand :: Text -> ReplCommand -> Maybe (ReplCommand, Text)
matchCommand rawInput command = case commandForm command of
    FirstWordCommand
        | cmdWord `elem` commandNames command -> Just (command, cmdArg)
    TrimmedLineCommand
        | trimmed `elem` commandNames command -> Just (command, "")
    ExactLineCommand
        | rawInput `elem` commandNames command -> Just (command, "")
    LinePrefixCommand ->
        listToMaybe
            [ (command, Text.drop (Text.length name) rawInput)
            | name <- commandNames command
            , Text.isPrefixOf name rawInput
            ]
    _ -> Nothing
  where
    trimmed = Text.strip rawInput
    (cmdWord, cmdArg) = Text.break isSpace trimmed

cmdLoadArgument :: IORef ReplState -> Bool -> Text -> InputT IO ()
cmdLoadArgument contextRef reset filePath =
    void (liftIO (cmdLoadFile contextRef (Text.unpack filePath) reset))

cmdPaste :: IORef ReplState -> InputT IO ()
cmdPaste contextRef = do
    outputStrLn "// Entering paste mode (empty line or Ctrl-D to finish):"
    pastedContent <- readPasteMode []
    processStatement contextRef pastedContent

cmdGoals :: IORef ReplState -> InputT IO ()
cmdGoals contextRef = do
    ReplState{replLastGoals = goals} <- liftIO (readIORef contextRef)
    if null goals
        then outputStrLn "No unsolved goals."
        else outputGoals warningGoalsHeading goals

findGoalByName :: Text -> [Goal] -> Maybe Goal
findGoalByName rawName =
    let cleanName = maybe rawName id (Text.stripPrefix "?" rawName)
     in List.find
            (\g ->
                goalName g == Just (Identifier cleanName)
                    || Text.pack (show (goalId g)) == cleanName
            )

cmdHole :: IORef ReplState -> Text -> InputT IO ()
cmdHole contextRef arg = do
    ReplState{replLastGoals = goals, replPrettyConfig = cfg} <- liftIO (readIORef contextRef)
    if null goals
        then outputStrLn "No unsolved goals."
        else
            if Text.null arg
                then outputStr (Text.unpack (renderGoalsWith cfg goals))
                else case findGoalByName arg goals of
                    Just goal -> outputStr (Text.unpack (renderGoalWith cfg goal))
                    Nothing -> outputError ("Unknown goal: " <> arg)

cmdSplit :: IORef ReplState -> Text -> InputT IO ()
cmdSplit contextRef arg = do
    ReplState{replContext = ctx, replLastGoals = goals} <- liftIO (readIORef contextRef)
    case Text.words arg of
        [] -> outputError "Usage: :split <var> [?hole]"
        [varName] ->
            case goals of
                [] -> outputError "No unsolved goals."
                goal : _ -> splitOne ctx goal (Identifier varName)
        [varName, holeArg] ->
            case findGoalByName holeArg goals of
                Nothing -> outputError ("Unknown goal: " <> holeArg)
                Just goal -> splitOne ctx goal (Identifier varName)
        _ -> outputError "Usage: :split <var> [?hole]"
  where
    splitOne ctx goal var = case caseSplitGoal ctx goal var of
        Left err -> outputError err
        Right splitLines -> mapM_ outputText splitLines

cmdSet :: IORef ReplState -> Text -> InputT IO ()
cmdSet contextRef rest = case rest of
    "+implicits" -> do
        liftIO (modifyIORef' contextRef (withShowImplicits True))
        outputStrLn "implicits: on"
    "-implicits" -> do
        liftIO (modifyIORef' contextRef (withShowImplicits False))
        outputStrLn "implicits: off"
    _ -> outputStrLn "Unknown :set option. Use ':set +implicits' or ':set -implicits'."

cmdHelp :: InputT IO ()
cmdHelp = do
    outputText (bold "Ambiguos REPL commands:")
    outputText "  <name> = <term>              typecheck and bind a global definition"
    outputText "  <name> :: <type> = <term>    typecheck and bind with an explicit type"
    outputText "  <expr>                         infer type and evaluate to normal form"
    mapM_ (outputText . commandHelpLine) replCommands

commandHelpLine :: ReplCommand -> Text
commandHelpLine command =
    "  " <> Text.justifyLeft 31 ' ' (commandUsage command) <> commandSummary command

cmdType :: IORef ReplState -> Text -> InputT IO ()
cmdType contextRef exprText = do
    ReplState{replContext = ctx, replPrettyConfig = cfg} <- liftIO (readIORef contextRef)
    case parseExpressionWith (contextFixities ctx) exprText of
        Left pe ->
            outputError (renderParseErrorWithSource Nothing (Just exprText) pe)
        Right expr ->
            case synthesize ctx expr of
                Left diag ->
                    outputError (renderTypeDiagnostic Nothing (Just exprText) diag)
                Right (_, inferredType, goals) ->
                    let normType = normalize (contextEnv ctx) inferredType
                     in do
                         outputInferredType cfg normType
                         outputGoals warningGoalsHeading goals

cmdInfo :: IORef ReplState -> Text -> InputT IO ()
cmdInfo contextRef identText = do
    ReplState{replContext = ctx, replPrettyConfig = cfg} <- liftIO (readIORef contextRef)
    let ident = Identifier (Text.strip identText)
    case Map.lookup ident (contextData ctx) of
        Just info -> cmdPrintData cfg ident info
        Nothing ->
            case lookupContext ident ctx of
                Left _ ->
                    outputError ("Unknown identifier: '" <> identText <> "'")
                Right ty -> do
                    outputText (bold (prettyIdentifier ident) <> " :: " <> prettyExpressionWith cfg ty)
                    case Map.lookup ident (contextValues ctx) of
                        Just val -> outputText ("  = " <> prettyExpressionWith cfg val)
                        Nothing -> pure ()

cmdPrintData :: PrettyConfig -> Identifier -> DataInfo -> InputT IO ()
cmdPrintData cfg ident info = do
    let paramsText =
            Text.intercalate
                " "
                [ ( if vis == Explicit
                      then "("
                      else "{"
                  )
                    <> prettyIdentifier p
                    <> " :: "
                    <> prettyExpressionWith cfg ty
                    <> ( if vis == Explicit
                          then ")"
                          else "}"
                  )
                | (vis, p, ty) <- dataParams info
                ]
        universeText = prettyExpressionWith cfg (dataUniverse info)
    outputText ("data " <> prettyIdentifier ident <> " " <> paramsText <> " :: " <> universeText <> " where")
    mapM_ (outputSignature cfg) (dataConstructors info)

cmdBrowse :: IORef ReplState -> InputT IO ()
cmdBrowse contextRef = do
    ReplState{replContext = ctx, replPrettyConfig = cfg} <- liftIO (readIORef contextRef)
    outputText (bold "Data types:")
    mapM_
        (\(ident, info) -> outputSignature cfg (ident, dataUniverse info))
        (Map.toList (contextData ctx))
    outputText (bold "Symbols:")
    mapM_ (outputSignature cfg) (filter (not . isInternalName . fst) (Map.toList (contextTypes ctx)))

outputSignature :: PrettyConfig -> (Identifier, Expression) -> InputT IO ()
outputSignature cfg (ident, ty) =
    outputText ("  " <> prettyIdentifier ident <> " :: " <> prettyExpressionWith cfg ty)

runShellCommand :: String -> IO ()
runShellCommand cmd = do
    cmdResult <- Exception.try (Process.callCommand cmd) :: IO (Either Exception.IOException ())
    case cmdResult of
        Left err -> TextIO.putStrLn (red "✗ " <> "Shell error: " <> Text.pack (show err))
        Right () -> pure ()
