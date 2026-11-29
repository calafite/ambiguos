{-# LANGUAGE OverloadedStrings #-}

module Repl.Display (
    bold,
    dim,
    green,
    magenta,
    red,
    yellow,
    printWelcomeBanner,
    outputText,
    outputError,
    outputInferredType,
    outputGoals,
    warningGoalsHeading
  ) where

import Control.Monad (unless)
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import AST (Expression)
import Pretty (PrettyConfig, prettyExpressionWith)
import System.Console.Haskeline (InputT, outputStr, outputStrLn)
import TypeChecker (Goal, renderGoals)

bold, dim, green, magenta, red, yellow :: Text -> Text
bold t = "\ESC[1m" <> t <> "\ESC[0m"
dim t = "\ESC[2m" <> t <> "\ESC[0m"
green t = "\ESC[32m" <> t <> "\ESC[0m"
magenta t = "\ESC[35m" <> t <> "\ESC[0m"
red t = "\ESC[31m" <> t <> "\ESC[0m"
yellow t = "\ESC[33m" <> t <> "\ESC[0m"

printWelcomeBanner :: IO ()
printWelcomeBanner = do
    TextIO.putStrLn ("\n" <> bold (magenta "Ambiguos") <> " " <> dim "v0.1.0" <> " — " <> dim "Formal Verification System")
    TextIO.putStrLn (dim "Calculus of Constructions with Martin-Löf Identity")
    TextIO.putStrLn (dim "Commands: <name> = <term> | data <name> ... | :load <file> | :add <file> | :reload | :type <expr> | :info <ident> | :browse | :goals | :set +/-implicits | :paste | :!<command> | :help | quit\n")

outputText :: Text -> InputT IO ()
outputText = outputStrLn . Text.unpack

outputError :: Text -> InputT IO ()
outputError message = outputText (red "✗ " <> message)

outputInferredType :: PrettyConfig -> Expression -> InputT IO ()
outputInferredType cfg normType =
    outputText ("  " <> dim ":" <> " " <> magenta (prettyExpressionWith cfg normType))

outputGoals :: Text -> [Goal] -> InputT IO ()
outputGoals heading goals =
    unless (null goals) $ do
        outputText heading
        outputStr (Text.unpack (renderGoals goals))

warningGoalsHeading :: Text
warningGoalsHeading = yellow "⚠" <> " Unsolved goal(s):"
