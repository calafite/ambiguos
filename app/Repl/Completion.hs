{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-29
-- modified: 2026-12-23

module Repl.Completion (
    replCompletion,
    completionCandidates,
    isFilenameCompletion
  ) where

import AST (Identifier (..), isInternalName)
import Control.Monad.IO.Class (liftIO)
import Data.Char (isSpace)
import Data.IORef (IORef, readIORef)
import qualified Data.List as List
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text
import Repl.Commands (ReplCommand (..), replCommands)
import Repl.State (ReplState (..))
import System.Console.Haskeline (simpleCompletion)
import qualified System.Console.Haskeline as Haskeline
import TypeChecker (Context (..))

replCompletion :: IORef ReplState -> Haskeline.CompletionFunc IO
replCompletion contextRef input@(leftOfCursor, _) = do
    state <- liftIO (readIORef contextRef)
    let currentWord = wordBeforeCursor leftOfCursor
        prefixBeforeWord = take (length leftOfCursor - length currentWord) leftOfCursor
    if isFilenameCompletion prefixBeforeWord
        then Haskeline.completeFilename input
        else
            Haskeline.completeWord Nothing " \t(){}[];" (\word ->
                pure (map simpleCompletion (completionCandidates state leftOfCursor word))) input

completionCandidates :: ReplState -> String -> String -> [String]
completionCandidates state leftOfCursor currentWord
    | all isSpace prefixBeforeWord && List.isPrefixOf ":" currentWord =
        matching currentWord (map Text.unpack colonCommands)
    | isFilenameCompletion prefixBeforeWord = []
    | otherwise =
        matching currentWord (List.nub (map Text.unpack (userDefinitions context ++ builtins ++ startLineBuiltins)))
  where
    context = replContext state
    prefixBeforeWord = take (length leftOfCursor - length currentWord) leftOfCursor
    matching prefix = filter (List.isPrefixOf prefix)
    startLineBuiltins = [ "quit" | all isSpace prefixBeforeWord ]

wordBeforeCursor :: String -> String
wordBeforeCursor = reverse . takeWhile (not . (`elem` (" \t(){}[];" :: String))) . reverse

isFilenameCompletion :: String -> Bool
isFilenameCompletion prefix = case dropWhile isSpace prefix of
    ':' : rest ->
        let (command, arguments) = break isSpace (':' : rest)
         in command `elem` [":load", ":add", ":l", ":a"]
                && not (null arguments)
                && all isSpace arguments
    _ -> False

userDefinitions :: Context -> [Text]
userDefinitions ctx = map unIdentifier (filter (not . isInternalName) (Map.keys (contextTypes ctx) ++ Map.keys (contextData ctx)))

builtins :: [Text]
builtins = languageKeywords ++ fixityKeywords

languageKeywords :: [Text]
languageKeywords =
    [ "module"
    , "import"
    , "qualified"
    , "as"
    , "hiding"
    , "partial"
    , "data"
    , "type"
    , "record"
    , "class"
    , "instance"
    , "where"
    , "case"
    , "of"
    , "let"
    , "in"
    , "if"
    , "then"
    , "else"
    , "do"
    , "IO"
    , "Type"
    , "Nat"
    , "Zero"
    , "Succ"
    , "Id"
    , "Refl"
    , "J"
    , "Void"
    , "abort"
    , "Quot"
    , "Quot.mk"
    , "Quot.lift"
    , "Quot.ind"
    , "Quot.sound"
    ]

colonCommands :: [Text]
colonCommands =
    [ name
    | command <- replCommands
    , name <- commandNames command
    , Text.isPrefixOf ":" name
    ]

fixityKeywords :: [Text]
fixityKeywords =
    [ "infixl"
    , "infixr"
    , "infix"
    ]
