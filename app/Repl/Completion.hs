{-# LANGUAGE OverloadedStrings #-}

module Repl.Completion (
    replCompletion
  ) where

import AST (Identifier (..))
import Control.Monad.IO.Class (liftIO)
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
replCompletion contextRef = Haskeline.completeWord Nothing " \t(){}[];:" $ \word -> do
    ReplState{replContext = ctx} <- liftIO (readIORef contextRef)
    let allCandidates = map Text.unpack (userDefinitions ctx ++ builtins)
    pure [simpleCompletion c | c <- allCandidates, List.isPrefixOf word c]

userDefinitions :: Context -> [Text]
userDefinitions ctx = map unIdentifier (Map.keys (contextTypes ctx) ++ Map.keys (contextData ctx))

builtins :: [Text]
builtins = languageKeywords ++ commandKeywords ++ fixityKeywords

languageKeywords :: [Text]
languageKeywords =
    [ "partial"
    , "data"
    , "where"
    , "case"
    , "of"
    , "let"
    , "in"
    , "Type"
    , "Nat"
    , "Zero"
    , "Succ"
    , "Id"
    , "refl"
    , "J"
    , "Void"
    , "abort"
    ]

commandKeywords :: [Text]
commandKeywords = concatMap commandNames replCommands

fixityKeywords :: [Text]
fixityKeywords =
    [ "infixl"
    , "infixr"
    , "infix"
    ]
