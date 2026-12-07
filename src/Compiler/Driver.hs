{-# LANGUAGE OverloadedStrings #-}

module Compiler.Driver
    ( EmitTarget (..)
    , CompileOptions (..)
    , CompileSummary (..)
    , CompileError (..)
    , parseCompileOptions
    , prepareCompilation
    , emitTargetName
    ) where

import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Module
import TypeChecker (Context (..), Goal, emptyContext)

data EmitTarget = EmitLIR | EmitLCNF | EmitLLVM
    deriving (Eq, Show)

data CompileOptions = CompileOptions
    { compileInput :: !FilePath
    , compileOutput :: !(Maybe FilePath)
    , compileTarget :: !EmitTarget
    }
    deriving (Eq, Show)

data CompileSummary = CompileSummary
    { summaryInput :: !FilePath
    , summaryOutput :: !(Maybe FilePath)
    , summaryTarget :: !EmitTarget
    , summaryDefinitionCount :: !Int
    }
    deriving (Eq, Show)

data CompileError
    = CompileModuleError !Module.ModuleError
    | CompileUnsolvedGoals ![Goal]
    deriving (Eq, Show)

emitTargetName :: EmitTarget -> Text
emitTargetName target = case target of
    EmitLIR -> "LIR"
    EmitLCNF -> "LCNF"
    EmitLLVM -> "LLVM"

data ParseState = ParseState
    { parsedInputs :: [FilePath]
    , parsedOutput :: Maybe FilePath
    , parsedTarget :: Maybe EmitTarget
    }

parseCompileOptions :: [String] -> Either Text CompileOptions
parseCompileOptions = go (ParseState [] Nothing Nothing)
  where
    go state arguments = case arguments of
        [] -> finish state
        "-o" : rest -> case (rest, parsedOutput state) of
            (_, Just _) -> Left "duplicate -o; give the output path once"
            ([], _) -> Left "missing path after -o"
            (path : more, Nothing)
                | take 1 path == "-" -> Left "missing path after -o"
                | otherwise -> go state{parsedOutput = Just path} more
        flag : rest
            | Just target <- lookup flag emitFlags -> case parsedTarget state of
                Just _ -> Left ("conflicting emit flag " <> Text.pack flag <> "; choose one of --emit-lir, --emit-lcnf, --emit-ll")
                Nothing -> go state{parsedTarget = Just target} rest
            | take 1 flag == "-" -> Left ("unknown option " <> Text.pack flag)
            | otherwise -> go state{parsedInputs = parsedInputs state ++ [flag]} rest
    emitFlags = [("--emit-lir", EmitLIR), ("--emit-lcnf", EmitLCNF), ("--emit-ll", EmitLLVM)]
    finish state = case parsedInputs state of
        [] -> Left "missing input file"
        [input] -> Right (CompileOptions input (parsedOutput state) (fromMaybe EmitLLVM (parsedTarget state)))
        _ -> Left "expected exactly one input file"

-- | Runs the verified frontend only; the planned output is not written.
prepareCompilation :: CompileOptions -> IO (Either CompileError CompileSummary)
prepareCompilation options = do
    result <- Module.loadModuleWithGoals emptyContext (compileInput options)
    pure $ case result of
        Left moduleError -> Left (CompileModuleError moduleError)
        Right (_, goals@(_ : _)) -> Left (CompileUnsolvedGoals goals)
        Right (context, []) ->
            Right
                CompileSummary
                    { summaryInput = compileInput options
                    , summaryOutput = compileOutput options
                    , summaryTarget = compileTarget options
                    , summaryDefinitionCount = Map.size (contextValues context)
                    }
