{-# LANGUAGE OverloadedStrings #-}

module Compiler.Driver
    ( EmitTarget (..)
    , CompileOptions (..)
    , CompileSummary (..)
    , CompileError (..)
    , parseCompileOptions
    , prepareCompilation
    , compileFile
    , emitTargetName
    ) where

import Compiler.Codegen.LLVM (LLVMError, renderLLVM)
import Compiler.LCNF (CModule (..))
import Compiler.LCNF.Calls (CallPassError, prepareCalls)
import Compiler.LCNF.ClosureConvert (ClosureConvertError, closureConvert)
import Compiler.LCNF.Lower (LowerError, lowerLIR)
import Compiler.LCNF.Pretty (renderCModule)
import Compiler.LCNF.Reachable (ReachabilityError, retainReachable)
import AST (Identifier (..))
import Compiler.LIR (LModule (..))
import Compiler.LIR.Erase (EraseError, eraseContext)
import Compiler.LIR.Lint (LintError, lintModule)
import Compiler.LIR.Pretty (renderLModule)
import qualified Control.Exception as Exception
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import qualified Module
import System.FilePath (replaceExtension)
import TypeChecker (Context (..), Goal, emptyContext)

data EmitTarget = EmitLIR | EmitLCNF | EmitClosedLCNF | EmitLLVM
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
    | CompileErasureErrors ![EraseError]
    | CompileLintErrors ![LintError]
    | CompileLowerError !LowerError
    | CompileClosureError !ClosureConvertError
    | CompileCallError !CallPassError
    | CompileReachabilityError !ReachabilityError
    | CompileCodegenError !LLVMError
    | CompileBackendUnavailable !EmitTarget
    | CompileWriteError !FilePath !Text
    deriving (Eq, Show)

emitTargetName :: EmitTarget -> Text
emitTargetName target = case target of
    EmitLIR -> "LIR"
    EmitLCNF -> "LCNF"
    EmitClosedLCNF -> "closed LCNF"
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
                Just _ -> Left ("conflicting emit flag " <> Text.pack flag <> "; choose one of --emit-lir, --emit-lcnf, --emit-closed-lcnf, --emit-ll")
                Nothing -> go state{parsedTarget = Just target} rest
            | take 1 flag == "-" -> Left ("unknown option " <> Text.pack flag)
            | otherwise -> go state{parsedInputs = parsedInputs state ++ [flag]} rest
    emitFlags = [("--emit-lir", EmitLIR), ("--emit-lcnf", EmitLCNF), ("--emit-closed-lcnf", EmitClosedLCNF), ("--emit-ll", EmitLLVM)]
    finish state = case parsedInputs state of
        [] -> Left "missing input file"
        [input] -> Right (CompileOptions input (parsedOutput state) (fromMaybe EmitLLVM (parsedTarget state)))
        _ -> Left "expected exactly one input file"

loadFrontend :: CompileOptions -> IO (Either CompileError Context)
loadFrontend options = do
    result <- Module.loadModuleWithGoals emptyContext (compileInput options)
    pure $ case result of
        Left moduleError -> Left (CompileModuleError moduleError)
        Right (_, goals@(_ : _)) -> Left (CompileUnsolvedGoals goals)
        Right (context, []) -> Right context

-- | Runs the verified frontend only; the planned output is not written.
prepareCompilation :: CompileOptions -> IO (Either CompileError CompileSummary)
prepareCompilation options = do
    frontend <- loadFrontend options
    pure $ do
        context <- frontend
        Right
            CompileSummary
                { summaryInput = compileInput options
                , summaryOutput = compileOutput options
                , summaryTarget = compileTarget options
                , summaryDefinitionCount = Map.size (contextValues context)
                }

-- | Compiles to the selected stage. LIR and LCNF are written as text; LLVM
-- reports that it is unavailable and writes nothing.
compileFile :: CompileOptions -> IO (Either CompileError CompileSummary)
compileFile options = do
    frontend <- loadFrontend options
    case frontend of
        Left failure -> pure (Left failure)
        Right context -> case compileTarget options of
            EmitLIR -> emit "lir" (fmap lirArtifact (validatedLIR context))
            EmitLCNF -> emit "lcnf" (validatedLIR context >>= loweredLCNF >>= Right . lcnfArtifact)
            EmitClosedLCNF ->
                emit "closed.lcnf" (validatedLIR context >>= loweredLCNF >>= closedLCNF >>= preparedLCNF >>= Right . lcnfArtifact)
            EmitLLVM -> emit "ll" (validatedLIR context >>= loweredLCNF >>= closedLCNF >>= preparedLCNF >>= reachableLCNF >>= llvmArtifact)
  where
    validatedLIR context = do
        lmodule <- either (Left . CompileErasureErrors) Right (eraseContext context)
        either (Left . CompileLintErrors) Right (lintModule lmodule)
        pure lmodule
    lirArtifact lmodule = (renderLModule lmodule, Map.size (lmoduleDeclarations lmodule))
    loweredLCNF lmodule = either (Left . CompileLowerError) Right (lowerLIR lmodule)
    closedLCNF cmodule = either (Left . CompileClosureError) Right (closureConvert cmodule)
    preparedLCNF cmodule = either (Left . CompileCallError) Right (prepareCalls cmodule)
    reachableLCNF cmodule = either (Left . CompileReachabilityError) Right (retainReachable [Identifier "main"] cmodule)
    llvmArtifact cmodule = do
        rendered <- either (Left . CompileCodegenError) Right (renderLLVM cmodule)
        pure (rendered, Map.size (cmoduleDeclarations cmodule))
    lcnfArtifact cmodule = (renderCModule cmodule, Map.size (cmoduleDeclarations cmodule))
    emit extension artifact = case artifact of
        Left failure -> pure (Left failure)
        Right (rendered, count) -> do
            let path = fromMaybe (replaceExtension (compileInput options) extension) (compileOutput options)
            written <- Exception.try (TextIO.writeFile path rendered)
            pure $ case written of
                Left failure -> Left (CompileWriteError path (Text.pack (show (failure :: Exception.IOException))))
                Right () ->
                    Right
                        CompileSummary
                            { summaryInput = compileInput options
                            , summaryOutput = Just path
                            , summaryTarget = compileTarget options
                            , summaryDefinitionCount = count
                            }
