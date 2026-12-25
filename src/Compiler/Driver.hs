{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-07
-- modified: 2026-12-25

module Compiler.Driver
    ( EmitTarget (..)
    , CompileOptions (..)
    , CompileSummary (..)
    , CompileError (..)
    , parseCompileOptions
    , prepareCompilation
    , compileFile
    , compileFileWith
    , emitTargetName
    ) where

import AST (Expression (..), Identifier (..), PrimType (..), Visibility (..))
import Compiler.Codegen.LLVM (LLVMError, renderLLVM)
import Compiler.LCNF (CModule (..))
import Compiler.LCNF.Calls (CallPassError, prepareCalls)
import Compiler.LCNF.ClosureConvert (ClosureConvertError, closureConvert)
import Compiler.LCNF.CaseOfCase (CaseOfCaseError, caseOfCaseLCNF)
import Compiler.LCNF.DeadArgs (DeadArgumentError, eliminateDeadArguments)
import Compiler.LCNF.Inline (InlineError, inlineLCNF)
import Compiler.LCNF.Lower (LowerError, lowerLIR)
import Compiler.LCNF.Ownership (OwnershipError, insertReferenceCounts)
import Compiler.LCNF.Pretty (renderCModule)
import Compiler.LCNF.Reachable (ReachabilityError, retainReachable)
import Compiler.LCNF.Simplify (SimplifyError, simplifyLCNF)
import Compiler.LCNF.Specialize (SpecializeError, specializeDictionaries)
import Compiler.LCNF.WorkerWrapper (WorkerWrapperError, workerWrapperLCNF)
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
import Paths_ambiguos (getDataFileName)
import System.Directory (doesDirectoryExist, doesFileExist, findExecutable, getTemporaryDirectory, removeFile, renameFile)
import System.Exit (ExitCode (..))
import System.FilePath (replaceExtension, takeDirectory)
import System.IO (hClose, openTempFile)
import System.Process (proc, readCreateProcessWithExitCode)
import TypeChecker (Context (..), Goal, emptyContext, freshContext)

data EmitTarget = EmitLIR | EmitLCNF | EmitClosedLCNF | EmitLLVM | EmitNative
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
    | CompileOwnershipError !OwnershipError
    | CompileSimplifyError !SimplifyError
    | CompileInlineError !InlineError
    | CompileDeadArgumentError !DeadArgumentError
    | CompileCaseOfCaseError !CaseOfCaseError
    | CompileWorkerWrapperError !WorkerWrapperError
    | CompileSpecializeError !SpecializeError
    | CompileCodegenError !LLVMError
    | CompileInvalidMainType !(Maybe Expression)
    | CompileNativeToolMissing !Text
    | CompileNativeLinkError !Text
    | CompileWriteError !FilePath !Text
    deriving (Eq, Show)

emitTargetName :: EmitTarget -> Text
emitTargetName target = case target of
    EmitLIR -> "LIR"
    EmitLCNF -> "LCNF"
    EmitClosedLCNF -> "closed LCNF"
    EmitLLVM -> "LLVM"
    EmitNative -> "native executable"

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
                Just _ -> Left ("conflicting emit flag " <> Text.pack flag <> "; choose one of --emit-lir, --emit-lcnf, --emit-closed-lcnf, --emit-ll, --emit-exe")
                Nothing -> go state{parsedTarget = Just target} rest
            | take 1 flag == "-" -> Left ("unknown option " <> Text.pack flag)
            | otherwise -> go state{parsedInputs = parsedInputs state ++ [flag]} rest
    emitFlags = [("--emit-lir", EmitLIR), ("--emit-lcnf", EmitLCNF), ("--emit-closed-lcnf", EmitClosedLCNF), ("--emit-ll", EmitLLVM), ("--emit-exe", EmitNative)]
    finish state = case parsedInputs state of
        [] -> Left "missing input file"
        [input] -> Right (CompileOptions input (parsedOutput state) (fromMaybe EmitNative (parsedTarget state)))
        _ -> Left "expected exactly one input file"

-- | load and check the module to compile, with the settings of the given context.
loadFrontend :: Context -> CompileOptions -> IO (Either CompileError Context)
loadFrontend settings options = do
    result <- Module.loadModuleWithGoals (freshContext settings) (compileInput options)
    pure $ case result of
        Left moduleError -> Left (CompileModuleError moduleError)
        Right (_, goals@(_ : _)) -> Left (CompileUnsolvedGoals goals)
        Right (context, []) -> Right context

-- | Runs the verified frontend only; the planned output is not written.
prepareCompilation :: CompileOptions -> IO (Either CompileError CompileSummary)
prepareCompilation options = do
    frontend <- loadFrontend emptyContext options
    pure $ do
        context <- frontend
        Right
            CompileSummary
                { summaryInput = compileInput options
                , summaryOutput = compileOutput options
                , summaryTarget = compileTarget options
                , summaryDefinitionCount = Map.size (contextValues context)
                }

-- | Compiles to the selected stage. LIR, LCNF and LLVM are written as text;
-- the native target also links a standalone executable with clang.
compileFile :: CompileOptions -> IO (Either CompileError CompileSummary)
compileFile = compileFileWith emptyContext

-- | the same with the settings of the given context, such as the step budget of the core.
compileFileWith :: Context -> CompileOptions -> IO (Either CompileError CompileSummary)
compileFileWith settings options = do
    frontend <- loadFrontend settings options
    case frontend of
        Left failure -> pure (Left failure)
        Right context -> case compileTarget options of
            EmitLIR -> emit "lir" (fmap lirArtifact (validatedLIR context))
            EmitLCNF -> emit "lcnf" (validatedLIR context >>= loweredLCNF >>= Right . lcnfArtifact)
            EmitClosedLCNF ->
                emit "closed.lcnf" (validatedLIR context >>= loweredLCNF >>= optimizedLCNF >>= Right . lcnfArtifact)
            EmitLLVM -> emit "ll" (retainedMain context >>= llvmArtifact)
            EmitNative -> do
                destination <- nativeDestination options
                case destination of
                    Left failure -> pure (Left failure)
                    Right (path, directory) -> case checkMainType context >> (retainedMain context >>= llvmArtifact) of
                        Left failure -> pure (Left failure)
                        Right (llvm, count) -> linkNative options path directory llvm count
  where
    validatedLIR context = do
        lmodule <- either (Left . CompileErasureErrors) Right (eraseContext context)
        either (Left . CompileLintErrors) Right (lintModule lmodule)
        pure lmodule
    lirArtifact lmodule = (renderLModule lmodule, Map.size (lmoduleDeclarations lmodule))
    loweredLCNF lmodule = either (Left . CompileLowerError) Right (lowerLIR lmodule)
    closedLCNF cmodule = either (Left . CompileClosureError) Right (closureConvert cmodule)
    preparedLCNF cmodule = either (Left . CompileCallError) Right (prepareCalls cmodule)
    simplifiedLCNF cmodule = either (Left . CompileSimplifyError) (Right . fst) (simplifyLCNF cmodule)
    inlinedLCNF cmodule = either (Left . CompileInlineError) (Right . fst) (inlineLCNF cmodule)
    specializedLCNF cmodule =
        either (Left . CompileSpecializeError) (Right . fst) (specializeDictionaries cmodule)
    workersLCNF cmodule =
        either (Left . CompileWorkerWrapperError) (Right . fst) (workerWrapperLCNF cmodule)
    caseJoinsLCNF cmodule =
        either (Left . CompileCaseOfCaseError) (Right . fst) (caseOfCaseLCNF cmodule)
    deadArgumentLCNF cmodule =
        either (Left . CompileDeadArgumentError) (Right . fst) (eliminateDeadArguments cmodule)
    optimizedLCNF cmodule =
        closedLCNF cmodule
            >>= simplifiedLCNF
            >>= preparedLCNF
            >>= specializedLCNF
            >>= workersLCNF
            >>= inlinedLCNF
            >>= simplifiedLCNF
            >>= preparedLCNF
            >>= simplifiedLCNF
            >>= caseJoinsLCNF
            >>= simplifiedLCNF
            >>= deadArgumentLCNF
            >>= simplifiedLCNF
    reachableLCNF cmodule = either (Left . CompileReachabilityError) Right (retainReachable [Identifier "main"] cmodule)
    countedLCNF cmodule = either (Left . CompileOwnershipError) Right (insertReferenceCounts cmodule)
    retainedMain context = validatedLIR context >>= loweredLCNF >>= optimizedLCNF >>= reachableLCNF >>= countedLCNF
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

-- | A native program's entry point must be an IO action.
checkMainType :: Context -> Either CompileError ()
checkMainType context = case Map.lookup (Identifier "main") (contextTypes context) of
    Nothing -> Left (CompileInvalidMainType Nothing)
    Just ty -> case stripLocation ty of
        Application Explicit function _
            | isIO (stripLocation function) -> Right ()
        other -> Left (CompileInvalidMainType (Just other))
  where
    isIO expression = case expression of
        Variable (Identifier "IO") -> True
        PrimType PTIO -> True
        _ -> False

stripLocation :: Expression -> Expression
stripLocation expression = case expression of
    Located _ inner -> stripLocation inner
    _ -> expression

-- | The packaged runtime file: the installed data directory first, then the
-- repository layout, which is what a build-tree run uses.
runtimeFile :: FilePath -> IO (Maybe FilePath)
runtimeFile name = do
    installed <- getDataFileName ("rts/" ++ name)
    firstExisting [installed, "rts/" ++ name]
  where
    firstExisting [] = pure Nothing
    firstExisting (candidate : rest) = do
        exists <- doesFileExist candidate
        if exists then pure (Just candidate) else firstExisting rest

-- | The native output path and its parent directory. The destination is
-- validated before any compilation work: it must not be the input file and
-- its directory must already exist.
nativeDestination :: CompileOptions -> IO (Either CompileError (FilePath, FilePath))
nativeDestination options = do
    let path = fromMaybe (replaceExtension (compileInput options) "") (compileOutput options)
        directory = let parent = takeDirectory path in if null parent then "." else parent
    directoryExists <- doesDirectoryExist directory
    pure $
        if path == compileInput options
            then Left (CompileWriteError path "the output would overwrite the input file")
            else
                if directoryExists
                    then Right (path, directory)
                    else Left (CompileWriteError path "the output directory does not exist")

-- | Links LLVM text with the packaged launcher and runtime into an executable.
-- The artifact is linked under a temporary name beside its destination and
-- moved into place only after a successful link.
linkNative :: CompileOptions -> FilePath -> FilePath -> Text -> Int -> IO (Either CompileError CompileSummary)
linkNative options path directory llvm count = do
    compiler <- findExecutable "clang"
    launcher <- runtimeFile "amb_main.c"
    runtime <- runtimeFile "amb_rts.c"
    header <- runtimeFile "amb_rts.h"
    case (compiler, launcher, runtime, header) of
        (Nothing, _, _, _) -> pure (Left (CompileNativeToolMissing "clang"))
        (Just clang, Just launcherPath, Just runtimePath, Just headerPath) -> do
            attempt <- Exception.try (linkWith clang launcherPath runtimePath (takeDirectory headerPath))
            pure $ case attempt of
                Left failure -> Left (CompileWriteError path (Text.pack (show (failure :: Exception.IOException))))
                Right (Left linkFailure) -> Left linkFailure
                Right (Right ()) ->
                    Right
                        CompileSummary
                            { summaryInput = compileInput options
                            , summaryOutput = Just path
                            , summaryTarget = EmitNative
                            , summaryDefinitionCount = count
                            }
        _ -> pure (Left (CompileNativeToolMissing "the packaged runtime files (rts/amb_main.c, rts/amb_rts.c, rts/amb_rts.h)"))
  where
    linkWith clang launcherPath runtimePath includeDirectory = do
        temporary <- getTemporaryDirectory
        Exception.bracket (openTempFile temporary "ambiguos-native.ll") (\(file, handle) -> hClose handle >> removeIfPresent file) $ \(irPath, irHandle) -> do
            hClose irHandle
            TextIO.writeFile irPath llvm
            Exception.bracket (reserveName directory) removeIfPresent $ \outputPath -> do
                (code, out, err) <-
                    readCreateProcessWithExitCode
                        (proc clang ["-O2", "-I", includeDirectory, launcherPath, runtimePath, irPath, "-lm", "-o", outputPath])
                        ""
                case code of
                    ExitSuccess -> do
                        renameFile outputPath path
                        pure (Right ())
                    ExitFailure _ -> pure (Left (CompileNativeLinkError (Text.pack (out ++ err))))
    -- A unique name beside the destination; clang creates the file itself so
    -- the executable bits come from the linker.
    reserveName parent = do
        (file, handle) <- openTempFile parent ".ambiguos-link"
        hClose handle
        removeFile file
        pure file
    removeIfPresent file = do
        exists <- doesFileExist file
        if exists then removeFile file else pure ()
