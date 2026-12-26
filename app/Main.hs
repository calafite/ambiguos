{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- author: Walter Linhares
-- created: 2026-10-31
-- modified: 2026-12-25

module Main (main) where

import AST (Expression (..), Identifier (..), PrimType (..), Statement (..), Visibility (..), identifierForBindingKey)
import qualified Compiler.Driver as Compiler
import Compiler.LIR.Erase (EraseError, describeProgramLimit)
import qualified Control.Exception as Exception
import Control.Monad (forM_, unless, void)
import Core.Budget (budgetOption, takeBudget)
import Core.Gate (axiomUses, verifyCoreContext)
import Data.IORef (IORef, newIORef)
import qualified Data.List as List
import qualified Data.Map.Strict as Map
import Data.Maybe (isNothing, mapMaybe)
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import Evaluation (evaluate, evaluateWeakHeadNormalForm, executeIO, normalize)
import qualified Module
import Parser (defaultFixityEnv, parseImportsWith)
import Pretty (
    formatProgram,
    prettyExpression,
    prettyIdentifier,
 )
import Repl.Commands (CommandOutcome (..), ReplCommand (..), findCommand)
import Repl.Completion (replCompletion)
import Repl.Display (bold, dim, green, magenta, red)
import Repl.Input (readMultiLine)
import Repl.Load (loadFileFrom, renderModuleErrorWithSource)
import Repl.State (ReplState (..), emptyReplState, withLoadedFile)
import Repl.Statement (processStatement)
import System.Console.Haskeline (
    InputT,
    Settings (..),
    getInputLine,
    outputStrLn,
    runInputT,
 )
import qualified System.Directory as Directory
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hIsTerminalDevice, stdout)
import TypeChecker (
    Context (..),
    Goal (..),
    emptyContext,
    renderGoals,
    renderTypeDiagnostic,
    synthesize,
 )
import TypeChecker.RunEnvironment (runtimeEnvironment)

main :: IO ()
main = do
    args <- getArgs
    case takeBudget args of
        Left message -> TextIO.putStrLn (red "✗ " <> message) >> TextIO.putStrLn usage >> exitFailure
        Right (budget, commandArgs) -> runCommand emptyContext{contextCoreBudget = budget} commandArgs

-- | run the command that the arguments name, over an empty context with the settings of the user.
runCommand :: Context -> [String] -> IO ()
runCommand startContext args =
    case args of
        [] -> do
            printWelcomeBanner
            runReplWithHaskeline startState
        ["--help"] -> TextIO.putStrLn usage
        "check" : checkArgs ->
            let (flags, filePaths) = List.partition (List.isPrefixOf "--") checkArgs
                unknownFlags = filter (`notElem` ["--core", "--trust"]) flags
                verifyCore = "--core" `elem` flags
                showTrust = "--trust" `elem` flags
             in if not (null unknownFlags) || null filePaths
                    then TextIO.putStrLn usage >> exitFailure
                    else do
                        terminal <- hIsTerminalDevice stdout
                        results <- mapM (checkFile startContext terminal verifyCore showTrust) filePaths
                        if and results then pure () else exitFailure
        "compile" : compileArgs -> runCompileCommand startContext compileArgs
        ["format", filePath] -> formatFile filePath
        ["run", filePath] -> runProgramFile startContext filePath
        [filePath] -> do
            TextIO.putStrLn (dim "●" <> " Verifying " <> bold (Text.pack filePath) <> dim "...")
            result <- loadFileFrom startContext filePath
            case result of
                Just contextWithFile -> do
                    TextIO.putStrLn ("\n" <> bold (magenta "Ambiguos") <> dim " interactive REPL ready.")
                    TextIO.putStrLn (dim "Type expressions or 'quit' to exit.\n")
                    runReplWithHaskeline (withLoadedFile filePath contextWithFile startState)
                Nothing -> do
                    TextIO.putStrLn (red "✗ " <> "Verification aborted.")
                    exitFailure
        _ -> do
            TextIO.putStrLn usage
            exitFailure
  where
    startState = emptyReplState{replContext = startContext}

usage :: Text
usage =
    Text.unlines
        [ "Usage:"
        , "  ambiguos [file.amb]              start the REPL (optionally loading a file)"
        , "  ambiguos check [--core] [--trust] <file.amb>...  typecheck files (with optional core verification and trust footprint) without starting the REPL"
        , "  ambiguos compile <file.amb> [-o out] [--emit-exe|--emit-ll|--emit-lir|--emit-lcnf|--emit-closed-lcnf]"
        , "                                   by default (--emit-exe) builds a native executable for main :: IO a"
        , "                                   (needs clang); --emit-ll writes LLVM 21 IR for main;"
        , "                                   --emit-lir, --emit-lcnf and --emit-closed-lcnf write textual IR stages"
        , "  ambiguos format <file.amb>       print formatted source to stdout"
        , "  ambiguos run <file.amb>          typecheck and execute main :: IO a"
        , "  ambiguos --help                  show this help"
        , ""
        , "Every command that checks a program takes " <> Text.pack budgetOption <> " <n>, which lets the core spend n steps on one comparison."
        , "Formatting drops comments because comments are not preserved in the syntax tree."
        ]

{- | prints erasure failures: a refusal caused by the program gets a plain
explanation, and anything else is reported as an internal validation failure.
-}
printErasureFailures :: [EraseError] -> IO ()
printErasureFailures errors = do
    mapM_ (TextIO.putStrLn . (red "✗ " <>)) (List.nub (mapMaybe describeProgramLimit errors))
    let internal = filter (isNothing . describeProgramLimit) errors
    unless (null internal) $ do
        TextIO.putStrLn (red "✗ " <> "compiler internal validation failure: erasure rejected the program:")
        mapM_ (TextIO.putStrLn . ("  " <>) . Text.pack . show) internal

runCompileCommand :: Context -> [String] -> IO ()
runCompileCommand startContext compileArgs = case Compiler.parseCompileOptions compileArgs of
    Left message -> do
        TextIO.putStrLn (red "✗ " <> message)
        TextIO.putStrLn usage
        exitFailure
    Right options -> do
        terminal <- hIsTerminalDevice stdout
        result <- Compiler.compileFileWith startContext options
        case result of
            Left (Compiler.CompileModuleError err) -> do
                rendered <- renderModuleErrorWithSource (Compiler.compileInput options) err
                TextIO.putStrLn (red "✗ " <> rendered)
                exitFailure
            Left (Compiler.CompileUnsolvedGoals goals) -> do
                printUnsolvedGoals terminal (Compiler.compileInput options) goals
                exitFailure
            Left (Compiler.CompileErasureErrors errors) -> do
                printErasureFailures errors
                exitFailure
            Left (Compiler.CompileLintErrors errors) -> do
                TextIO.putStrLn (red "✗ " <> "compiler internal validation failure: the generated LIR is malformed:")
                mapM_ (TextIO.putStrLn . ("  " <>) . Text.pack . show) errors
                exitFailure
            Left (Compiler.CompileLowerError failure) -> do
                TextIO.putStrLn (red "✗ " <> "compiler internal validation failure: LCNF lowering rejected the program:")
                TextIO.putStrLn ("  " <> Text.pack (show failure))
                exitFailure
            Left (Compiler.CompileClosureError failure) -> do
                TextIO.putStrLn (red "✗ " <> "compiler internal validation failure: closure conversion rejected the program:")
                TextIO.putStrLn ("  " <> Text.pack (show failure))
                exitFailure
            Left (Compiler.CompileCallError failure) -> do
                TextIO.putStrLn (red "✗ " <> "compiler internal validation failure: call preparation rejected the program:")
                TextIO.putStrLn ("  " <> Text.pack (show failure))
                exitFailure
            Left (Compiler.CompileReachabilityError failure) -> do
                TextIO.putStrLn (red "✗ " <> "compiler entry-point validation failure: " <> Text.pack (show failure))
                exitFailure
            Left (Compiler.CompileSpecializeError failure) -> do
                TextIO.putStrLn (red "✗ " <> "compiler internal validation failure: dictionary specialization rejected the program: " <> Text.pack (show failure))
                exitFailure
            Left (Compiler.CompileCaseOfCaseError failure) -> do
                TextIO.putStrLn (red "✗ " <> "compiler internal validation failure: case-of-case rejected the program: " <> Text.pack (show failure))
                exitFailure
            Left (Compiler.CompileWorkerWrapperError failure) -> do
                TextIO.putStrLn (red "✗ " <> "compiler internal validation failure: worker specialization rejected the program: " <> Text.pack (show failure))
                exitFailure
            Left (Compiler.CompileDeadArgumentError failure) -> do
                TextIO.putStrLn (red "✗ " <> "compiler internal validation failure: dead-argument elimination rejected the program: " <> Text.pack (show failure))
                exitFailure
            Left (Compiler.CompileInlineError failure) -> do
                TextIO.putStrLn (red "✗ " <> "compiler internal validation failure: inlining rejected the program: " <> Text.pack (show failure))
                exitFailure
            Left (Compiler.CompileSimplifyError failure) -> do
                TextIO.putStrLn (red "✗ " <> "compiler internal validation failure: simplification rejected the program: " <> Text.pack (show failure))
                exitFailure
            Left (Compiler.CompileOwnershipError failure) -> do
                TextIO.putStrLn (red "✗ " <> "compiler internal validation failure: reference counting rejected the program: " <> Text.pack (show failure))
                exitFailure
            Left (Compiler.CompileCodegenError failure) -> do
                TextIO.putStrLn (red "✗ " <> "compiler backend validation failure: " <> Text.pack (show failure))
                exitFailure
            Left (Compiler.CompileInvalidMainType found) -> do
                TextIO.putStrLn
                    ( red "✗ "
                        <> "a native executable needs main :: IO a"
                        <> maybe " but the program defines no main" (\ty -> " but main has type " <> Text.pack (show ty)) found
                        <> "; use --emit-ll for a pure main"
                    )
                exitFailure
            Left (Compiler.CompileNativeToolMissing tool) -> do
                TextIO.putStrLn (red "✗ " <> "cannot build a native executable: " <> tool <> " was not found")
                exitFailure
            Left (Compiler.CompileNativeLinkError output) -> do
                TextIO.putStrLn (red "✗ " <> "linking the native executable failed:")
                TextIO.putStrLn output
                exitFailure
            Left (Compiler.CompileWriteError path reason) -> do
                TextIO.putStrLn (red "✗ " <> "could not write " <> Text.pack path <> ": " <> reason)
                exitFailure
            Right summary -> do
                TextIO.putStrLn
                    ( green "✓ "
                        <> Text.pack (Compiler.summaryInput summary)
                        <> ": "
                        <> Compiler.emitTargetName (Compiler.summaryTarget summary)
                        <> " ("
                        <> Text.pack (show (Compiler.summaryDefinitionCount summary))
                        <> " definitions) wrote "
                        <> maybe "nothing" Text.pack (Compiler.summaryOutput summary)
                    )

checkFile :: Context -> Bool -> Bool -> Bool -> FilePath -> IO Bool
checkFile startContext terminal verifyCore showTrust filePath = do
    moduleResult <- Module.loadModuleWithGoals startContext filePath
    case moduleResult of
        Left err -> do
            let prefix = if terminal then red "✗ " else "✗ "
            rendered <- renderModuleErrorWithSource filePath err
            TextIO.putStrLn (prefix <> rendered)
            pure False
        Right (ctx, goals)
            | null goals && not verifyCore -> do
                let prefix = if terminal then green "✓" else "✓"
                TextIO.putStrLn (prefix <> " " <> Text.pack filePath)
                whenTrust showTrust ctx
                pure True
            | null goals ->
                case verifyCoreContext ctx of
                    Right () -> do
                        let prefix = if terminal then green "✓" else "✓"
                        TextIO.putStrLn (prefix <> " " <> Text.pack filePath <> " (core verified)")
                        whenTrust showTrust ctx
                        pure True
                    Left msg -> do
                        let prefix = if terminal then red "✗ " else "✗ "
                        TextIO.putStrLn (prefix <> Text.pack filePath <> ": core verification failed: " <> msg)
                        pure False
            | otherwise -> do
                printUnsolvedGoals terminal filePath goals
                pure False
  where
    whenTrust False _ = pure ()
    whenTrust True ctx = printTrustFootprint ctx

{- | prints the axioms, partial constants and byRun facts a context depends on.
the number printed with a byRun fact is the count of steps of a run that evaluates
a global at every use, because only that count is the one the finite unrolling
bound is about; the smaller amount of work a sharing run does is not printed.
-}
printTrustFootprint :: Context -> IO ()
printTrustFootprint ctx = do
    let partials = [name | name <- Map.keys (contextPartialWitnesses ctx), Map.notMember name (contextAliases ctx)]
        facts = contextRunFacts ctx
        axioms = axiomUses ctx
    TextIO.putStrLn "Trust footprint:"
    if null axioms
        then TextIO.putStrLn "  axioms: (none)"
        else forM_ axioms $ \(axiom, users) -> do
            TextIO.putStrLn ("  axioms: " <> axiom <> ", used by " <> Text.pack (show (length users)) <> " definition(s):")
            mapM_ (\name -> TextIO.putStrLn ("    - " <> prettyIdentifier name)) users
    if null partials
        then TextIO.putStrLn "  partial constants: (none)"
        else do
            TextIO.putStrLn ("  partial constants (" <> Text.pack (show (length partials)) <> "):")
            mapM_ (\name -> TextIO.putStrLn ("    - " <> prettyIdentifier name)) partials
    if null facts
        then TextIO.putStrLn "  byRun facts: (none)"
        else do
            TextIO.putStrLn ("  byRun facts (" <> Text.pack (show (length facts)) <> "):")
            mapM_
                ( \(factName, boolExpr, stepsUsed) ->
                    TextIO.putStrLn
                        ( "    - "
                            <> prettyIdentifier factName
                            <> " (unshared steps = "
                            <> Text.pack (show stepsUsed)
                            <> ", k >= "
                            <> Text.pack (show (stepsUsed + 1))
                            <> "): "
                            <> prettyExpression boolExpr
                        )
                )
                facts

printUnsolvedGoals :: Bool -> FilePath -> [Goal] -> IO ()
printUnsolvedGoals terminal filePath goals =
    if terminal
        then do
            TextIO.putStrLn (red "✗ " <> Text.pack filePath <> ": unsolved goal(s):")
            TextIO.putStr (renderGoals goals)
        else
            mapM_ (TextIO.putStrLn . ("✗ " <>) . renderPlainGoal filePath) goals

renderPlainGoal :: FilePath -> Goal -> Text
renderPlainGoal filePath goal =
    let nameTag = case goalName goal of
            Just ident -> "?" <> prettyIdentifier ident
            Nothing -> "?" <> Text.pack (show (goalId goal))
        header = Text.pack filePath <> ": Unsolved goal " <> nameTag <> ":\n"
        target = "  Expected: " <> prettyExpression (goalExpected goal)
        locals =
            if null (goalLocals goal)
                then ""
                else
                    "\n  Context:\n"
                        <> Text.intercalate
                            "\n"
                            [ "    "
                                <> prettyIdentifier (identifierForBindingKey key)
                                <> " :: "
                                <> prettyExpression t
                                <> maybe "" (\val -> "  (= " <> prettyExpression val <> ")") (lookup key (goalRefinements goal))
                            | (key, t) <- reverse (goalLocals goal)
                            ]
        constraints =
            if null (goalConstraints goal)
                then ""
                else
                    "\n  Constraints:\n"
                        <> Text.intercalate
                            "\n"
                            [ "    {{" <> prettyExpression c <> "}}"
                            | c <- reverse (goalConstraints goal)
                            ]
     in header <> target <> locals <> constraints

formatFile :: FilePath -> IO ()
formatFile filePath = do
    parsed <- Module.parseModuleWithImports filePath
    case parsed of
        Left moduleError -> do
            terminal <- hIsTerminalDevice stdout
            let prefix = if terminal then red "✗ " else "✗ "
            rendered <- renderModuleErrorWithSource filePath moduleError
            TextIO.putStrLn (prefix <> rendered)
            exitFailure
        Right (importedFixities, statements) ->
            TextIO.putStrLn (formatProgram importedFixities statements)

runProgramFile :: Context -> FilePath -> IO ()
runProgramFile startContext filePath = do
    terminal <- hIsTerminalDevice stdout
    let errPrefix = if terminal then red "✗ " else "✗ "
    initialCtx <- loadDefaultPrelude errPrefix filePath
    moduleResult <- Module.loadModuleWithGoals initialCtx filePath
    case moduleResult of
        Left err -> do
            rendered <- renderModuleErrorWithSource filePath err
            TextIO.putStrLn (errPrefix <> rendered)
            exitFailure
        Right (ctx, goals)
            | not (null goals) -> do
                printUnsolvedGoals terminal filePath goals
                exitFailure
            | otherwise ->
                case synthesize ctx (Variable (Identifier "main")) of
                    Left diag -> do
                        TextIO.putStrLn (errPrefix <> renderTypeDiagnostic (Just filePath) Nothing diag)
                        exitFailure
                    Right (elabMain, mainType, _) ->
                        case evaluateWeakHeadNormalForm (contextEnv ctx) mainType of
                            Application Explicit (PrimType PTIO) _ ->
                                void (executeIO (evaluate (runtimeEnvironment ctx) elabMain))
                            _ -> do
                                let normMainType = normalize (contextEnv ctx) mainType
                                TextIO.putStrLn (errPrefix <> Text.pack filePath <> ": expected 'main' to have type 'IO a', but found: " <> prettyExpression normMainType)
                                exitFailure
  where
    loadDefaultPrelude errPrefix path = do
        isSelfPrelude <- pure (path == "prelude.amb" || List.isSuffixOf "/prelude.amb" path)
        if isSelfPrelude
            then pure startContext
            else do
                importsPrelude <- fileImportsPrelude path
                preludeExists <- Directory.doesFileExist "prelude.amb"
                if not importsPrelude && preludeExists
                    then do
                        preludeRes <- Module.loadModuleWithGoals startContext "prelude.amb"
                        case preludeRes of
                            Left err -> do
                                rendered <- renderModuleErrorWithSource "prelude.amb" err
                                TextIO.putStrLn (errPrefix <> rendered)
                                exitFailure
                            Right (pCtx, _) -> pure pCtx
                    else pure startContext

    fileImportsPrelude path = do
        exists <- Directory.doesFileExist path
        if not exists
            then pure False
            else do
                src <- TextIO.readFile path
                pure (any isPreludeImport (parseImportsWith defaultFixityEnv src))

    isPreludeImport (ImportStmt _ [Identifier "prelude"] _ _) = True
    isPreludeImport _ = False

printWelcomeBanner :: IO ()
printWelcomeBanner = do
    TextIO.putStrLn ("\n" <> bold (magenta "Ambiguos") <> " " <> dim "v0.1.0" <> " — " <> dim "Formal Verification System")
    TextIO.putStrLn (dim "Calculus of Constructions with Martin-Löf Identity")
    TextIO.putStrLn (dim "Commands: <name> = <term> | data <name> ... | :load <file> | :add <file> | :reload | :type <expr> | :info <ident> | :browse | :goals | :set +/-implicits | :paste | :!<command> | :help | quit\n")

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
