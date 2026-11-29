{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE ScopedTypeVariables #-}

module Main (main) where

import AST (Clause (..), Identifier (..), Statement (..), Visibility (..))
import qualified Control.Exception as Exception
import Control.Monad.IO.Class (liftIO)
import Control.Monad (unless)
import Data.Char (isAlpha, isAlphaNum, isSpace)
import Data.IORef (IORef, newIORef, readIORef, writeIORef, modifyIORef')
import qualified Data.List as List
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import Evaluation (normalize)
import Parser (defaultFixityEnv, parseExpressionWith, parseStatementWith, renderParseErrorWithSource)
import qualified Module
import Pretty (
    PrettyConfig (..),
    prettyExpressionWith,
    prettyIdentifier
  )
import System.Console.Haskeline (
    InputT,
    Settings (..),
    getInputLine,
    outputStr,
    outputStrLn,
    runInputT,
    simpleCompletion
  )
import qualified System.Console.Haskeline as Haskeline
import qualified System.Directory as Directory
import System.Environment (getArgs)
import qualified System.Process as Process
import TypeChecker (
    Context (..),
    DataInfo (..),
    Goal (..),
    checkStatement,
    emptyContext,
    lookupContext,
    renderGoals,
    renderTypeDiagnostic,
    synthesize,
  )

bold, dim, green, magenta, red, yellow :: Text -> Text
bold t = "\ESC[1m" <> t <> "\ESC[0m"
dim t = "\ESC[2m" <> t <> "\ESC[0m"
green t = "\ESC[32m" <> t <> "\ESC[0m"
magenta t = "\ESC[35m" <> t <> "\ESC[0m"
red t = "\ESC[31m" <> t <> "\ESC[0m"
yellow t = "\ESC[33m" <> t <> "\ESC[0m"

data ReplState = ReplState
    { replContext       :: !Context
    , replLastFile      :: !(Maybe FilePath)
    , replLastGoals     :: ![Goal]
    , replPrettyConfig  :: !PrettyConfig
    }

emptyReplState :: ReplState
emptyReplState = ReplState emptyContext Nothing [] (PrettyConfig False defaultFixityEnv)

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
                    runReplWithHaskeline (ReplState contextWithFile (Just filePath) [] (PrettyConfig False (contextFixities contextWithFile)))
                Nothing ->
                    TextIO.putStrLn (red "✗ " <> "Verification aborted.")
        _ ->
            TextIO.putStrLn (dim "Usage: " <> bold "ambiguos [file.amb]")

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

replCompletion :: IORef ReplState -> Haskeline.CompletionFunc IO
replCompletion contextRef = Haskeline.completeWord Nothing " \t(){}[];:" $ \word -> do
    ReplState{replContext = ctx} <- liftIO (readIORef contextRef)
    let userDefs = map unIdentifier (Map.keys (contextTypes ctx) ++ Map.keys (contextData ctx))
        builtins =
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
            , ":load"
            , ":l"
            , ":add"
            , ":a"
            , ":reload"
            , ":r"
            , ":type"
            , ":t"
            , ":info"
            , ":i"
            , ":browse"
            , ":env"
            , ":goals"
            , ":set"
            , ":paste"
            , ":!"
            , "quit"
            , ":help"
            , ":?"
            , "infixl"
            , "infixr"
            , "infix"
            ]
        allCandidates = map Text.unpack (userDefs ++ builtins)
    pure [simpleCompletion c | c <- allCandidates, List.isPrefixOf word c]

-- | Remove line (`-- ...`) and block (`{- ... -}`) comments so that a trailing
-- dangling operator inside a comment is not mistaken for an incomplete input.
cleanSource :: Text -> Text
cleanSource = Text.pack . go (0 :: Int) . Text.unpack
  where
    go :: Int -> String -> String
    go _ [] = ""
    go depth ('{':'-':rest) = go (depth + 1) (drop 2 rest)
    go depth ('-':'}':rest) = go (max 0 (depth - 1)) (drop 2 rest)
    go 0 ('-':'-':rest) = go 0 (dropWhile (/= '\n') rest)
    go depth (_ : rest) | depth > 0 = go depth rest
    go depth (c : rest) = c : go depth rest

isInputComplete :: Text -> Bool
isInputComplete txt =
    let (delims, commentDepth, quote) = checkDelimiters (Text.unpack txt) [] (0 :: Int) Nothing False
        stripped = Text.stripEnd (cleanSource txt)
        firstLine = Text.takeWhile (/= '\n') stripped
        dangling = any (`Text.isSuffixOf` stripped) ["=", "\\", "->", "|", "where", "let", "in", "of", ","]
        signatureOnly = not (Text.any (== '\n') stripped) && isBareSignature firstLine
        signatureBlock = Text.isInfixOf "\n" txt && isBareSignature firstLine
        blankTerminated = Text.isSuffixOf "\n" txt
     in null delims && commentDepth == 0 && quote == Nothing && not dangling && not signatureOnly
            && (not signatureBlock || blankTerminated)
  where
    isBareSignature line
        | Text.takeWhile isSpace line /= "" = False
        | otherwise =
            let (rawName, suffix) = Text.breakOn "::" line
                name = Text.unpack (Text.stripEnd rawName)
             in not (Text.null suffix)
                    && not (hasDefinitionEquals (Text.unpack suffix))
                    && validName name

    validName name = validIdentifier name || validOperator name
    validIdentifier (first : rest) =
        (isAlpha first || first == '_') && all (\c -> isAlphaNum c || c == '_' || c == '\'') rest
    validIdentifier [] = False
    validOperator ('(' : rest) = case reverse rest of
        ')' : reversedOperator ->
            let operator = reverse reversedOperator
             in not (null operator) && all isOperatorChar operator
        _ -> False
    validOperator _ = False
    isOperatorChar c = not (isAlphaNum c || isSpace c || c `elem` ("(){}[],'\"" :: String))
    hasDefinitionEquals ('=' : '>' : rest) = hasDefinitionEquals rest
    hasDefinitionEquals ('=' : _) = True
    hasDefinitionEquals (_ : rest) = hasDefinitionEquals rest
    hasDefinitionEquals [] = False

    checkDelimiters [] stack depth quote _ = (stack, depth, quote)
    checkDelimiters (c : rest) stack depth (Just q) escaped
        | escaped = checkDelimiters rest stack depth (Just q) False
        | c == '\\' = checkDelimiters rest stack depth (Just q) True
        | c == q = checkDelimiters rest stack depth Nothing False
        | otherwise = checkDelimiters rest stack depth (Just q) False
    checkDelimiters ('-' : '-' : rest) stack depth Nothing _
        | depth == 0 = checkDelimiters (dropWhile (/= '\n') rest) stack depth Nothing False
    checkDelimiters ('{' : '-' : rest) stack depth Nothing _ =
        checkDelimiters rest stack (depth + 1) Nothing False
    checkDelimiters ('-' : '}' : rest) stack depth Nothing _ =
        checkDelimiters rest stack (max 0 (depth - 1)) Nothing False
    checkDelimiters (c : rest) stack depth Nothing _
        | depth > 0 = checkDelimiters rest stack depth Nothing False
        | c == '(' = checkDelimiters rest (')' : stack) depth Nothing False
        | c == '[' = checkDelimiters rest (']' : stack) depth Nothing False
        | c == '{' = checkDelimiters rest ('}' : stack) depth Nothing False
        | c == '"' || c == '\'' = checkDelimiters rest stack depth (Just c) False
        | c `elem` [')', ']', '}'] =
            case stack of
                (top : xs) | top == c -> checkDelimiters rest xs depth Nothing False
                _ -> checkDelimiters rest stack depth Nothing False
        | otherwise = checkDelimiters rest stack depth Nothing False

readMultiLine :: Text -> InputT IO (Maybe Text)
readMultiLine current
    | isInputComplete current = pure (Just current)
    | otherwise = do
        mNext <- getInputLine "\ESC[2m  ›\ESC[0m "
        case mNext of
            Nothing -> pure (Just current)
            Just nextLine -> readMultiLine (current <> "\n" <> Text.pack nextLine)

readPasteMode :: [Text] -> InputT IO Text
readPasteMode acc = do
    mLine <- getInputLine "\ESC[2mpaste›\ESC[0m "
    case mLine of
        Nothing -> pure (Text.unlines (reverse acc))
        Just line
            | all isSpace line -> pure (Text.unlines (reverse acc))
            | otherwise -> readPasteMode (Text.pack line : acc)

replLoop :: IORef ReplState -> InputT IO ()
replLoop contextRef = do
    mLine <- getInputLine "\ESC[1m\ESC[35mλ\ESC[0m \ESC[36m›\ESC[0m "
    case mLine of
        Nothing -> outputStrLn "\nTerminating session."
        Just "quit" -> outputStrLn "Terminating session."
        Just rawStr -> do
            let rawInput = Text.pack rawStr
                trimmed = Text.strip rawInput
                (cmdWord, cmdArg) = Text.break isSpace trimmed
            case () of
                _ | Text.isPrefixOf ":!" rawInput -> do
                    let cmd = Text.unpack (Text.strip (Text.drop 2 rawInput))
                    liftIO (runShellCommand cmd)
                    replLoop contextRef
                _ | trimmed == ":paste" -> do
                    outputStrLn "// Entering paste mode (empty line or Ctrl-D to finish):"
                    pastedContent <- readPasteMode []
                    processStatement contextRef pastedContent
                    replLoop contextRef
                _ | cmdWord `elem` [":load", ":l"] -> do
                    let filePath = Text.unpack (Text.strip cmdArg)
                    unless (Text.null cmdArg) $ do
                        _ <- liftIO (cmdLoadFile contextRef filePath True)
                        pure ()
                    replLoop contextRef
                _ | cmdWord `elem` [":add", ":a"] -> do
                    let filePath = Text.unpack (Text.strip cmdArg)
                    unless (Text.null cmdArg) $ do
                        _ <- liftIO (cmdLoadFile contextRef filePath False)
                        pure ()
                    replLoop contextRef
                _ | cmdWord `elem` [":reload", ":r"] -> do
                    cmdReload contextRef
                    replLoop contextRef
                _ | cmdWord == ":goals" -> do
                    cmdGoals contextRef
                    replLoop contextRef
                _ | cmdWord == ":set" -> do
                    let rest = Text.strip cmdArg
                    cmdSet contextRef rest
                    replLoop contextRef
                _ | cmdWord `elem` [":help", ":?"] -> do
                    cmdHelp
                    replLoop contextRef
                _ | cmdWord `elem` [":t", ":type"] -> do
                    let exprText = Text.strip cmdArg
                    unless (Text.null cmdArg) $ cmdType contextRef exprText
                    replLoop contextRef
                _ | cmdWord `elem` [":i", ":info"] -> do
                    let identText = Text.strip cmdArg
                    unless (Text.null cmdArg) $ cmdInfo contextRef identText
                    replLoop contextRef
                _ | cmdWord `elem` [":browse", ":env"] -> do
                    cmdBrowse contextRef
                    replLoop contextRef
                _ -> do
                    mFull <- readMultiLine rawInput
                    case mFull of
                        Just completeInput -> do
                            processStatement contextRef completeInput
                            replLoop contextRef
                        Nothing -> pure ()


cmdLoadFile :: IORef ReplState -> FilePath -> Bool -> IO Bool
cmdLoadFile contextRef filePath reset = do
    ReplState{replContext = ctx, replPrettyConfig = cfg} <- readIORef contextRef
    let startCtx = if reset then emptyContext else ctx
    mNew <- loadFileFrom startCtx filePath
    case mNew of
        Just newCtx -> do
            writeIORef contextRef (ReplState newCtx (Just filePath) [] (cfg{prettyFixities = contextFixities newCtx}))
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

cmdGoals :: IORef ReplState -> InputT IO ()
cmdGoals contextRef = do
    ReplState{replLastGoals = goals} <- liftIO (readIORef contextRef)
    if null goals
        then outputStrLn "No unsolved goals."
        else do
            outputStrLn (Text.unpack (yellow "⚠" <> " Unsolved goal(s):"))
            outputStr (Text.unpack (renderGoals goals))

cmdSet :: IORef ReplState -> Text -> InputT IO ()
cmdSet contextRef rest = case rest of
    "+implicits" -> do
        liftIO (modifyIORef' contextRef (\s -> s{replPrettyConfig = PrettyConfig True (contextFixities (replContext s))}))
        outputStrLn "implicits: on"
    "-implicits" -> do
        liftIO (modifyIORef' contextRef (\s -> s{replPrettyConfig = PrettyConfig False (contextFixities (replContext s))}))
        outputStrLn "implicits: off"
    _ -> outputStrLn "Unknown :set option. Use ':set +implicits' or ':set -implicits'."

cmdHelp :: InputT IO ()
cmdHelp = do
    outputStrLn (Text.unpack (bold "Ambiguos REPL commands:"))
    outputStrLn (Text.unpack "  <name> = <term>              typecheck and bind a global definition")
    outputStrLn (Text.unpack "  <name> :: <type> = <term>    typecheck and bind with an explicit type")
    outputStrLn (Text.unpack "  <expr>                         infer type and evaluate to normal form")
    outputStrLn (Text.unpack "  :load <file>                   load and verify a file, resetting context (alias: :l)")
    outputStrLn (Text.unpack "  :add <file>                    load and verify a file, layering onto context (alias: :a)")
    outputStrLn (Text.unpack "  :reload | :r                   reload replLastFile from an empty context")
    outputStrLn (Text.unpack "  :type <expr> | :t <expr>       synthesize and print the normalized type of <expr>")
    outputStrLn (Text.unpack "  :info <ident> | :i <ident>     show information about an identifier")
    outputStrLn (Text.unpack "  :browse | :env                 list all data types and symbols in scope")
    outputStrLn (Text.unpack "  :goals                         re-print unsolved goals from the last statement")
    outputStrLn (Text.unpack "  :set +implicits | -implicits   show or hide implicit arguments in output")
    outputStrLn (Text.unpack "  :help | :?                     show this help message")
    outputStrLn (Text.unpack "  :!<command>                    execute a system shell command")
    outputStrLn (Text.unpack "  :paste                         paste mode (empty line or Ctrl-D to finish)")
    outputStrLn (Text.unpack "  quit                           exit the interactive session")

cmdType :: IORef ReplState -> Text -> InputT IO ()
cmdType contextRef exprText = do
    ReplState{replContext = ctx, replPrettyConfig = cfg} <- liftIO (readIORef contextRef)
    case parseExpressionWith (contextFixities ctx) exprText of
        Left pe ->
            outputStrLn (Text.unpack (red "✗ " <> renderParseErrorWithSource Nothing (Just exprText) pe))
        Right expr ->
            case synthesize ctx expr of
                Left diag ->
                    outputStrLn (Text.unpack (red "✗ " <> renderTypeDiagnostic Nothing (Just exprText) diag))
                Right (_, inferredType, goals) ->
                    let values = contextRuntimeEnv ctx
                        normType = normalize values inferredType
                     in do
                         outputStrLn (Text.unpack ("  " <> dim ":" <> " " <> magenta (prettyExpressionWith cfg normType)))
                         unless (null goals) $ do
                             outputStrLn (Text.unpack (yellow "⚠" <> " Unsolved goal(s):"))
                             outputStr (Text.unpack (renderGoals goals))

cmdInfo :: IORef ReplState -> Text -> InputT IO ()
cmdInfo contextRef identText = do
    ReplState{replContext = ctx, replPrettyConfig = cfg} <- liftIO (readIORef contextRef)
    let ident = Identifier (Text.strip identText)
    case Map.lookup ident (contextData ctx) of
        Just info -> cmdPrintData cfg ident info
        Nothing ->
            case lookupContext ident ctx of
                Left _ ->
                    outputStrLn (Text.unpack (red "✗ " <> "Unknown identifier: '" <> identText <> "'"))
                Right ty -> do
                    outputStrLn (Text.unpack (bold (prettyIdentifier ident) <> " :: " <> prettyExpressionWith cfg ty))
                    case Map.lookup ident (contextValues ctx) of
                        Just val -> outputStrLn (Text.unpack ("  = " <> prettyExpressionWith cfg val))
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
    outputStrLn (Text.unpack ("data " <> prettyIdentifier ident <> " " <> paramsText <> " :: " <> universeText <> " where"))
    mapM_
        (\(cName, cType) -> outputStrLn (Text.unpack ("  " <> prettyIdentifier cName <> " :: " <> prettyExpressionWith cfg cType)))
        (dataConstructors info)

cmdBrowse :: IORef ReplState -> InputT IO ()
cmdBrowse contextRef = do
    ReplState{replContext = ctx, replPrettyConfig = cfg} <- liftIO (readIORef contextRef)
    outputStrLn (Text.unpack (bold "Data types:"))
    mapM_
        (\(ident, info) ->
            outputStrLn (Text.unpack ("  " <> prettyIdentifier ident <> " :: " <> prettyExpressionWith cfg (dataUniverse info))))
        (Map.toList (contextData ctx))
    outputStrLn (Text.unpack (bold "Symbols:"))
    mapM_
        (\(ident, ty) ->
            outputStrLn (Text.unpack ("  " <> prettyIdentifier ident <> " :: " <> prettyExpressionWith cfg ty)))
        (Map.toList (contextTypes ctx))

processStatement :: IORef ReplState -> Text -> InputT IO ()
processStatement contextRef input
    | Text.null (Text.strip input) = pure ()
    | otherwise = do
        ReplState{replContext = ctx, replPrettyConfig = cfg} <- liftIO (readIORef contextRef)
        case parseStatementWith (contextFixities ctx) input of
            Left parseError ->
                outputStrLn (Text.unpack (red "✗ " <> renderParseErrorWithSource Nothing (Just input) parseError))
            Right (Evaluation expression) -> do
                case synthesize ctx expression of
                    Left typeError ->
                        outputStrLn (Text.unpack (red "✗ " <> renderTypeDiagnostic Nothing (Just input) typeError))
                    Right (elaboratedExpr, inferredType, goals) -> do
                        let values = contextRuntimeEnv ctx
                        evalResult <-
                            liftIO $
                                Exception.try $
                                    Exception.evaluate
                                        ( normalize values inferredType
                                        , normalize values elaboratedExpr
                                        )
                        case evalResult of
                            Left (ex :: Exception.SomeException) ->
                                outputStrLn (Text.unpack (red "✗ " <> "Evaluation exception: " <> Text.pack (show ex)))
                            Right (normType, normExpr) -> do
                                outputStrLn (Text.unpack ("  " <> dim ":" <> " " <> magenta (prettyExpressionWith cfg normType)))
                                outputStrLn (Text.unpack ("  " <> dim "=" <> " " <> bold (green (prettyExpressionWith cfg normExpr))))
                                unless (null goals) $ do
                                    outputStrLn (Text.unpack (yellow "⚠" <> " Unsolved goal(s):"))
                                    outputStr (Text.unpack (renderGoals goals))
                                liftIO (modifyIORef' contextRef (\s -> s{replLastGoals = goals}))
            Right statement ->
                case checkStatement ctx statement of
                    Left typeError ->
                        outputStrLn (Text.unpack (red "✗ " <> renderTypeDiagnostic Nothing (Just input) typeError))
                    Right (updatedContext, _, goals) -> do
                        let name = statementIdentifier statement
                            isInferredDefinition = case statement of
                                Definition _ _ _ _ -> True
                                FunctionDefinition _ _ _ _ -> True
                                _ -> False
                            verb = if isInferredDefinition then "Defined" else "Processed"
                            suffix = if null goals
                                then green "✓"
                                else yellow "⚠"
                            typeSuffix =
                                if isInferredDefinition
                                    then case lookupContext name updatedContext of
                                        Left _ -> ""
                                        Right inferredType ->
                                            " :: "
                                                <> prettyExpressionWith cfg (normalize (contextRuntimeEnv updatedContext) inferredType)
                                    else ""
                        outputStrLn (Text.unpack (suffix <> " " <> verb <> " " <> bold (prettyIdentifier name) <> typeSuffix))
                        unless (null goals) $ do
                            outputStrLn (Text.unpack (yellow "Unsolved goal(s):"))
                            outputStr (Text.unpack (renderGoals goals))
                        liftIO (modifyIORef' contextRef (\s -> s
                            { replContext = updatedContext
                            , replPrettyConfig = cfg{prettyFixities = contextFixities updatedContext}
                            , replLastGoals = goals
                            }))

runShellCommand :: String -> IO ()
runShellCommand cmd = do
    cmdResult <- Exception.try (Process.callCommand cmd) :: IO (Either Exception.IOException ())
    case cmdResult of
        Left err -> TextIO.putStrLn (red "✗ " <> "Shell error: " <> Text.pack (show err))
        Right () -> pure ()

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

statementIdentifier :: Statement -> Identifier
statementIdentifier (Definition _ name _ _) = name
statementIdentifier (FunctionDefinition _ name _ _) = name
statementIdentifier (TypeSignature name _) = name
statementIdentifier (TypeAlias name _ _) = name
statementIdentifier (FunctionClause (Clause name _ _ _)) = name
statementIdentifier (DataDeclaration name _ _ _) = name
statementIdentifier (RecordDeclaration name _ _ _ _) = name
statementIdentifier (FixityDeclaration _ _ _) = Identifier "<fixity>"
statementIdentifier (Evaluation _) = Identifier "<expr>"
statementIdentifier (ModuleHeader _) = Identifier "<module>"
statementIdentifier (ImportStmt _ _ _ _) = Identifier "<import>"
statementIdentifier (ClassDeclaration name _ _ _ _) = name
statementIdentifier (InstanceDeclaration name _ _ _) = name
