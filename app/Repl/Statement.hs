{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- author: Walter Linhares
-- created: 2026-11-29
-- modified: 2026-12-26

module Repl.Statement (
    processStatement,
    statementIdentifier,
    displayIOResult,
    functionResultNotice
  ) where

import AST (Clause (..), Expression (..), Identifier (..), PrimType (..), Statement (..), Visibility (..))
import qualified Control.Exception as Exception
import Control.Monad (unless)
import Control.Monad.IO.Class (liftIO)
import Core.Gate (verifyModuleContext, verifyExpression)
import Data.IORef (IORef, modifyIORef', readIORef)
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation (evaluate, evaluateWeakHeadNormalForm, executeIO, normalize, quote)
import Evaluation.Value (Value, blockedOnSkippedField, skippedFieldMessage, skippedFieldName)
import Parser (parseProgramWith, renderParseErrorWithSource)
import Pretty (PrettyConfig (prettyFixities), prettyExpressionWith, prettyIdentifier)
import Repl.Display (
    bold,
    dim,
    green,
    outputError,
    outputGoals,
    outputInferredType,
    outputText,
    warningGoalsHeading,
    yellow
  )
import Repl.State (ReplState (..), withCheckedContext, withLastGoals)
import Substitution (freeVariables)
import System.Console.Haskeline (InputT)
import TypeChecker (
    Context (..),
    Goal,
    checkStatement,
    checkStatements,
    lookupContext,
    renderTypeDiagnostic,
    synthesize
  )
import TypeChecker.RunEnvironment (maskProofFields, normalizeResult, reachesAccessFix, runtimeEnvironment, valueHoldsFunction)

processStatement :: IORef ReplState -> Text -> InputT IO ()
processStatement contextRef input
    | Text.null (Text.strip input) = pure ()
    | otherwise = do
        ReplState{replContext = ctx, replPrettyConfig = cfg} <- liftIO (readIORef contextRef)
        case parseProgramWith (contextFixities ctx) input of
            Left parseError ->
                outputError (renderParseErrorWithSource Nothing (Just input) parseError)
            Right [] ->
                pure ()
            Right [Evaluation expression] ->
                processEvaluation contextRef ctx cfg input expression
            Right [statement] ->
                processDeclaration contextRef ctx cfg input statement
            Right statements ->
                processStatementsChunked contextRef input statements

-- | process a run of statements in order. declaration runs are checked together,
-- verified with the core when they mention propositions, and committed to the
-- session only on success; each evaluation between them sees the updated context.
processStatementsChunked :: IORef ReplState -> Text -> [Statement] -> InputT IO ()
processStatementsChunked _ _ [] = pure ()
processStatementsChunked contextRef input (Evaluation expression : rest) = do
    ReplState{replContext = ctx, replPrettyConfig = cfg} <- liftIO (readIORef contextRef)
    processEvaluation contextRef ctx cfg input expression
    processStatementsChunked contextRef input rest
processStatementsChunked contextRef input stmts = do
    let (declRun, rest) = break isEvaluation stmts
    ReplState{replContext = ctx, replPrettyConfig = cfg} <- liftIO (readIORef contextRef)
    case checkStatements ctx declRun of
        Left typeError ->
            outputError (renderTypeDiagnostic Nothing (Just input) typeError)
        Right (updatedContext, _, goals) | Left message <- verifyModuleContext goals updatedContext ->
            outputError (coreVerificationFailure message)
        Right (updatedContext, _, goals) -> do
            let updatedCfg = cfg{prettyFixities = contextFixities updatedContext}
                defNames = [statementIdentifier s | s <- declRun, isDefStmt s]
                shownStmts = filter (not . isAttachedTypeSig defNames) declRun
            mapM_ (\s -> outputText (declarationSummary updatedCfg updatedContext s goals)) shownStmts
            outputGoals (yellow "Unsolved goal(s):") goals
            liftIO (modifyIORef' contextRef (withCheckedContext updatedContext goals))
            processStatementsChunked contextRef input rest
  where
    isEvaluation (Evaluation _) = True
    isEvaluation _ = False
    isDefStmt (Definition _ _ _ _) = True
    isDefStmt (FunctionDefinition _ _ _ _) = True
    isDefStmt (FunctionClause _) = True
    isDefStmt _ = False
    isAttachedTypeSig defNames (TypeSignature n _) = n `elem` defNames
    isAttachedTypeSig _ _ = False

-- | elaborate one expression, verify it with the core when propositions are in
-- scope, then evaluate it. io actions are executed and their result is printed,
-- and a proof is printed without being run.
-- any type, core or evaluation failure is shown and leaves the session untouched.
processEvaluation :: IORef ReplState -> Context -> PrettyConfig -> Text -> Expression -> InputT IO ()
processEvaluation contextRef ctx cfg input expression =
    case synthesize ctx expression of
        Left typeError ->
            outputError (renderTypeDiagnostic Nothing (Just input) typeError)
        Right (elaboratedExpr, inferredType, goals) | Left message <- verifyExpression goals ctx elaboratedExpr inferredType ->
            outputError (coreVerificationFailure message)
        Right (elaboratedExpr, inferredType, goals) -> do
            let typeEnv = contextEnv ctx
            case evaluateWeakHeadNormalForm typeEnv inferredType of
                Application Explicit (PrimType PTIO) innerType -> do
                    normRes <-
                        liftIO $
                            Exception.try $
                                Exception.evaluate
                                    ( normalize typeEnv inferredType
                                    , normalize typeEnv innerType
                                    )
                    case normRes of
                        Left (ex :: Exception.SomeException) ->
                            outputError ("Evaluation exception: " <> Text.pack (show ex))
                        Right (normType, normInner) -> do
                            outputInferredType cfg normType
                            ioResult <- liftIO (Exception.try (executeIO (evaluate (runtimeEnvironment ctx) elaboratedExpr)))
                            case ioResult of
                                Left (ex :: Exception.SomeException) ->
                                    outputError ("IO exception: " <> Text.pack (show ex))
                                Right resultVal ->
                                    unless (normInner == Variable (Identifier "Unit")) $
                                        case displayIOResult ctx cfg elaboratedExpr resultVal of
                                            Left message -> outputError message
                                            Right line -> outputText line
                            outputGoals warningGoalsHeading goals
                            liftIO (modifyIORef' contextRef (withLastGoals goals))
                _ -> do
                    evalResult <-
                        liftIO $
                            Exception.try $
                                Exception.evaluate
                                    ( normalize typeEnv inferredType
                                    , normalizeResult ctx inferredType elaboratedExpr
                                    )
                    case evalResult of
                        Left (ex :: Exception.SomeException) ->
                            outputError ("Evaluation exception: " <> Text.pack (show ex))
                        Right (normType, normExpr) -> do
                            outputInferredType cfg normType
                            outputResult cfg normExpr
                            outputGoals warningGoalsHeading goals
                            liftIO (modifyIORef' contextRef (withLastGoals goals))

{- | prepares the display of the value returned by an io action.
a value waiting on a field of a skipped proof is reported as an error; a value
holding a function from an action that reaches accessibility recursion is
replaced by a plain notice instead of being quoted; every other value is quoted
and formatted.
-}
displayIOResult :: Context -> PrettyConfig -> Expression -> Value -> Either Text Text
displayIOResult ctx cfg elaboratedExpr rawResultVal
    | blockedOnSkippedField resultVal = Left (Text.pack skippedFieldMessage)
    | reachesAccessFix ctx elaboratedExpr && valueHoldsFunction ctx resultVal =
        Right ("  " <> dim "=" <> " " <> dim functionResultNotice)
    | Set.member skippedFieldName (freeVariables quotedVal) = Left (Text.pack skippedFieldMessage)
    | otherwise = Right ("  " <> dim "=" <> " " <> bold (green (prettyExpressionWith cfg quotedVal)))
  where
    resultVal = maskProofFields ctx rawResultVal
    quotedVal = quote Set.empty resultVal

-- | plain notice printed when an io action reaching accessibility recursion returns a function.
functionResultNotice :: Text
functionResultNotice = "The result holds a function and is not shown."

{- | prints the result of a run, or the error of a result that waits on a field of a skipped proof.
a result that mentions such a field was never computed from data, so it is never shown as a value.
-}
outputResult :: PrettyConfig -> Expression -> InputT IO ()
outputResult cfg result
    | Set.member skippedFieldName (freeVariables result) = outputError (Text.pack skippedFieldMessage)
    | otherwise = outputText ("  " <> dim "=" <> " " <> bold (green (prettyExpressionWith cfg result)))

-- | check one declaration and verify the updated context with the core when it
-- mentions propositions. the session context changes only when both succeed.
processDeclaration :: IORef ReplState -> Context -> PrettyConfig -> Text -> Statement -> InputT IO ()
processDeclaration contextRef ctx cfg input statement =
    case checkStatement ctx statement of
        Left typeError ->
            outputError (renderTypeDiagnostic Nothing (Just input) typeError)
        Right (updatedContext, _, goals) | Left message <- verifyModuleContext goals updatedContext ->
            outputError (coreVerificationFailure message)
        Right (updatedContext, _, goals) -> do
            outputText (declarationSummary cfg updatedContext statement goals)
            outputGoals (yellow "Unsolved goal(s):") goals
            liftIO (modifyIORef' contextRef (withCheckedContext updatedContext goals))

{- | word a core gate failure for the repl. a rejected line leaves the session
context unchanged, so nothing the core refused can be evaluated or reused.
-}
coreVerificationFailure :: Text -> Text
coreVerificationFailure message = "core verification failed: " <> message

declarationSummary :: PrettyConfig -> Context -> Statement -> [Goal] -> Text
declarationSummary cfg updatedContext statement goals =
    suffix <> " " <> verb <> " " <> bold (prettyIdentifier name) <> typeSuffix
  where
    name = statementIdentifier statement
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
                        <> prettyExpressionWith cfg (normalize (contextEnv updatedContext) inferredType)
            else ""

statementIdentifier :: Statement -> Identifier
statementIdentifier (Definition _ name _ _) = name
statementIdentifier (FunctionDefinition _ name _ _) = name
statementIdentifier (TypeSignature name _) = name
statementIdentifier (TypeAlias name _ _) = name
statementIdentifier (FunctionClause (Clause name _ _ _)) = name
statementIdentifier (DataDeclaration name _ _ _ _) = name
statementIdentifier (RecordDeclaration name _ _ _ _ _) = name
statementIdentifier (FixityDeclaration _ _ _) = Identifier "<fixity>"
statementIdentifier (Evaluation _) = Identifier "<expr>"
statementIdentifier (ModuleHeader _) = Identifier "<module>"
statementIdentifier (ImportStmt _ _ _ _) = Identifier "<import>"
statementIdentifier (ClassDeclaration name _ _ _ _ _) = name
statementIdentifier (InstanceDeclaration name _ _ _) = name
