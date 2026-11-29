{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE ScopedTypeVariables #-}

module Repl.Statement (
    processStatement,
    statementIdentifier
  ) where

import AST (Clause (..), Expression, Identifier (..), Statement (..))
import qualified Control.Exception as Exception
import Control.Monad.IO.Class (liftIO)
import Data.IORef (IORef, modifyIORef', readIORef)
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation (normalize)
import Parser (parseStatementWith, renderParseErrorWithSource)
import Pretty (PrettyConfig, prettyExpressionWith, prettyIdentifier)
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
import System.Console.Haskeline (InputT)
import TypeChecker (
    Context (..),
    Goal,
    checkStatement,
    lookupContext,
    renderTypeDiagnostic,
    synthesize
  )

processStatement :: IORef ReplState -> Text -> InputT IO ()
processStatement contextRef input
    | Text.null (Text.strip input) = pure ()
    | otherwise = do
        ReplState{replContext = ctx, replPrettyConfig = cfg} <- liftIO (readIORef contextRef)
        case parseStatementWith (contextFixities ctx) input of
            Left parseError ->
                outputError (renderParseErrorWithSource Nothing (Just input) parseError)
            Right (Evaluation expression) ->
                processEvaluation contextRef ctx cfg input expression
            Right statement ->
                processDeclaration contextRef ctx cfg input statement

processEvaluation :: IORef ReplState -> Context -> PrettyConfig -> Text -> Expression -> InputT IO ()
processEvaluation contextRef ctx cfg input expression =
    case synthesize ctx expression of
        Left typeError ->
            outputError (renderTypeDiagnostic Nothing (Just input) typeError)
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
                    outputError ("Evaluation exception: " <> Text.pack (show ex))
                Right (normType, normExpr) -> do
                    outputInferredType cfg normType
                    outputText ("  " <> dim "=" <> " " <> bold (green (prettyExpressionWith cfg normExpr)))
                    outputGoals warningGoalsHeading goals
                    liftIO (modifyIORef' contextRef (withLastGoals goals))

processDeclaration :: IORef ReplState -> Context -> PrettyConfig -> Text -> Statement -> InputT IO ()
processDeclaration contextRef ctx cfg input statement =
    case checkStatement ctx statement of
        Left typeError ->
            outputError (renderTypeDiagnostic Nothing (Just input) typeError)
        Right (updatedContext, _, goals) -> do
            outputText (declarationSummary cfg updatedContext statement goals)
            outputGoals (yellow "Unsolved goal(s):") goals
            liftIO (modifyIORef' contextRef (withCheckedContext updatedContext goals))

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
                        <> prettyExpressionWith cfg (normalize (contextRuntimeEnv updatedContext) inferredType)
            else ""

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
statementIdentifier (ClassDeclaration name _ _ _ _ _) = name
statementIdentifier (InstanceDeclaration name _ _ _) = name
