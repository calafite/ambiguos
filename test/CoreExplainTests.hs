{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-23

module CoreExplainTests (testCoreExplain) where

import AST (Identifier (..))
import Core.Error (CoreError (..))
import Core.Explain (explainCoreError, explainValidationError)
import Core.Gate (verifyCoreContext)
import Core.Syntax (Term (..))
import Core.Validate (ValidationError (..))
import Data.Text (Text)
import qualified Data.Text as Text
import IrrelevanceTests (sharedTrees)
import Parser (parseProgram)
import Support (assert, orFail)
import TypeChecker (Context, checkStatements)

-- | check that failures of the core read as sentences, and that other failures keep their form.
testCoreExplain :: Context -> IO ()
testCoreExplain preludeContext = do
    testSentences
    testGate preludeContext

-- | an exhausted budget is explained, and every other failure is printed unchanged.
testSentences :: IO ()
testSentences = do
    let name = Identifier "idw"
        mismatch = TypeMismatch Prop (Sort 0)
        explained = explainCoreError ConversionFuelExhausted
    assert ("conversion step budget" `Text.isInfixOf` explained) "an exhausted budget is explained"
    assert (not ("ConversionFuelExhausted" `Text.isInfixOf` explained)) "the explanation hides the constructor name"
    assert (explainCoreError mismatch == Text.pack (show mismatch)) "a type mismatch keeps its printed form"
    let placed = explainValidationError (InvalidGlobalDefinition name ConversionFuelExhausted)
    assert ("the definition 'idw'" `Text.isInfixOf` placed) "an exhausted budget names the definition"
    assert ("conversion step budget" `Text.isInfixOf` placed) "an exhausted budget in a definition is explained"
    let other = InvalidGlobalDefinition name mismatch
    assert (explainValidationError other == Text.pack (show other)) "a mismatch in a definition keeps its printed form"
    assert (explainValidationError (DefinitionWithoutType name) == Text.pack (show (DefinitionWithoutType name))) "a failure without a core cause keeps its printed form"

-- | the gate reports a definition whose types are too costly to compare as a sentence.
testGate :: Context -> IO ()
testGate preludeContext = do
    statements <- orFail "costly types parse" (parseProgram costlyTypes)
    (updated, _, _) <- orFail "costly types elaboration" (checkStatements preludeContext statements)
    case verifyCoreContext updated of
        Left message -> do
            assert ("could not finish checking the definition 'idw'" `Text.isInfixOf` message) ("the gate names the definition: " ++ Text.unpack message)
            assert (not ("ConversionFuelExhausted" `Text.isInfixOf` message)) "the gate hides the constructor name"
        Right () -> assert False "the gate accepted types it cannot compare within the budget"

-- | two towers of data that are equal only by unfolding both sides, so the budget runs out.
costlyTypes :: Text
costlyTypes = sharedTrees "Type" "Leaf" 14 <> "idw :: W p14 -> W q14\nidw w = w\n"
