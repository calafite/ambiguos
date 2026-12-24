{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-23

module CoreGateTests (testCoreGate) where

import qualified AST
import AST (Expression (MetaVar, Universe, Variable), Identifier (..), UniverseLevel (..), Visibility (..))
import Core.Error (CoreError (..))
import Core.Finding (CoreFinding (..), eraseLevels, lowerFinding, validationFinding)
import Core.Gate (coreLimits, verifyExpression, verifyModuleContext)
import Core.Lower (LowerError (..), lowerCheckedContextCollecting)
import Core.Syntax (GlobalEnv (..), Term (..), emptyGlobalEnv, typeAt, typeSort)
import Core.Validate (ValidationError (..), collectGlobalEnvErrors)
import Data.Either (isLeft)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Text (Text)
import Parser (parseProgram)
import Support (assert, orFail)
import TypeChecker (Context (..), Goal (..), checkStatements)

-- | a definition the core cannot lower, because it matches a nested pattern.
limitSource :: Text
limitSource = "nested :: Maybe Nat -> Nat\nnested m = case m of { Just (Succ k) -> k; _ -> Zero }\n\nkept :: Nat\nkept = Succ Zero\n"

-- | a definition whose stored value is replaced by an ill typed one below.
tamperSource :: Text
tamperSource = "universeHolder :: Type 1\nuniverseHolder = Type\n"

-- | runs every check of the core gate on contexts built over the prelude.
testCoreGate :: Context -> IO ()
testCoreGate preludeContext = do
    limitContext <- checkSource "limit" preludeContext limitSource
    tamperContext <- checkSource "tamper" preludeContext tamperSource
    testModuleGate preludeContext limitContext tamperContext
    testExpressionGate preludeContext
    testCollection limitContext
    testClassification

-- | parses and checks a source text over a context, stopping the suite on a failure.
checkSource :: String -> Context -> Text -> IO Context
checkSource label context source = do
    statements <- orFail (label ++ " parse") (parseProgram source)
    (updated, _, _) <- orFail label (checkStatements context statements)
    pure updated

-- | the gate runs on a context without propositions and refuses only disagreements.
testModuleGate :: Context -> Context -> Context -> IO ()
testModuleGate preludeContext limitContext tamperContext = do
    assert (verifyModuleContext [] preludeContext == Right ()) "the prelude passes the gate"
    assert (verifyModuleContext [] limitContext == Right ()) "a limit of the core does not stop a program without propositions"
    assert (length (coreLimits limitContext) == 1) "the trust footprint lists the one limit of the core"
    let ownProposition = limitContext{contextTypes = Map.insert (Identifier "Own") (Universe PropLevel) (contextTypes limitContext)}
    assert (isLeft (verifyModuleContext [] ownProposition)) "a limit of the core stops a program that mentions propositions"
    assert (null (coreLimits ownProposition)) "a program that mentions propositions has no silent limit"
    let wrongType = tamperContext{contextTypes = Map.insert (Identifier "universeHolder") (Universe TypeLevel) (contextTypes tamperContext)}
    assert (verifyModuleContext [] tamperContext == Right ()) "a well typed universe definition passes the gate"
    assert (isLeft (verifyModuleContext [] wrongType)) "a stored value that only mismatches in its universe stops a program without propositions"
    let unsolved = limitContext{contextValues = Map.insert (Identifier "kept") (MetaVar 77) (contextValues limitContext)}
    assert (isLeft (verifyModuleContext [] unsolved)) "an unsolved metavariable that reaches the core stops a program without propositions"
    assert (verifyModuleContext [reportedGoal 77] unsolved == Right ()) "a metavariable that is a reported goal does not"

-- | a goal with the given metavariable number and nothing else of interest.
reportedGoal :: Int -> Goal
reportedGoal number = Goal number Nothing (Variable (Identifier "Nat")) [] [] []

-- | the gate runs on every expression, whether or not it mentions propositions.
testExpressionGate :: Context -> IO ()
testExpressionGate preludeContext = do
    let natType = Variable (Identifier "Nat")
        typeOfTypes = Universe TypeLevel
    assert (verifyExpression [] preludeContext (Variable (Identifier "Zero")) natType == Right ()) "a well typed expression passes the gate"
    let binder = Identifier "x"
        wrongArgument = AST.Application Explicit (AST.Lambda Explicit binder (Just typeOfTypes) (Variable binder)) typeOfTypes
    assert (isLeft (verifyExpression [] preludeContext wrongArgument typeOfTypes)) "an application wrong only in a universe stops the gate"
    assert (isLeft (verifyExpression [] preludeContext (MetaVar 5) natType)) "an unsolved metavariable in an expression stops the gate"
    assert (verifyExpression [reportedGoal 5] preludeContext (MetaVar 5) natType == Right ()) "a reported goal in an expression does not"

-- | the lowering and the validation keep going after a failure.
testCollection :: Context -> IO ()
testCollection limitContext = do
    let (failures, environment) = lowerCheckedContextCollecting limitContext
    assert (map fst failures == [Just (Identifier "nested")]) "exactly the nested match fails to lower"
    assert (Map.member (Identifier "nested") (globalTypes environment)) "a definition that does not lower keeps its type"
    assert (Map.notMember (Identifier "nested") (globalDefinitions environment)) "a definition that does not lower loses its body"
    assert (Map.member (Identifier "kept") (globalDefinitions environment)) "the other definitions are still lowered"
    let twoBad =
            emptyGlobalEnv
                { globalTypes = Map.fromList [(Identifier "f", typeSort), (Identifier "g", typeSort)]
                , globalDefinitions = Map.fromList [(Identifier "f", typeAt 3), (Identifier "g", typeAt 4)]
                }
    assert (length (collectGlobalEnvErrors twoBad) == 2) "the validation reports every ill typed definition"

-- | which failures are disagreements with the elaborator and which are limits.
testClassification :: IO ()
testClassification = do
    let name = Identifier "d"
        isDisagreement = findingIsDisagreement . validationFinding
    assert (isDisagreement (ConstructorFieldUniverseTooLarge name name 2 1)) "a field above its datatype is a disagreement"
    assert (isDisagreement (NonStrictlyPositive name name name)) "a non positive datatype is a disagreement"
    assert (isDisagreement (DuplicateGlobalName name [])) "a name clash is a disagreement"
    assert (isDisagreement (InvalidGlobalDefinition name (TypeMismatch typeSort (typeAt 1)))) "a mismatch of universe levels is a disagreement"
    assert (not (isDisagreement (InvalidGlobalDefinition name (TypeMismatch typeSort (Pi Explicit typeSort typeSort))))) "any other mismatch is a limit"
    assert (not (isDisagreement (NonTerminatingCoreDefinition name))) "a termination failure is a limit"
    assert (not (isDisagreement (UnjustifiedGlobalAxiom name))) "a missing body is a limit"
    let lowering goals = findingIsDisagreement . lowerFinding (Set.fromList goals) Nothing
    assert (lowering [] (UnsupportedExpression (MetaVar 3))) "an unsolved metavariable is a disagreement"
    assert (not (lowering [3] (UnsupportedExpression (MetaVar 3)))) "a reported goal is not"
    assert (lowering [] (UnsupportedUniverse (UVar 0))) "a level variable is a disagreement"
    assert (not (lowering [] (MissingLambdaDomain name))) "an unreadable form is a limit"
    assert (eraseLevels (Pi Explicit (typeAt 2) (typeAt 3)) == eraseLevels (Pi Explicit typeSort typeSort)) "erasing levels makes two sorts equal"
    assert (eraseLevels Prop /= eraseLevels typeSort) "the proposition sort stays apart from the type universes"
