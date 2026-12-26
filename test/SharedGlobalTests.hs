{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-23
module SharedGlobalTests (testSharedGlobals) where

import AST (Expression (..), Identifier (..), Literal (..), PrimOp (..), Visibility (..))
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation.Strict (StrictCost (..), StrictEvalError (..), StrictValue (..), evalStrictClosedCounted, noStrictErasure)
import Parser (parseProgram)
import Support (assert, orFail)
import TypeChecker (Context (..), checkStatements)

-- | the outcome of one counted run of an expression over the given globals.
type Counted = Either StrictEvalError (StrictValue, StrictCost)

-- | a variable that names a global or a local binder.
named :: Text -> Expression
named = Variable . Identifier

-- | an application of one function to one explicit argument.
apply :: Expression -> Expression -> Expression
apply = Application Explicit

-- | an integer literal expression.
integer :: Integer -> Expression
integer = Literal . LitInt

-- | the sum of two expressions by the integer addition primitive.
plus :: Expression -> Expression -> Expression
plus left right = apply (apply (PrimOp IntAdd) left) right

-- | a sum of many small sums, so evaluating it takes a known number of steps.
heavyBody :: Expression
heavyBody = foldr1 plus (replicate 20 (plus (integer 1) (integer 2)))

-- | runs an expression with no erasure, a generous budget and the given globals.
countedRun :: Int -> Map Identifier Expression -> Expression -> Counted
countedRun limit definitions = evalStrictClosedCounted noStrictErasure limit definitions Set.empty

-- | runs an expression and requires it to finish.
finished :: String -> Counted -> IO (StrictValue, StrictCost)
finished label = orFail label . either (Left . show) Right

-- | one global used twice does its work once; two copies of it do it twice.
testRepeatedGlobalRunsOnce :: IO ()
testRepeatedGlobalRunsOnce = do
    let shared = Map.fromList [(Identifier "heavy", heavyBody)]
        copies = Map.fromList [(Identifier "heavyA", heavyBody), (Identifier "heavyB", heavyBody)]
    (sharedValue, sharedCost) <- finished "shared run" (countedRun 10000 shared (plus (named "heavy") (named "heavy")))
    (copiedValue, copiedCost) <- finished "copied run" (countedRun 10000 copies (plus (named "heavyA") (named "heavyB")))
    assert (sharedValue == copiedValue) "sharing a global does not change the value of a run"
    assert (sharedValue == SValLit (LitInt 120)) "the heavy global adds twenty sums of three"
    assert (strictWork sharedCost < strictWork copiedCost) "a global used twice is evaluated once, so the run does less work"
    assert (strictUnsharedSteps sharedCost == strictUnsharedSteps copiedCost) "the unshared count of a shared run is the count of the run that evaluates every use"
    assert (strictUnsharedSteps copiedCost == fromIntegral (strictWork copiedCost)) "a run that shares nothing has equal work and unshared count"
    assert (strictUnsharedSteps sharedCost > fromIntegral (strictWork sharedCost)) "sharing makes the work smaller than the unshared count"

-- | the budget limits the work of a shared run exactly, and an unshared count can pass it.
testBudgetStaysSound :: IO ()
testBudgetStaysSound = do
    let shared = Map.fromList [(Identifier "heavy", heavyBody)]
        twice = plus (named "heavy") (named "heavy")
    (_, cost) <- finished "reference run" (countedRun 10000 shared twice)
    let work = strictWork cost
    assert (either (const False) (const True) (countedRun work shared twice)) "a budget equal to the work is enough"
    assert (countedRun (work - 1) shared twice == Left (StrictStepLimitExceeded (work - 1))) "a budget one step below the work is refused"
    assert (strictUnsharedSteps cost > fromIntegral work) "the unshared count is not what the budget limits"

-- | a recursive function global still ends at the budget, and sharing does not change its count.
testRecursionIsBounded :: IO ()
testRecursionIsBounded = do
    let loopBody = Lambda Explicit (Identifier "n") Nothing (apply (named "loop") (named "n"))
        loops = Map.fromList [(Identifier "loop", loopBody)]
    assert (countedRun 50 loops (apply (named "loop") (integer 1)) == Left (StrictStepLimitExceeded 50)) "a recursive global function runs out of steps"
    let countdown =
            Lambda Explicit (Identifier "n") Nothing (apply (named "countdown") (plus (named "n") (integer 1)))
        counts = Map.fromList [(Identifier "countdown", countdown)]
    assert (countedRun 200 counts (apply (named "countdown") (integer 0)) == Left (StrictStepLimitExceeded 200)) "a global that calls itself with new arguments runs out of steps"

-- | a global that needs its own value fails with a readable error instead of looping.
testCycleIsAnError :: IO ()
testCycleIsAnError = do
    let selfDefinition = Map.fromList [(Identifier "spin", plus (named "spin") (integer 1))]
        mutualDefinition = Map.fromList [(Identifier "left", named "right"), (Identifier "right", named "left")]
    assert (countedRun 1000 selfDefinition (named "spin") == Left (StrictCyclicGlobal (Identifier "spin"))) "a global defined by itself is reported as a cycle"
    assert (countedRun 1000 mutualDefinition (named "left") == Left (StrictCyclicGlobal (Identifier "left"))) "two globals defined by each other are reported as a cycle"

-- | a global that is read again after its first use gives the same value, and a new run starts empty.
testRunsAreIndependent :: IO ()
testRunsAreIndependent = do
    let shared = Map.fromList [(Identifier "heavy", heavyBody)]
        expression = plus (named "heavy") (named "heavy")
    first <- finished "first run" (countedRun 10000 shared expression)
    second <- finished "second run" (countedRun 10000 shared expression)
    assert (first == second) "two runs of one expression cost the same, so no value is kept between runs"
    (_, alone) <- finished "single use" (countedRun 10000 shared (named "heavy"))
    assert (strictWork (snd first) < 2 * strictWork alone) "the second use inside one run reuses the value of the first"

-- | a function global is shared as a closure and its applications are all counted.
testFunctionsKeepTheirCost :: IO ()
testFunctionsKeepTheirCost = do
    let successor = Lambda Explicit (Identifier "n") Nothing (plus (named "n") (integer 1))
        functions = Map.fromList [(Identifier "bump", successor)]
        twiceBumped = apply (named "bump") (apply (named "bump") (integer 0))
    (value, cost) <- finished "function run" (countedRun 1000 functions twiceBumped)
    assert (value == SValLit (LitInt 2)) "a function global is applied at every use"
    assert (strictUnsharedSteps cost == fromIntegral (strictWork cost)) "a function global has no body to repeat, so the counts agree"

-- | the facts a checked byRun records carry the unshared count, not the work.
testRunFactsRecordUnsharedSteps :: Context -> IO ()
testRunFactsRecordUnsharedSteps base = do
    let declarations source = either (\failure -> error (show failure)) id (parseProgram source)
        twiceSource =
            Text.unlines
                [ "heavy :: Int"
                , "heavy = " <> Text.intercalate " + " (replicate 20 "(1 + 2)")
                , ""
                , "usesTwice :: Id Bool (heavy + heavy == 120) True"
                , "usesTwice = byRun (heavy + heavy == 120)"
                , ""
                ]
        copiesSource =
            Text.unlines
                [ "heavyA :: Int"
                , "heavyA = " <> Text.intercalate " + " (replicate 20 "(1 + 2)")
                , ""
                , "heavyB :: Int"
                , "heavyB = " <> Text.intercalate " + " (replicate 20 "(1 + 2)")
                , ""
                , "usesCopies :: Id Bool (heavyA + heavyB == 120) True"
                , "usesCopies = byRun (heavyA + heavyB == 120)"
                , ""
                ]
        recordedSteps source = do
            (context, _, _) <- orFail "byRun probe" (checkStatements base (declarations source))
            pure [steps | (_, _, steps) <- drop (length (contextRunFacts base)) (contextRunFacts context)]
    twice <- recordedSteps twiceSource
    copies <- recordedSteps copiesSource
    assert (length twice == 1 && length copies == 1) "each probe records one byRun fact"
    assert (twice == copies) "the recorded count of a shared run equals the count of the run with a copy of the global at each use"

-- | runs every check of the shared global evaluation.
testSharedGlobals :: Context -> IO ()
testSharedGlobals base = do
    testRepeatedGlobalRunsOnce
    testBudgetStaysSound
    testRecursionIsBounded
    testCycleIsAnError
    testRunsAreIndependent
    testFunctionsKeepTheirCost
    testRunFactsRecordUnsharedSteps base
