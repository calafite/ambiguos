{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-26
module CorePrimitiveTests (testCorePrimitives) where

import AST (Identifier (..), Literal (..), PrimOp (..), PrimType (..), Visibility (..))
import Core.Check (check, convertibleIn)
import Core.Error (CoreError (..))
import Core.Syntax (CaseAlt (..), DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), emptyGlobalEnv, typeSort)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import Evaluation.Primitive (applyPrimOp)
import Evaluation.Value (Value (..))
import Support (assert)

-- | the core computes the integer operations the elaborator computes, with the same results.
testCorePrimitives :: IO ()
testCorePrimitives = do
    testArithmetic
    testComparisons
    testStuckOperations
    testReduceInsideTerms
    testFold
    testComputedArgument
    testAgreesWithElaborator

-- | an arithmetic operation on two literals is equal to the literal it computes.
testArithmetic :: IO ()
testArithmetic = do
    assert (agree (binary IntAdd 2 3) (int 5)) "two plus three is five"
    assert (agree (binary IntSub 2 5) (int (-3))) "two minus five is minus three"
    assert (agree (binary IntMul 4 6) (int 24)) "four times six is twenty four"
    assert (agree (binary IntDiv 7 2) (int 3)) "seven divided by two is three"
    assert (agree (binary IntDiv (-7) 2) (int (-4))) "division rounds toward minus infinity"
    assert (agree (binary IntMod 7 4) (int 3)) "seven modulo four is three"
    assert (agree (binary IntMod (-7) 4) (int 1)) "the remainder takes the sign of the divisor"
    assert (agree (binary IntPow 2 10) (int 1024)) "two to the tenth is 1024"
    assert (agree (unary IntNeg 5) (int (-5))) "the negation of five is minus five"
    assert (not (agree (binary IntAdd 2 3) (int 6))) "two plus three is not six"

-- | a comparison is equal to the constructor of the boolean it computes.
testComparisons :: IO ()
testComparisons = do
    assert (agree (binary IntLt 2 3) true) "two is less than three"
    assert (agree (binary IntLt 3 2) false) "three is not less than two"
    assert (agree (binary IntLe 3 3) true) "three is at most three"
    assert (agree (binary IntGt 3 2) true) "three is more than two"
    assert (agree (binary IntGe 2 3) false) "two is not at least three"
    assert (agree (binary IntEq 4 4) true) "four equals four"
    assert (agree (binary IntNeq 4 4) false) "four does not differ from four"
    assert (not (agree (binary IntLt 2 3) false)) "two less than three is not false"

-- | an operation that has no value, or a term that is not a literal, stays unevaluated.
testStuckOperations :: IO ()
testStuckOperations = do
    assert (not (agree (binary IntDiv 1 0) (int 0))) "division by zero stays stuck"
    assert (not (agree (binary IntMod 1 0) (int 0))) "a remainder by zero stays stuck"
    assert (not (agree (binary IntPow 2 (-1)) (int 0))) "a negative power stays stuck"
    assert (agree (binary IntDiv 1 0) (binary IntDiv 1 0)) "a stuck operation equals itself"
    assert (not (agree (op2 IntAdd (Global (DefinitionRef (Identifier "unknown"))) (int 3)) (int 3))) "an unknown term is not computed"

-- | computed values are used where a type or a case needs them.
testReduceInsideTerms :: IO ()
testReduceInsideTerms = do
    assert (agree (op2 IntMul (binary IntAdd 2 3) (int 4)) (int 20)) "operands are computed first"
    assert (agree (matchBoolean (binary IntLt 2 3)) (int 1)) "a case on a comparison picks its branch"
    assert (agree (matchBoolean (binary IntGt 2 3)) (int 0)) "a case on a false comparison picks the other branch"
    assert (check environment [] (reflexivity intType (int 5)) (identity intType (binary IntAdd 2 3) (int 5)) == Right ()) "reflexivity proves that two plus three is five"
    assert (check environment [] (reflexivity intType (int 5)) (identity intType (binary IntAdd 2 3) (int 6)) /= Right ()) "reflexivity does not prove that two plus three is six"

{- | a fold over the numbers below a literal takes its rounds in order, and one over an unknown number waits.
the step here depends on the order of its rounds. a fold that is longer than the budget has no answer.
-}
testFold :: IO ()
testFold = do
    let known = Global (DefinitionRef (Identifier "unknown"))
        step = Lambda Explicit intType (Lambda Explicit intType (op2 IntAdd (op2 IntMul (Bound 0) (int 10)) (Bound 1)))
        fold rounds start = apply (apply (apply (Application Implicit (PrimitiveOp IntFold) intType) rounds) start) step
    assert (agree (fold (int 4) (int 7)) (int 70123)) "a fold takes its rounds from zero up"
    assert (not (agree (fold (int 4) (int 7)) (int 73210))) "a fold takes its rounds from the last down"
    assert (agree (fold (int 0) (int 7)) (int 7) && agree (fold (int (-3)) (int 7)) (int 7)) "a fold without a round is its start"
    assert (agree (fold (binary IntAdd 1 1) (int 7)) (int 701)) "the number of rounds is computed first"
    assert (agree (fold (int 2) known) (op2 IntAdd (op2 IntMul (op2 IntAdd (op2 IntMul known (int 10)) (int 0)) (int 10)) (int 1))) "a fold from an unknown start takes its rounds"
    assert (not (agree (fold known (int 7)) (int 7)) && agree (fold known (int 7)) (fold known (int 7))) "a fold of an unknown length waits"
    assert (convertibleIn environment [] (fold (int 1000000000000) (int 7)) (int 7) == Left ConversionFuelExhausted) "a fold that is too long gives an answer"

{- | an operation on literals is computed before it is passed on, so a loop that counts down does the same
work in every round. the loop below reads its counter twice a round, and without this rule the last round
alone would need more steps than the budget has.
-}
testComputedArgument :: IO ()
testComputedArgument = do
    let name = Identifier "countDown"
        counter = Bound 0
        countDown = Lambda Explicit intType (matchBooleanWith (op2 IntLe counter (int 0)) counter (Application Explicit (Global (DefinitionRef name)) (op2 IntSub counter (int 1))))
        looping = environment{globalDefinitions = Map.insert name countDown (globalDefinitions environment)}
        loopFrom rounds = Application Explicit (Global (DefinitionRef name)) (int rounds)
    assert (convertibleIn looping [] (loopFrom 200) (int 0) == Right True) ("counting down from 200: " ++ show (convertibleIn looping [] (loopFrom 200) (int 0)))
    assert (convertibleIn looping [] (loopFrom 200) (int 1) == Right False) "counting down from 200 ends at one"

-- | the core gives the value the elaborator's evaluator gives, for a spread of operands.
testAgreesWithElaborator :: IO ()
testAgreesWithElaborator = do
    let operands = [-7, -2, -1, 0, 1, 2, 3, 7, 10]
        operations = [IntAdd, IntSub, IntMul, IntDiv, IntMod, IntPow, IntEq, IntNeq, IntLt, IntLe, IntGt, IntGe]
        disagreements =
            [ (operation, left, right)
            | operation <- operations
            , left <- operands
            , right <- operands
            , not (matchesElaborator operation left right)
            ]
    assert (null disagreements) ("the core and the elaborator compute the same integers: " ++ show (take 3 disagreements))

-- | tell whether the core's verdict on one operation matches the elaborator's value.
matchesElaborator :: PrimOp -> Integer -> Integer -> Bool
matchesElaborator operation left right = case applyPrimOp (\_ argument -> argument) operation [VLit (LitInt left), VLit (LitInt right)] of
    VLit (LitInt value) -> agree (binary operation left right) (int value)
    VCon (Identifier "True") [] -> agree (binary operation left right) true
    VCon (Identifier "False") [] -> agree (binary operation left right) false
    VPrimOp _ _ -> not (agree (binary operation left right) (int 0)) && not (agree (binary operation left right) true) && not (agree (binary operation left right) false)
    _ -> False

-- | tell whether the core finds two closed terms convertible.
agree :: Term -> Term -> Bool
agree left right = convertibleIn environment [] left right == Right True

-- | an integer literal.
int :: Integer -> Term
int = Literal . LitInt

-- | the integer type.
intType :: Term
intType = PrimitiveType PTInt

-- | apply a term to one explicit argument.
apply :: Term -> Term -> Term
apply = Application Explicit

-- | an operation applied to two terms.
op2 :: PrimOp -> Term -> Term -> Term
op2 operation left right = apply (apply (PrimitiveOp operation) left) right

-- | an operation applied to two integer literals.
binary :: PrimOp -> Integer -> Integer -> Term
binary operation left right = op2 operation (int left) (int right)

-- | an operation applied to one integer literal.
unary :: PrimOp -> Integer -> Term
unary operation = apply (PrimitiveOp operation) . int

-- | the identity type between two terms of one type.
identity :: Term -> Term -> Term -> Term
identity domain left right = apply (apply (apply Identity domain) left) right

-- | reflexivity at a type and an end.
reflexivity :: Term -> Term -> Term
reflexivity domain end = apply (apply Reflexivity domain) end

-- | the boolean type.
booleanType :: Term
booleanType = Global (DataRef (Identifier "Bool"))

-- | a constructor of the boolean type.
booleanConstructor :: Text.Text -> Term
booleanConstructor name = Global (ConstructorRef (Identifier "Bool") (Identifier name))

-- | the boolean truth.
true :: Term
true = booleanConstructor "True"

-- | the boolean falsehood.
false :: Term
false = booleanConstructor "False"

-- | pick one for true and zero for false.
matchBoolean :: Term -> Term
matchBoolean scrutinee = matchBooleanWith scrutinee (int 1) (int 0)

-- | a case on a truth value with the results for true and for false.
matchBooleanWith :: Term -> Term -> Term -> Term
matchBooleanWith scrutinee onTrue onFalse =
    Case
        scrutinee
        (Lambda Explicit booleanType intType)
        [ ConstructorAlt (ConstructorRef (Identifier "Bool") (Identifier "False")) 0 onFalse
        , ConstructorAlt (ConstructorRef (Identifier "Bool") (Identifier "True")) 0 onTrue
        ]

-- | an environment with the boolean type.
environment :: GlobalEnv
environment =
    emptyGlobalEnv
        { globalDataDeclarations =
            Map.singleton
                (Identifier "Bool")
                (DataDecl typeSort 0 (Map.fromList [(Identifier "False", booleanType), (Identifier "True", booleanType)]))
        , globalDataConstructorOrder = Map.singleton (Identifier "Bool") [Identifier "False", Identifier "True"]
        }
