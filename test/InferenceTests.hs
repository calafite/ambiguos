{-# LANGUAGE OverloadedStrings #-}

module InferenceTests (
    testInference
  ) where

import AST (Expression (..), Identifier (..), Literal (..), PrimType (..), Visibility (..))
import qualified Data.Text as Text
import Evaluation (Neutral (..), Value (..))
import Parser (parseProgram)
import Support (assert, assertType, defineOrDie, evalOrDie, loadOrDie, orFail, parseOrDie)
import TypeChecker (Context (..), checkStatement, lookupContext, renderTypeDiagnostic, synthesize)

testInference :: IO Context
testInference = do
    preludeContext <- loadOrDie "prelude.amb"
    reversed <- evalOrDie preludeContext "reverse \"hello\""
    assert (reversed == VLit (LitString "olleh")) "prelude reverse evaluates"
    lengthValue <- evalOrDie preludeContext "length \"hello\""
    assert (lengthValue == VLit (LitInt 5)) "prelude length evaluates"
    appended <- evalOrDie preludeContext "append \"foo\" \"bar\""
    assert (appended == VLit (LitString "foobar")) "prelude string append evaluates"
    bindingsContext <- loadOrDie "bindings.amb"
    proof <- evalOrDie bindingsContext "additionZeroRight Zero"
    assert (proof == VRefl (VNeutral (NVar (Identifier "Nat"))) (VCon (Identifier "Zero") [])) "dependent proof evaluates"
    chuddyContext <- loadOrDie "chuddy.amb"
    fibonacciValue <- evalOrDie chuddyContext "fibonacci 8"
    assert (fibonacciValue == VLit (LitInt 21)) "partial fibonacci evaluates"
    lastValue <- evalOrDie chuddyContext "lastElement [1, 2, 3]"
    assert (lastValue == VCon (Identifier "Just") [(Implicit, VPrimType PTInt), (Explicit, VLit (LitInt 3))]) "polymorphic list pattern evaluates"
    inferredContext <- defineOrDie preludeContext "ronaldo x = if x then \"cio\" else \"normal\""
    assert (lookupContext (Identifier "ronaldo") inferredContext == Right (Pi Explicit (Identifier "x") (Variable (Identifier "Bool")) (Application Explicit (Variable (Identifier "List")) (PrimType PTChar)))) "boolean function infers its input type"
    ronaldoTrue <- evalOrDie inferredContext "ronaldo True"
    assert (ronaldoTrue == VLit (LitString "cio")) "inferred boolean function evaluates"
    ronaldoFalse <- evalOrDie inferredContext "ronaldo False"
    assert (ronaldoFalse == VLit (LitString "normal")) "inferred boolean function evaluates on False"
    eqContext <- defineOrDie inferredContext "ronaldoEq x = if x == True then \"cio\" else \"normal\""
    assertType eqContext "ronaldoEq" "(x :: Bool) -> List Char"
    ronaldoEqTrue <- evalOrDie eqContext "ronaldoEq True"
    assert (ronaldoEqTrue == VLit (LitString "cio")) "inferred equality function evaluates"
    inferredContext2 <- defineOrDie eqContext "addOne x = x + 1"
    assertType inferredContext2 "addOne" "(x :: Int) -> Int"
    addOneValue <- evalOrDie inferredContext2 "addOne 41"
    assert (addOneValue == VLit (LitInt 42)) "inferred arithmetic function evaluates"
    invalidExpression <- parseOrDie "True + 1"
    case synthesize preludeContext invalidExpression of
        Left _ -> pure ()
        Right _ -> assert False "invalid arithmetic is rejected"
    floatSum <- evalOrDie preludeContext "1.5 + 1"
    assert (floatSum == VLit (LitFloat 2.5)) "mixed int/float arithmetic coerces to float"
    polymorphicContext <- defineOrDie inferredContext2 "myId x = x\nmyApply f x = f x"
    assertType polymorphicContext "myId" "{a :: Type} -> (x :: a) -> a"
    assertType polymorphicContext "myApply" "{a :: Type} -> {b :: Type} -> (f :: a -> b) -> (x :: a) -> b"
    myIdTrue <- evalOrDie polymorphicContext "myId True"
    myIdInt <- evalOrDie polymorphicContext "myId 42"
    assert (myIdTrue == VCon (Identifier "True") []) "generalized identity accepts Bool"
    assert (myIdInt == VLit (LitInt 42)) "generalized identity accepts Int"
    myApplyValue <- evalOrDie polymorphicContext "myApply not True"
    assert (myApplyValue == VCon (Identifier "False") []) "generalized application evaluates"
    eqExpr <- parseOrDie "(==)"
    (_, eqSynthType, eqGoals) <- orFail "synthesize (==)" (synthesize preludeContext eqExpr)
    assert (null eqGoals) "synthesizing (==) leaves no goals"
    assert
        ( case eqSynthType of
            Pi Implicit paramA (Universe _) (Pi Instance _ (Application Explicit (Variable (Identifier "Eq")) (Variable paramA')) (Pi Explicit _ (Variable paramA'') (Pi Explicit _ (Variable paramA''') (Variable (Identifier "Bool"))))) ->
                paramA == paramA' && paramA == paramA'' && paramA == paramA'''
            _ -> False
        )
        "synthesizing (==) generalizes Eq a => a -> a -> Bool"
    eqPolyContext <- defineOrDie polymorphicContext "eqVal x y = x == y\nmyFmap g xs = fmap g xs"
    assertType eqPolyContext "eqVal" "{a :: Type} -> {{_dict :: Eq a}} -> (x :: a) -> (y :: a) -> Bool"
    eqInt <- evalOrDie eqPolyContext "eqVal 1 1"
    eqBool <- evalOrDie eqPolyContext "eqVal True False"
    assert (eqInt == VCon (Identifier "True") []) "generalized eqVal works on Int"
    assert (eqBool == VCon (Identifier "False") []) "generalized eqVal works on Bool"
    fmapMaybe <- evalOrDie eqPolyContext "myFmap (\\x -> x + 1) (Just 4)"
    fmapList <- evalOrDie eqPolyContext "myFmap (\\x -> x + 1) [1, 2]"
    assert (fmapMaybe == VCon (Identifier "Just") [(Implicit, VPrimType PTInt), (Explicit, VLit (LitInt 5))]) "generalized myFmap works on Maybe"
    assert
        ( fmapList
            == VCon
                (Identifier ":")
                [ (Implicit, VPrimType PTInt)
                , (Explicit, VLit (LitInt 2))
                , (Explicit, VCon (Identifier ":") [(Implicit, VPrimType PTInt), (Explicit, VLit (LitInt 3)), (Explicit, VCon (Identifier "[]") [(Implicit, VPrimType PTInt)])])
                ]
        )
        "generalized myFmap works on List"
    holeProgram <- orFail "hole parse"
        (parseProgram "foo :: Int -> Int\nfoo x = _")
    case holeProgram of
        [holeStatement] -> do
            (holeContext, _, goals) <- orFail "hole typecheck" (checkStatement preludeContext holeStatement)
            assert (not (null goals)) "explicit holes report unsolved goals"
            assert (lookupContext (Identifier "foo") holeContext == Right (Pi Explicit (Identifier "_") (PrimType PTInt) (PrimType PTInt))) "explicit holes keep the declared type"
        _ -> assert False "hole program has a single definition"
    tupleLet <- evalOrDie preludeContext "let (a, b) = (1, 2) in a + b"
    assert (tupleLet == VLit (LitInt 3)) "tuple let binding evaluates"
    tupleLam <- evalOrDie preludeContext "(\\(x, y) -> x + y) (1, 2)"
    assert (tupleLam == VLit (LitInt 3)) "tuple lambda evaluates"
    guarded <- evalOrDie preludeContext "case 1 of { x | x == 1 -> 2 ; _ -> 3 }"
    assert (guarded == VLit (LitInt 2)) "case guard evaluates"
    asPat <- evalOrDie preludeContext "case True of { b@_ -> b ; _ -> False }"
    assert (asPat == VCon (Identifier "True") []) "as-pattern binds the whole scrutinee"
    namedMetaExpr <- parseOrDie "(Nothing :: Int)"
    case synthesize preludeContext namedMetaExpr of
        Left diag ->
            let rendered = renderTypeDiagnostic Nothing Nothing diag
             in do
                 assert ("?a" `Text.isInfixOf` rendered) ("diagnostic names implicit meta after binder: " ++ Text.unpack rendered)
                 assert ("Expected: Int  |  Actual: Maybe ?a" `Text.isInfixOf` rendered) ("compact type mismatch prints side by side: " ++ Text.unpack rendered)
        Right _ -> assert False "Nothing :: Int should fail typechecking"
    longMismatch <- parseOrDie "(True :: (Int -> Int) -> (Int -> Int) -> (Int -> Int) -> Int)"
    case synthesize preludeContext longMismatch of
        Left diag ->
            let rendered = renderTypeDiagnostic Nothing Nothing diag
             in assert ("\n  Actual:   Bool" `Text.isInfixOf` rendered) ("long type mismatch aligns Expected and Actual on separate lines: " ++ Text.unpack rendered)
        Right _ -> assert False "long mismatch should fail typechecking"
    primExhaustive <- parseOrDie "case (1 :: Int) of { 1 -> 0 }"
    case synthesize preludeContext primExhaustive of
        Left diag ->
            let rendered = renderTypeDiagnostic Nothing Nothing diag
             in assert ("primitive type 'Int'" `Text.isInfixOf` rendered) ("primitive non-exhaustive match prints 'Int': " ++ Text.unpack rendered)
        Right _ -> assert False "non-exhaustive primitive case should fail"
    pure preludeContext
