{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-23
module WellFoundedTests (testWellFounded, wellFoundedPreamble) where

import AST (Expression (..), Identifier (..))
import Compiler.LIR (LModule (..))
import Compiler.LIR.Erase (EraseError (..), eraseSelectedDefinitions, reachableDefinitions)
import Compiler.LIR.Eval (LValue (..), evalModule)
import Compiler.LIR.Lint (lintModule)
import Core.Gate (verifyCoreContext)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation.Strict (StrictErasure (..), StrictEvalError (..), StrictValue (..), evalStrictClosedErased)
import ProbeSupport (assertAccepted, assertRejected, checkText, constructorNames, strictNat)
import Support (assert)
import TypeChecker (Context (..))
import TypeChecker.ProofErasure (strictErasure)

{- | the declarations every probe builds on: a strict order on the naturals as an
equation between booleans, a proof that it is well founded written with the
accessibility predicate of the prelude, a function defined by well founded
recursion, and a version of it that is given a looping proof of accessibility.
-}
wellFoundedPreamble :: Text
wellFoundedPreamble =
    Text.unlines
        [ "data Or (p q :: Prop) :: Prop where"
        , "    OrLeft :: p -> Or p q"
        , "    OrRight :: q -> Or p q"
        , ""
        , "greaterThan :: Nat -> Nat -> Bool"
        , "greaterThan Zero b = False"
        , "greaterThan (Succ a) Zero = True"
        , "greaterThan (Succ a) (Succ b) = greaterThan a b"
        , ""
        , "NatLt :: Nat -> Nat -> Prop"
        , "NatLt y x = Id Bool (greaterThan x y) True"
        , ""
        , "succCongruence :: (a b :: Nat) -> Id Nat a b -> Id Nat (Succ a) (Succ b)"
        , "succCongruence a b p = case p of { Refl -> Refl Nat (Succ a) }"
        , ""
        , "liftSplit :: (a k :: Nat) -> Or (Id Nat a k) (Id Bool (greaterThan k a) True) -> Or (Id Nat (Succ a) (Succ k)) (Id Bool (greaterThan k a) True)"
        , "liftSplit a k (OrLeft e) = OrLeft (succCongruence a k e)"
        , "liftSplit a k (OrRight l) = OrRight l"
        , ""
        , "splitLess :: (y k :: Nat) -> NatLt y (Succ k) -> Or (Id Nat y k) (NatLt y k)"
        , "splitLess Zero Zero p = OrLeft (Refl Nat Zero)"
        , "splitLess (Succ a) Zero p = abort (Or (Id Nat (Succ a) Zero) (NatLt (Succ a) Zero)) (idToIsTrue p)"
        , "splitLess Zero (Succ k) p = OrRight (Refl Bool True)"
        , "splitLess (Succ a) (Succ k) p = liftSplit a k (splitLess a k p)"
        , ""
        , "ltStep :: (k :: Nat) -> Acc Nat NatLt k -> (y :: Nat) -> NatLt y (Succ k) -> Acc Nat NatLt y"
        , "ltStep k acc y p = case splitLess y k p of"
        , "    OrLeft e -> case e of { Refl -> acc }"
        , "    OrRight l -> accInv y acc l"
        , ""
        , "noBelowZero :: (y :: Nat) -> Id Bool (greaterThan Zero y) True -> Acc Nat NatLt y"
        , "noBelowZero y h = abort (Acc Nat NatLt y) (idToIsTrue h)"
        , ""
        , "natAcc :: (n :: Nat) -> Acc Nat NatLt n"
        , "natAcc Zero = AccIntro {Nat} {NatLt} Zero noBelowZero"
        , "natAcc (Succ k) = AccIntro {Nat} {NatLt} (Succ k) (ltStep k (natAcc k))"
        , ""
        , "natLtWf :: WellFounded Nat NatLt"
        , "natLtWf = natAcc"
        , ""
        , "twoAbove :: (k :: Nat) -> NatLt k (Succ (Succ k))"
        , "twoAbove Zero = Refl Bool True"
        , "twoAbove (Succ k) = twoAbove k"
        , ""
        , "halfStep :: (n :: Nat) -> ((y :: Nat) -> NatLt y n -> Nat) -> Nat"
        , "halfStep Zero rec = Zero"
        , "halfStep (Succ Zero) rec = Zero"
        , "halfStep (Succ (Succ k)) rec = Succ (rec k (twoAbove k))"
        , ""
        , "half :: Nat -> Nat"
        , "half = wellFoundedFix natLtWf halfStep"
        , ""
        , "four :: Nat"
        , "four = Succ (Succ (Succ (Succ Zero)))"
        , ""
        , "six :: Nat"
        , "six = Succ (Succ four)"
        , ""
        , "isTwo :: Nat -> Bool"
        , "isTwo (Succ (Succ Zero)) = True"
        , "isTwo _ = False"
        , ""
        , "partial looping :: {x :: Nat} -> Acc Nat NatLt x -> Acc Nat NatLt x"
        , "looping p = looping p"
        , ""
        , "halfLoop :: Nat -> Nat"
        , "halfLoop n = accRec {Nat} {NatLt} {\\x -> Nat} halfStep n (looping (natAcc n))"
        , ""
        , "partial loopNat :: Nat -> Nat"
        , "loopNat n = loopNat n"
        , ""
        , "halfCase :: Nat -> Nat"
        , "halfCase n = accRec {Nat} {NatLt} {\\x -> Nat} halfStep n (case loopNat Zero of { Zero -> natAcc n; Succ k -> natAcc n })"
        , ""
        , "halfSix :: Nat"
        , "halfSix = half six"
        , ""
        , "halfLoopSix :: Nat"
        , "halfLoopSix = halfLoop six"
        , ""
        , "halfCaseSix :: Nat"
        , "halfCaseSix = halfCase six"
        , ""
        ]

-- | programs that must check in the elaborator and in the core.
acceptedProbes :: [(String, Text)]
acceptedProbes =
    [ ("halving by well founded recursion computes", "halfFour :: Id Nat (half four) (Succ (Succ Zero))\nhalfFour = Refl Nat (Succ (Succ Zero))\n")
    , ("the recursor computes on the constructor of accessibility", "accComputes :: Id Nat (accRec {Nat} {NatLt} {\\x -> Nat} halfStep Zero (natAcc Zero)) Zero\naccComputes = Refl Nat Zero\n")
    , ("the fixed point follows its functional", "fixEquation :: Id Nat (wellFoundedFix natLtWf halfStep six) (halfStep six (\\y h -> wellFoundedFix natLtWf halfStep y))\nfixEquation = Refl Nat (Succ (Succ (Succ Zero)))\n")
    , ("two proofs of accessibility are interchangeable", "accIrrelevant :: (x :: Nat) -> (p q :: Acc Nat NatLt x) -> Id Nat (accRec {Nat} {NatLt} {\\z -> Nat} halfStep x p) (accRec {Nat} {NatLt} {\\z -> Nat} halfStep x q)\naccIrrelevant x p q = Refl Nat (accRec {Nat} {NatLt} {\\z -> Nat} halfStep x p)\n")
    , ("a looping partial proof is irrelevant in conversion", "loopIrrelevant :: (n :: Nat) -> (p :: Acc Nat NatLt n) -> Id Nat (accRec {Nat} {NatLt} {\\z -> Nat} halfStep n (looping p)) (accRec {Nat} {NatLt} {\\z -> Nat} halfStep n p)\nloopIrrelevant n p = Refl Nat (accRec {Nat} {NatLt} {\\z -> Nat} halfStep n p)\n")
    , ("a run computes by well founded recursion", "okHalf :: Id Bool (isTwo (half four)) True\nokHalf = byRun (isTwo (half four))\n")
    , ("a run never evaluates a looping proof of accessibility", "okLooping :: Id Bool (isTwo (halfLoop four)) True\nokLooping = byRun (isTwo (halfLoop four))\n")
    , ("recursion on the number beside a match on accessibility, one clause per number", oneAbovePrelude <> "accDepth :: (x :: Nat) -> Acc Nat NatLt x -> Nat\naccDepth Zero (AccIntro _ h) = Zero\naccDepth (Succ k) (AccIntro _ h) = Succ (accDepth k (h k (oneAbove k)))\n")
    , ("recursion on the number beside a match on accessibility, a match on the number after it", oneAbovePrelude <> "accDepth :: (x :: Nat) -> Acc Nat NatLt x -> Nat\naccDepth x (AccIntro _ h) = case x of\n    Zero -> Zero\n    Succ k -> Succ (accDepth k (h k (oneAbove k)))\n")
    , ("accessibility of a predecessor", "predecessorAcc :: Acc Nat NatLt four -> Acc Nat NatLt (Succ (Succ (Succ Zero)))\npredecessorAcc p = accInv (Succ (Succ (Succ Zero))) p (Refl Bool True)\n")
    ]

-- | programs that must be refused, with text the diagnostic must contain.
rejectedProbes :: [(String, Text, Text)]
rejectedProbes =
    [ ("a proof of accessibility for a relation that relates everything", alwaysPrelude <> "bad :: (x :: Nat) -> Acc Nat Always x\nbad x = AccIntro {Nat} {Always} x (\\y h -> bad y)\n", "Non-terminating")
    , ("a local function cannot loop to build accessibility", alwaysPrelude <> "bad :: (x :: Nat) -> Acc Nat Always x\nbad x = go x\n  where\n    go :: (z :: Nat) -> Acc Nat Always z\n    go z = AccIntro {Nat} {Always} z (\\y h -> go y)\n", "Non-terminating")
    , ("a partial proof needs a witness", alwaysPrelude <> "partial bad :: (x :: Nat) -> Acc Nat Always x\nbad x = AccIntro {Nat} {Always} x (\\y h -> bad y)\n", "total witness")
    , ("a partial proof of well foundedness needs a witness", alwaysPrelude <> "partial badWf :: WellFounded Nat Always\nbadWf x = AccIntro {Nat} {Always} x (\\y h -> badWf y)\n", "total witness")
    , ("an inverse that rebuilds the proof does not decrease", alwaysPrelude <> "loopInv :: (x :: Nat) -> Acc Nat Always x -> Acc Nat Always x\nloopInv x (AccIntro _ h) = loopInv x (AccIntro {Nat} {Always} x h)\n", "Non-terminating")
    , ("a vacuous partial proof cannot be used to prove accessibility", alwaysPrelude <> "partial vacuous :: Acc Nat Always Zero -> Acc Nat Always Zero\nvacuous p = vacuous p\n\nuseIt :: Acc Nat Always Zero\nuseIt = vacuous useIt\n", "Non-terminating")
    , ("accessibility cannot be negative", "data Bad :: Prop where\n    MkBad :: (Bad -> Void) -> Bad\n", "positive")
    , ("the recursor does not eliminate into a proposition", "badMotive :: (x :: Nat) -> Acc Nat NatLt x -> Id Nat x x\nbadMotive = accRec {Nat} {NatLt} {\\x -> Id Nat x x} (\\x rec -> Refl Nat x)\n", "Type mismatch")
    , ("a proposition that keeps data cannot be read", "data Hid :: Nat -> Prop where\n    MkHid :: (n :: Nat) -> Hid Zero\n\nhidden :: Hid Zero -> Nat\nhidden (MkHid n) = n\n", "cannot eliminate proposition")
    , ("the fixed point does not compute on an assumed proof", "stuckFix :: (wf :: WellFounded Nat NatLt) -> Id Nat (wellFoundedFix wf halfStep Zero) Zero\nstuckFix wf = Refl Nat Zero\n", "Type mismatch")
    , ("a looping partial proof does not compute in the kernel", "kernelLoop :: Id Nat (halfLoop four) (Succ (Succ Zero))\nkernelLoop = Refl Nat (Succ (Succ Zero))\n", "Type mismatch")
    , ("a run cannot read the data an accessibility proof was built for", "accIndex :: {a :: Type} -> {r :: a -> a -> Prop} -> {x :: a} -> Acc a r x -> a\naccIndex (AccIntro y _) = y\n\nreadsIndex :: Id Bool (isTwo (accIndex (natAcc four))) True\nreadsIndex = byRun (isTwo (accIndex (natAcc four)))\n", "cannot inspect an erased value")
    , ("an applied match hands an argument that is not smaller to the call", alwaysPrelude <> "badApplied :: (x :: Nat) -> Acc Nat Always x -> Nat\nbadApplied x acc = (case x of { Zero -> \\a -> Zero; Succ k -> \\a -> Succ (badApplied x a) }) acc\n", "Non-terminating")
    , ("clauses with different numbers of patterns are refused before the columns are ordered", oneAbovePrelude <> "accMixed :: (x :: Nat) -> Acc Nat NatLt x -> Nat\naccMixed Zero = \\acc -> Zero\naccMixed (Succ k) (AccIntro _ h) = Succ (accMixed k (h k (oneAbove k)))\n", "expects 1 arguments")
    , ("a false claim is not accepted by a run", "falseHalf :: Id Bool (isTwo (half six)) True\nfalseHalf = byRun (isTwo (half six))\n", "did not evaluate to True")
    ]

-- | the proof that a number is below its successor, which the recursion on accessibility probes use.
oneAbovePrelude :: Text
oneAbovePrelude = "oneAbove :: (k :: Nat) -> NatLt k (Succ k)\noneAbove Zero = Refl Bool True\noneAbove (Succ k) = oneAbove k\n\n"

-- | the relation that relates every pair, which has no accessible element.
alwaysPrelude :: Text
alwaysPrelude = "Always :: Nat -> Nat -> Prop\nAlways y x = Id Nat Zero Zero\n\n"

-- | run every probe against a context that already has the prelude.
testWellFounded :: Context -> IO ()
testWellFounded preludeContext = do
    base <- checkText "well founded preamble" preludeContext wellFoundedPreamble
    assert (verifyCoreContext base == Right ()) "the core rejected the well founded preamble"
    mapM_ (assertAccepted base) acceptedProbes
    mapM_ (assertRejected base) rejectedProbes
    testStrictRuns base
    testCompiledRuns base
    testCompilerRefusesIndexRead base
    testConversionFuel base
    testConstructorErasure base

-- | the strict evaluator recurses on the data and never reads or runs a proof of accessibility.
testStrictRuns :: Context -> IO ()
testStrictRuns base = do
    let evaluates name = fmap fst (evalStrictClosedErased (strictErasure base) 20000 (contextValues base) (constructorNames base) (Variable (Identifier name)))
    assert (evaluates "halfSix" == Right (strictNat 3)) "a strict run computes by well founded recursion"
    assert (evaluates "halfLoopSix" == Right (strictNat 3)) "a strict run never evaluates a looping proof of accessibility"
    assert (evaluates "halfCaseSix" == Right (strictNat 3)) "a strict run never evaluates a proof argument that is a match on a looping function"
    assert (evaluates "natLtWf" == Right SValProof) "a strict run never evaluates a proof of well foundedness"
    assert (evaluates "looping" == Right SValProof) "a strict run never evaluates a function into proofs"
    let limited = evalStrictClosedErased (strictErasure base) 20 (contextValues base) (constructorNames base) (Variable (Identifier "halfSix"))
    assert (limited == Left (StrictStepLimitExceeded 20)) "well founded recursion still ends at the step budget"

-- | the compiler drops the proof of accessibility and recurses on the data.
testCompiledRuns :: Context -> IO ()
testCompiledRuns base =
    case eraseSelectedDefinitions base (reachableDefinitions base (map Identifier ["halfSix", "halfLoopSix", "halfCaseSix", "looping", "natLtWf"])) of
        Left errors -> assert False ("the well founded probes failed to erase: " ++ show errors)
        Right lmodule -> do
            let value count = foldr (\_ inner -> constructed "Succ" [inner]) (constructed "Zero" []) [1 .. count :: Int]
                constructed name arguments = case Map.lookup (Identifier name) (lmoduleConstructors lmodule) of
                    Just tag -> LValCon tag arguments
                    Nothing -> LValErased
            assert (lintModule lmodule == Right ()) ("the erased well founded probes lint: " ++ show (lintModule lmodule))
            assert (evalModule lmodule (Identifier "halfSix") == Right (value 3)) "compiled code computes by well founded recursion"
            assert (evalModule lmodule (Identifier "halfLoopSix") == Right (value 3)) "compiled code never evaluates a looping proof of accessibility"
            assert (evalModule lmodule (Identifier "halfCaseSix") == Right (value 3)) "compiled code never evaluates a proof argument that is a match on a looping function"
            assert (Map.notMember (Identifier "looping") (lmoduleDeclarations lmodule)) "a function into proofs has no compiled body"
            assert (Map.notMember (Identifier "natLtWf") (lmoduleDeclarations lmodule)) "a proof of well foundedness has no compiled body"

-- | the compiler refuses to read data out of a proof of accessibility.
testCompilerRefusesIndexRead :: Context -> IO ()
testCompilerRefusesIndexRead base = do
    updated <- checkText "index read" base "accIndex :: (x :: Nat) -> Acc Nat NatLt x -> Nat\naccIndex x (AccIntro y _) = y\n\nindexOfFour :: Nat\nindexOfFour = accIndex four (natAcc four)\n"
    assert
        ( case eraseSelectedDefinitions updated [Identifier "accIndex"] of
            Left errors -> any isUnavailable errors
            Right _ -> False
        )
        "the compiler refuses a match that reads the data of a proof"
  where
    isUnavailable failure = case failure of
        UnavailableRuntimeArgument{} -> True
        _ -> False

-- | a natural number as source text.
numeral :: Int -> Text
numeral count
    | count <= 0 = "Zero"
    | otherwise = "(Succ " <> numeral (count - 1) <> ")"

-- | a claim that halving a number gives half of it, proved by reflexivity.
halvingClaim :: Int -> Text
halvingClaim count = "sized :: Id Nat (half " <> numeral (2 * count) <> ") " <> numeral count <> "\nsized = Refl Nat " <> numeral count <> "\n"

-- | comparing a large unfolding runs out of the core budget and says so in plain words, while a small one checks.
testConversionFuel :: Context -> IO ()
testConversionFuel base = do
    small <- checkText "small halving" base (halvingClaim 5)
    assert (verifyCoreContext small == Right ()) "the core checks a small unfolding of well founded recursion"
    large <- checkText "large halving" base (halvingClaim 20)
    assert (either (Text.isInfixOf "conversion step budget") (const False) (verifyCoreContext large)) "the core reports a large unfolding as an exhausted budget in plain words"

-- | the constructor of accessibility keeps its data field and drops its field of proofs, and is the only constructor of a proposition.
testConstructorErasure :: Context -> IO ()
testConstructorErasure base = do
    let erasure = strictErasure base
        constructor = Identifier "AccIntro"
    assert (erasureConstructorFields erasure constructor == [False, True]) "the function into proofs of the constructor of accessibility is a proof field and its element is data"
    assert (erasureSoleConstructor erasure constructor) "the constructor of accessibility is the only constructor of its proposition"
    assert (erasureNameIsProof erasure (Identifier "natLtWf")) "a proof of well foundedness is a proof"
    assert (not (erasureNameIsProof erasure (Identifier "half"))) "a function defined by well founded recursion is not a proof"
