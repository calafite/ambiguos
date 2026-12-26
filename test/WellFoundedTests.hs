{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-26
module WellFoundedTests (testWellFounded, wellFoundedPreamble) where

import AST (Expression (..), Identifier (..))
import Compiler.LIR (LModule (..))
import Compiler.LIR.Erase (EraseError (..), eraseSelectedDefinitions, reachableDefinitions)
import Compiler.LIR.Eval (LValue (..), evalModule)
import Compiler.LIR.Lint (lintModule)
import Core.Gate (axiomUses, verifyCoreContext)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation.Strict (StrictErasure (..), StrictEvalError (..), StrictValue (..), evalStrictClosedErased)
import qualified Module
import Parser (parseProgram)
import ProbeSupport (assertAccepted, assertRejected, checkText, constructorNames, strictNat)
import Support (assert, orFail)
import TypeChecker (Context (..), checkStatements, renderTypeDiagnostic)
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
    [ ( "halving by well founded recursion proved by unfolding equation chain"
      , Text.unlines
            [ "infixr 1 ==< >=="
            , ""
            , "halfEq :: (n :: Nat) -> Id Nat (half n) (halfStep n (\\y _ -> half y))"
            , "halfEq n = wellFoundedFixEq natLtWf halfStep n"
            , ""
            , "two :: Nat"
            , "two = Succ (Succ Zero)"
            , ""
            , "halfFour :: Id Nat (half four) two"
            , "halfFour ="
            , "    half four ==< halfEq four >=="
            , "    Succ (half two) ==< cong Succ (halfEq two) >=="
            , "    Succ (Succ (half Zero)) ==< cong (\\n -> Succ (Succ n)) (halfEq Zero) >=="
            , "    qed two"
            ]
      )
    , ( "the recursor satisfies its unfolding equation on the constructor of accessibility"
      , "accComputes :: Id Nat (accRec {Nat} {NatLt} {\\x -> Nat} halfStep Zero (natAcc Zero)) Zero\naccComputes = accRecEq {Nat} {NatLt} {\\x -> Nat} halfStep Zero (natAcc Zero)\n"
      )
    , ( "the fixed point follows its functional by wellFoundedFixEq"
      , "fixEquation :: Id Nat (wellFoundedFix natLtWf halfStep six) (halfStep six (\\y h -> wellFoundedFix natLtWf halfStep y))\nfixEquation = wellFoundedFixEq natLtWf halfStep six\n"
      )
    , ( "accRecEq holds under a general binder"
      , "accRecEqUnder :: (a :: Type) -> (r :: a -> a -> Prop) -> (c :: a -> Type) -> (f :: (x :: a) -> ((y :: a) -> r y x -> c y) -> c x) -> (x :: a) -> (h :: Acc a r x) -> Id (c x) (accRec {a} {r} {c} f x h) (f x (\\y ry -> accRec {a} {r} {c} f y (accInv y h ry)))\naccRecEqUnder a r c f x h = accRecEq {a} {r} {c} f x h\n"
      )
    , ( "wellFoundedFixEq holds under a general binder"
      , "wfFixEqUnder :: (a :: Type) -> (r :: a -> a -> Prop) -> (c :: a -> Type) -> (wf :: WellFounded a r) -> (f :: (x :: a) -> ((y :: a) -> r y x -> c y) -> c x) -> (x :: a) -> Id (c x) (wellFoundedFix {a} {r} {c} wf f x) (f x (\\y _ -> wellFoundedFix {a} {r} {c} wf f y))\nwfFixEqUnder a r c wf f x = wellFoundedFixEq {a} {r} {c} wf f x\n"
      )
    , ( "accInduction proves a proposition by well founded induction"
      , oneAbovePrelude
            <> Text.unlines
                [ "addZeroStep :: (n :: Nat) -> ((y :: Nat) -> NatLt y n -> Id Nat (addition y Zero) y) -> Id Nat (addition n Zero) n"
                , "addZeroStep Zero _ = Refl Nat Zero"
                , "addZeroStep (Succ k) ih = cong Succ (ih k (oneAbove k))"
                , ""
                , "addZeroByAcc :: (n :: Nat) -> Id Nat (addition n Zero) n"
                , "addZeroByAcc n = accInduction {Nat} {NatLt} {\\k -> Id Nat (addition k Zero) k} addZeroStep n (natAcc n)"
                ]
      )
    , ( "a type computed by well founded recursion transports values along its equation"
      , Text.unlines
            [ "DecodeBool :: Bool -> Type"
            , "DecodeBool True = Nat"
            , "DecodeBool False = Void"
            , ""
            , "codeStep :: (n :: Nat) -> ((y :: Nat) -> NatLt y n -> Bool) -> Bool"
            , "codeStep Zero _ = True"
            , "codeStep (Succ _) _ = False"
            , ""
            , "code :: Nat -> Bool"
            , "code = wellFoundedFix natLtWf codeStep"
            , ""
            , "codeEq :: Id Bool (code Zero) True"
            , "codeEq = wellFoundedFixEq natLtWf codeStep Zero"
            , ""
            , "decodedValue :: DecodeBool (code Zero)"
            , "decodedValue = transport DecodeBool (symmetry codeEq) Zero"
            ]
      )
    , ( "index returned from implicit parameter without matching AccIntro"
      , "accIndex :: {a :: Type} -> {r :: a -> a -> Prop} -> {x :: a} -> Acc a r x -> a\naccIndex _ = x\n\nindexFour :: Id Nat (accIndex (natAcc four)) four\nindexFour = Refl Nat four\n"
      )
    , ("two proofs of accessibility are interchangeable", "accIrrelevant :: (x :: Nat) -> (p q :: Acc Nat NatLt x) -> Id Nat (accRec {Nat} {NatLt} {\\z -> Nat} halfStep x p) (accRec {Nat} {NatLt} {\\z -> Nat} halfStep x q)\naccIrrelevant x p q = Refl Nat (accRec {Nat} {NatLt} {\\z -> Nat} halfStep x p)\n")
    , ("a looping partial proof is irrelevant in conversion", "loopIrrelevant :: (n :: Nat) -> (p :: Acc Nat NatLt n) -> Id Nat (accRec {Nat} {NatLt} {\\z -> Nat} halfStep n (looping p)) (accRec {Nat} {NatLt} {\\z -> Nat} halfStep n p)\nloopIrrelevant n p = Refl Nat (accRec {Nat} {NatLt} {\\z -> Nat} halfStep n p)\n")
    , ("a run computes by well founded recursion", "okHalf :: Id Bool (isTwo (half four)) True\nokHalf = byRun (isTwo (half four))\n")
    , ("a run never evaluates a looping proof of accessibility", "okLooping :: Id Bool (isTwo (halfLoop four)) True\nokLooping = byRun (isTwo (halfLoop four))\n")
    , ("recursion on the number beside accessibility, one clause per number", oneAbovePrelude <> "accDepth :: (x :: Nat) -> Acc Nat NatLt x -> Nat\naccDepth Zero acc = Zero\naccDepth (Succ k) acc = Succ (accDepth k (accInv k acc (oneAbove k)))\n")
    , ("recursion on the number beside accessibility, a match on the number in the body", oneAbovePrelude <> "accDepth :: (x :: Nat) -> Acc Nat NatLt x -> Nat\naccDepth x acc = case x of\n    Zero -> Zero\n    Succ k -> Succ (accDepth k (accInv k acc (oneAbove k)))\n")
    , ("recursion on the number beside a match on accessibility into a proposition", oneAbovePrelude <> "accDepthProp :: (x :: Nat) -> Acc Nat NatLt x -> Id Nat x x\naccDepthProp Zero (AccIntro _ h) = Refl Nat Zero\naccDepthProp (Succ k) (AccIntro _ h) = cong Succ (accDepthProp k (h k (oneAbove k)))\n")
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
    , ("accInduction does not eliminate into data", "badInd :: (x :: Nat) -> Acc Nat NatLt x -> Nat\nbadInd = accInduction {Nat} {NatLt} {\\x -> Nat} (\\x ih -> Zero)\n", "Type mismatch")
    , ("Refl does not unfold half and reports well founded recursion hint", "halfFour :: Id Nat (half four) (Succ (Succ Zero))\nhalfFour = Refl Nat (Succ (Succ Zero))\n", "'half' is defined by well founded recursion, which Refl does not unfold. Use wellFoundedFixEq, or byRun for a test, or define it with measureFix.")
    , ("bare Refl does not unfold half and reports well founded recursion hint", "halfFour :: Id Nat (half four) (Succ (Succ Zero))\nhalfFour = Refl\n", "'half' is defined by well founded recursion, which Refl does not unfold. Use wellFoundedFixEq, or byRun for a test, or define it with measureFix.")
    , ("Refl does not unfold accRec on natAcc Zero and reports hint", "accComputes :: Id Nat (accRec {Nat} {NatLt} {\\x -> Nat} halfStep Zero (natAcc Zero)) Zero\naccComputes = Refl Nat Zero\n", "'accRec' is defined by well founded recursion, which Refl does not unfold. Use wellFoundedFixEq, or byRun for a test, or define it with measureFix.")
    , ("Refl does not unfold wellFoundedFix and reports hint", "fixEquation :: Id Nat (wellFoundedFix natLtWf halfStep six) (halfStep six (\\y h -> wellFoundedFix natLtWf halfStep y))\nfixEquation = Refl Nat (Succ (Succ (Succ Zero)))\n", "'wellFoundedFix' is defined by well founded recursion, which Refl does not unfold. Use wellFoundedFixEq, or byRun for a test, or define it with measureFix.")
    , ("Refl does not unfold a boolean test on half and names half", "halfTwoBool :: Id Bool (isTwo (half four)) True\nhalfTwoBool = Refl Bool True\n", "'half' is defined by well founded recursion, which Refl does not unfold. Use wellFoundedFixEq, or byRun for a test, or define it with measureFix.")
    , ("control: swapped accRecEq under a binder is refused", "badAccRecEq :: (a :: Type) -> (r :: a -> a -> Prop) -> (c :: a -> Type) -> (f :: (x :: a) -> ((y :: a) -> r y x -> c y) -> c x) -> (x :: a) -> (h :: Acc a r x) -> Id (c x) (f x (\\y ry -> accRec {a} {r} {c} f y (accInv y h ry))) (accRec {a} {r} {c} f x h)\nbadAccRecEq a r c f x h = accRecEq {a} {r} {c} f x h\n", "Type mismatch")
    , ("control: swapped wellFoundedFixEq under a binder is refused", "badWfFixEq :: (a :: Type) -> (r :: a -> a -> Prop) -> (c :: a -> Type) -> (wf :: WellFounded a r) -> (f :: (x :: a) -> ((y :: a) -> r y x -> c y) -> c x) -> (x :: a) -> Id (c x) (f x (\\y _ -> wellFoundedFix {a} {r} {c} wf f y)) (wellFoundedFix {a} {r} {c} wf f x)\nbadWfFixEq a r c wf f x = wellFoundedFixEq {a} {r} {c} wf f x\n", "Type mismatch")
    , ("control: a type computed by well founded recursion does not unfold without transport", "DecodeBool :: Bool -> Type\nDecodeBool True = Nat\nDecodeBool False = Void\ncodeStep :: (n :: Nat) -> ((y :: Nat) -> NatLt y n -> Bool) -> Bool\ncodeStep Zero _ = True\ncodeStep (Succ _) _ = False\ncode :: Nat -> Bool\ncode = wellFoundedFix natLtWf codeStep\nbadVal :: DecodeBool (code Zero)\nbadVal = Zero\n", "Type mismatch")
    , ("a proposition that keeps data cannot be read", "data Hid :: Nat -> Prop where\n    MkHid :: (n :: Nat) -> Hid Zero\n\nhidden :: Hid Zero -> Nat\nhidden (MkHid n) = n\n", "cannot eliminate proposition")
    , ("the fixed point does not compute on an assumed proof", "stuckFix :: (wf :: WellFounded Nat NatLt) -> Id Nat (wellFoundedFix wf halfStep Zero) Zero\nstuckFix wf = Refl Nat Zero\n", "Type mismatch")
    , ("a looping partial proof does not compute in the kernel", "kernelLoop :: Id Nat (halfLoop four) (Succ (Succ Zero))\nkernelLoop = Refl Nat (Succ (Succ Zero))\n", "Type mismatch")
    , ("a run cannot read a data field fixed by an index of a proof", holdsPrelude <> "holdsIndex :: {n :: Nat} -> Holds n -> Nat\nholdsIndex (MkHolds y) = y\n\nreadsIndex :: Id Bool (isTwo (holdsIndex (MkHolds four))) True\nreadsIndex = byRun (isTwo (holdsIndex (MkHolds four)))\n", "cannot inspect an erased value")
    , ("an applied match hands an argument that is not smaller to the call", alwaysPrelude <> "badApplied :: (x :: Nat) -> Acc Nat Always x -> Nat\nbadApplied x acc = (case x of { Zero -> \\a -> Zero; Succ k -> \\a -> Succ (badApplied x a) }) acc\n", "Non-terminating")
    , ("clauses with different numbers of patterns are refused before the columns are ordered", oneAbovePrelude <> "accMixed :: (x :: Nat) -> Acc Nat NatLt x -> Id Nat x x\naccMixed Zero = \\acc -> Refl Nat Zero\naccMixed (Succ k) (AccIntro _ h) = cong Succ (accMixed k (h k (oneAbove k)))\n", "expects 1 arguments")
    , ("a false claim is not accepted by a run", "falseHalf :: Id Bool (isTwo (half six)) True\nfalseHalf = byRun (isTwo (half six))\n", "did not evaluate to True")
    ]

-- | the proof that a number is below its successor, which the recursion on accessibility probes use.
oneAbovePrelude :: Text
oneAbovePrelude = "oneAbove :: (k :: Nat) -> NatLt k (Succ k)\noneAbove Zero = Refl Bool True\noneAbove (Succ k) = oneAbove k\n\n"

-- | the relation that relates every pair, which has no accessible element.
alwaysPrelude :: Text
alwaysPrelude = "Always :: Nat -> Nat -> Prop\nAlways y x = Id Nat Zero Zero\n\n"

-- | a one-constructor proposition whose data field is fixed by its index.
holdsPrelude :: Text
holdsPrelude = "data Holds :: Nat -> Prop where\n    MkHolds :: (n :: Nat) -> Holds n\n\n"

-- | run every probe against a context that already has the prelude.
testWellFounded :: Context -> IO ()
testWellFounded preludeContext = do
    base <- checkText "well founded preamble" preludeContext wellFoundedPreamble
    assert (verifyCoreContext base == Right ()) "the core rejected the well founded preamble"
    mapM_ (assertAccepted base) acceptedProbes
    mapM_ (assertRejected base) rejectedProbes
    testReflHintControls base
    testAccRecTrustFootprint base
    testStrictRuns base
    testCompiledRuns base
    testCompilerRefusesIndexRead base
    testConversionFuel
    testConstructorErasure base

-- | verify that ordinary Refl mismatches unrelated to Acc.fix do not print the well founded hint.
testReflHintControls :: Context -> IO ()
testReflHintControls base = do
    assertNoHint "plain Refl mismatch" "plainBad :: Id Nat Zero (Succ Zero)\nplainBad = Refl Nat Zero\n"
    assertNoHint "Refl wrong type against half" "wrongType :: Id Nat (half four) (Succ (Succ Zero))\nwrongType = Refl Bool True\n"
  where
    assertNoHint label source = do
        statements <- orFail (label ++ " parse") (parseProgram source)
        case checkStatements base statements of
            Left diagnostic -> do
                let rendered = renderTypeDiagnostic Nothing Nothing diagnostic
                assert ("Type mismatch" `Text.isInfixOf` rendered) (label ++ ": expected Type mismatch, got " ++ Text.unpack rendered)
                assert (not ("well founded recursion" `Text.isInfixOf` rendered)) (label ++ ": unexpected well founded hint in " ++ Text.unpack rendered)
            Right _ -> assert False (label ++ ": unexpectedly accepted")

{- | verify that check --trust (via axiomUses) lists Acc.fix for users of accRec
and wellFoundedFix, lists both Acc.fix and Acc.fixEq for users of accRecEq and
wellFoundedFixEq, and lists neither for accInduction.
-}
testAccRecTrustFootprint :: Context -> IO ()
testAccRecTrustFootprint base = do
    context <- checkText "accRec trust footprint" base trustSource
    let uses = axiomUses context
        listed key = maybe [] (filter (`elem` tracked)) (lookup key uses)
        tracked = map Identifier ["half", "halfLoop", "myAccRecEq", "myWfEq", "myAccInd"]
    assert (Identifier "half" `elem` listed "Acc.fix") ("half must appear under Acc.fix: " ++ show uses)
    assert (Identifier "halfLoop" `elem` listed "Acc.fix") ("halfLoop must appear under Acc.fix: " ++ show uses)
    assert (Identifier "myAccRecEq" `elem` listed "Acc.fix") ("myAccRecEq must appear under Acc.fix: " ++ show uses)
    assert (Identifier "myWfEq" `elem` listed "Acc.fix") ("myWfEq must appear under Acc.fix: " ++ show uses)
    assert (Identifier "myAccRecEq" `elem` listed "Acc.fixEq") ("myAccRecEq must appear under Acc.fixEq: " ++ show uses)
    assert (Identifier "myWfEq" `elem` listed "Acc.fixEq") ("myWfEq must appear under Acc.fixEq: " ++ show uses)
    assert (Identifier "half" `notElem` listed "Acc.fixEq") ("half without equation must not appear under Acc.fixEq: " ++ show uses)
    assert (Identifier "myAccInd" `notElem` listed "Acc.fix") ("accInduction must not appear under Acc.fix: " ++ show uses)
    assert (Identifier "myAccInd" `notElem` listed "Acc.fixEq") ("accInduction must not appear under Acc.fixEq: " ++ show uses)
  where
    trustSource =
        oneAbovePrelude
            <> Text.unlines
                [ "myAccRecEq :: Id Nat (accRec {Nat} {NatLt} {\\x -> Nat} halfStep Zero (natAcc Zero)) Zero"
                , "myAccRecEq = accRecEq {Nat} {NatLt} {\\x -> Nat} halfStep Zero (natAcc Zero)"
                , ""
                , "myWfEq :: (n :: Nat) -> Id Nat (half n) (halfStep n (\\y _ -> half y))"
                , "myWfEq n = wellFoundedFixEq natLtWf halfStep n"
                , ""
                , "myIndStep :: (n :: Nat) -> ((y :: Nat) -> NatLt y n -> Id Nat (addition y Zero) y) -> Id Nat (addition n Zero) n"
                , "myIndStep Zero _ = Refl Nat Zero"
                , "myIndStep (Succ k) ih = cong Succ (ih k (oneAbove k))"
                , ""
                , "myAccInd :: (n :: Nat) -> Id Nat (addition n Zero) n"
                , "myAccInd n = accInduction {Nat} {NatLt} {\\k -> Id Nat (addition k Zero) k} myIndStep n (natAcc n)"
                ]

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

-- | the compiler refuses to read a data field fixed by an index out of a proof.
testCompilerRefusesIndexRead :: Context -> IO ()
testCompilerRefusesIndexRead base = do
    updated <- checkText "index read" base (holdsPrelude <> "holdsIndex :: (x :: Nat) -> Holds x -> Nat\nholdsIndex x (MkHolds y) = y\n\nindexOfFour :: Nat\nindexOfFour = holdsIndex four (MkHolds four)\n")
    assert
        ( case eraseSelectedDefinitions updated [Identifier "holdsIndex"] of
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

-- | a claim that halving a number by measureFix gives half of it, proved by reflexivity.
halvingClaim :: Int -> Text
halvingClaim count = "sized :: Id Nat (mHalf " <> numeral (2 * count) <> ") " <> numeral count <> "\nsized = Refl Nat " <> numeral count <> "\n"

-- | a claim that an exponential measure-recursive term reduces to a numeral.
fibFuelClaim :: Int -> Int -> Text
fibFuelClaim input expected = "largeFuel :: Id Nat (mFib " <> numeral input <> ") " <> numeral expected <> "\nlargeFuel = Refl Nat " <> numeral expected <> "\n"

{- | comparing a measure-recursive halving checks cleanly, while a large
unfolding runs out of the core budget and says so in plain words.
-}
testConversionFuel :: IO ()
testConversionFuel = do
    loaded <- Module.loadModule "wellfounded.amb"
    wfContext <- orFail "wellfounded load for conversion fuel" loaded
    fuelBase <- checkText "conversion fuel definitions" wfContext fuelDefs
    small <- checkText "small measure halving" fuelBase (halvingClaim 5)
    assert (verifyCoreContext small == Right ()) "the core checks a small unfolding of measure recursion"
    medium <- checkText "medium measure halving" fuelBase (halvingClaim 20)
    assert (verifyCoreContext medium == Right ()) "the core checks halving 40 by measure recursion"
    smallFib <- checkText "small fib fuel control" fuelBase (fibFuelClaim 5 5)
    assert (verifyCoreContext smallFib == Right ()) "the core checks a small fib unfolding"
    large <- checkText "large fib fuel unfolding" fuelBase (fibFuelClaim 14 377)
    assert (either (Text.isInfixOf "conversion step budget") (const False) (verifyCoreContext large)) "the core reports a large unfolding as an exhausted budget in plain words"
  where
    fuelDefs =
        Text.unlines
            [ "oneAboveM :: (k :: Nat) -> MeasureLt k (Succ k)"
            , "oneAboveM Zero = Refl Bool True"
            , "oneAboveM (Succ k) = oneAboveM k"
            , ""
            , "twoAboveM :: (k :: Nat) -> MeasureLt k (Succ (Succ k))"
            , "twoAboveM Zero = Refl Bool True"
            , "twoAboveM (Succ k) = twoAboveM k"
            , ""
            , "mHalfStep :: (n :: Nat) -> ((y :: Nat) -> MeasureLt y n -> Nat) -> Nat"
            , "mHalfStep Zero _ = Zero"
            , "mHalfStep (Succ Zero) _ = Zero"
            , "mHalfStep (Succ (Succ k)) rec = Succ (rec k (twoAboveM k))"
            , ""
            , "mHalf :: Nat -> Nat"
            , "mHalf = measureFix {Nat} {\\_ -> Nat} (\\n -> n) mHalfStep"
            , ""
            , "mFibStep :: (n :: Nat) -> ((y :: Nat) -> MeasureLt y n -> Nat) -> Nat"
            , "mFibStep Zero _ = Zero"
            , "mFibStep (Succ Zero) _ = Succ Zero"
            , "mFibStep (Succ (Succ k)) rec = addition (rec (Succ k) (oneAboveM (Succ k))) (rec k (twoAboveM k))"
            , ""
            , "mFib :: Nat -> Nat"
            , "mFib = measureFix {Nat} {\\_ -> Nat} (\\n -> n) mFibStep"
            ]

-- | the constructor of accessibility keeps its data field and drops its field of proofs, and is the only constructor of a proposition.
testConstructorErasure :: Context -> IO ()
testConstructorErasure base = do
    let erasure = strictErasure base
        constructor = Identifier "AccIntro"
    assert (erasureConstructorFields erasure constructor == [False, True]) "the function into proofs of the constructor of accessibility is a proof field and its element is data"
    assert (erasureSoleConstructor erasure constructor) "the constructor of accessibility is the only constructor of its proposition"
    assert (erasureNameIsProof erasure (Identifier "natLtWf")) "a proof of well foundedness is a proof"
    assert (not (erasureNameIsProof erasure (Identifier "half"))) "a function defined by well founded recursion is not a proof"
