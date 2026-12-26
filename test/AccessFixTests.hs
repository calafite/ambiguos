{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-26
-- modified: 2026-12-26
module AccessFixTests (testAccessFix) where

import AST (AccessConstant (..), Expression (..), Identifier (..), PrimType (..))
import Compiler.LIR.Erase (eraseExpression)
import qualified Control.Exception as Exception
import Core.Gate (axiomUses)
import Data.Either (isLeft, isRight)
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import Evaluation.Strict (evalStrictClosedErased)
import qualified Module
import Parser (parseExpression, parseProgram)
import Pretty (prettyExpression)
import ProbeSupport (assertAccepted, assertProbes, assertRejected, checkText, constructorNames)
import Support (assert, orFail, unwrap)
import System.Directory (createDirectoryIfMissing, getTemporaryDirectory, removePathForcibly)
import TypeChecker (Context (..), emptyContext, lookupContext)
import TypeChecker.ProofErasure (strictErasure)
import WellFoundedTests (wellFoundedPreamble)

{- | accessibility recursion and its unfolding equation in the surface
language: spelling, module name shadowing, accepted and refused probes,
standard Acc validation, trust footprint, and Stage 1 runtime rejection.
-}
testAccessFix :: Context -> IO ()
testAccessFix preludeContext = do
    testSpelling
    testModuleNamedAcc
    wfBase <- checkText "well founded preamble for access fix" preludeContext wellFoundedPreamble
    base <- checkText "access fix preamble" wfBase accessFixPreamble
    mapM_ (assertAccepted base) acceptedProbes
    mapM_ (assertRejected base) refusedProbes
    testNonstandardAcc
    testTrustFootprint base
    testStage1NoRun base

-- | extra declarations shared by accepted and refused surface probes.
accessFixPreamble :: Text
accessFixPreamble =
    Text.unlines
        [ "data Holds :: Prop where"
        , "    MkHolds :: Holds"
        , ""
        , "two :: Nat"
        , "two = Succ (Succ Zero)"
        , ""
        , "halfFix :: Nat -> Nat"
        , "halfFix x = Acc.fix Nat NatLt (\\_ -> Nat) halfStep x (natAcc x)"
        , ""
        , "Decode :: Nat -> Type"
        , "Decode Zero = Nat"
        , "Decode (Succ _) = Bool"
        , ""
        , "decodeStep :: (x :: Nat) -> ((y :: Nat) -> NatLt y x -> Decode y) -> Decode x"
        , "decodeStep Zero _ = Zero"
        , "decodeStep (Succ _) _ = True"
        , ""
        , "funStep :: (x :: Nat) -> ((y :: Nat) -> NatLt y x -> Nat -> Nat) -> Nat -> Nat"
        , "funStep _ _ z = z"
        ]

-- | both constants parse and pretty-print with their exact spellings and cannot be defined.
testSpelling :: IO ()
testSpelling = do
    fixExpr <- orFail "Acc.fix parse" (parseExpression "Acc.fix")
    assert (unwrap fixExpr == Access AccessFix) ("Acc.fix did not parse to Access AccessFix: " ++ show fixExpr)
    assert (prettyExpression (Access AccessFix) == "Acc.fix") "Acc.fix did not print as written"
    fixEqExpr <- orFail "Acc.fixEq parse" (parseExpression "Acc.fixEq")
    assert (unwrap fixEqExpr == Access AccessFixEq) ("Acc.fixEq did not parse to Access AccessFixEq: " ++ show fixEqExpr)
    assert (prettyExpression (Access AccessFixEq) == "Acc.fixEq") "Acc.fixEq did not print as written"
    assert (either (const True) (const False) (parseProgram "Acc.fix = Zero\n")) "Acc.fix cannot be defined"
    assert (either (const True) (const False) (parseProgram "Acc.fixEq = Zero\n")) "Acc.fixEq cannot be defined"

-- | a module named Acc exporting fix and helper leaves Acc.fix as the kernel constant.
testModuleNamedAcc :: IO ()
testModuleNamedAcc = do
    result <- withScratchDir "acc-module" $ \directory -> do
        TextIO.writeFile (directory ++ "/Acc.amb") accModuleSource
        TextIO.writeFile (directory ++ "/Main.amb") mainModuleSource
        Module.loadModule (directory ++ "/Main.amb")
    case result of
        Left err -> assert False ("loading consumer of module Acc failed: " ++ show err)
        Right loaded -> do
            assert (lookupContext (Identifier "fixResult") loaded == Right (Variable (Identifier "Nat"))) "Acc.fix remained the kernel constant"
            assert (isRight (lookupContext (Identifier "checkHelper") loaded)) "Acc.helper resolved to Acc's helper"
            assert (isRight (lookupContext (Identifier "checkUnqualifiedFix") loaded)) "unqualified fix resolved to Acc's fix"
            assert (isRight (lookupContext (Identifier "checkQualifiedFix") loaded)) "A.fix resolved to Acc's fix"
            assert (lookupContext (Identifier "fix") loaded == Right (PrimType PTInt)) "unqualified fix has type Int"
  where
    accModuleSource =
        Text.unlines
            [ "fix :: Int"
            , "fix = 42"
            , ""
            , "helper :: Int"
            , "helper = 7"
            ]
    mainModuleSource =
        Text.unlines
            [ "import prelude"
            , "import Acc"
            , "import qualified Acc as A"
            , ""
            , "EmptyRel :: Nat -> Nat -> Prop"
            , "EmptyRel _ _ = Id Nat Zero (Succ Zero)"
            , ""
            , "noRelZero :: (y :: Nat) -> EmptyRel y Zero -> Acc Nat EmptyRel y"
            , "noRelZero y h = abort (Acc Nat EmptyRel y) (zeroNotSucc h)"
            , ""
            , "fixResult :: Nat"
            , "fixResult = Acc.fix Nat EmptyRel (\\_ -> Nat) (\\_ _ -> Zero) Zero (AccIntro {Nat} {EmptyRel} Zero noRelZero)"
            , ""
            , "checkHelper :: Id Int Acc.helper 7"
            , "checkHelper = Refl Int 7"
            , ""
            , "checkUnqualifiedFix :: Id Int fix 42"
            , "checkUnqualifiedFix = Refl Int 42"
            , ""
            , "checkQualifiedFix :: Id Int A.fix 42"
            , "checkQualifiedFix = Refl Int 42"
            ]

-- | probes that both the elaborator and the core must accept.
acceptedProbes :: [(String, Text)]
acceptedProbes =
    [ ( "equation under a binder"
      , "stepUnder :: (a :: Type) -> (r :: a -> a -> Prop) -> (c :: a -> Type) -> (f :: (x :: a) -> ((y :: a) -> r y x -> c y) -> c x) -> (x :: a) -> (h :: Acc a r x) -> (k :: (y :: a) -> r y x -> Acc a r y) -> Id (c x) (Acc.fix a r c f x h) (f x (\\y ry -> Acc.fix a r c f y (k y ry)))\nstepUnder a r c f x h k = Acc.fixEq a r c f x h k\n"
      )
    , ( "dependent result family with Acc.fix and Acc.fixEq"
      , Text.unlines
            [ "depFix :: Decode Zero"
            , "depFix = Acc.fix Nat NatLt Decode decodeStep Zero (natAcc Zero)"
            , ""
            , "depFixEq :: (x :: Nat) -> (h :: Acc Nat NatLt x) -> (k :: (y :: Nat) -> NatLt y x -> Acc Nat NatLt y) -> Id (Decode x) (Acc.fix Nat NatLt Decode decodeStep x h) (decodeStep x (\\y ry -> Acc.fix Nat NatLt Decode decodeStep y (k y ry)))"
            , "depFixEq x h k = Acc.fixEq Nat NatLt Decode decodeStep x h k"
            ]
      )
    , ( "function result family with 6 and 7 arguments and equation"
      , Text.unlines
            [ "funFix6 :: Nat -> Nat"
            , "funFix6 = Acc.fix Nat NatLt (\\_ -> Nat -> Nat) funStep Zero (natAcc Zero)"
            , ""
            , "funFix7 :: Nat"
            , "funFix7 = Acc.fix Nat NatLt (\\_ -> Nat -> Nat) funStep Zero (natAcc Zero) four"
            , ""
            , "funFixEq :: (x :: Nat) -> (h :: Acc Nat NatLt x) -> (k :: (y :: Nat) -> NatLt y x -> Acc Nat NatLt y) -> Id (Nat -> Nat) (Acc.fix Nat NatLt (\\_ -> Nat -> Nat) funStep x h) (funStep x (\\y ry -> Acc.fix Nat NatLt (\\_ -> Nat -> Nat) funStep y (k y ry)))"
            , "funFixEq x h k = Acc.fixEq Nat NatLt (\\_ -> Nat -> Nat) funStep x h k"
            ]
      )
    , ( "partial applications of Acc.fix and Acc.fixEq"
      , Text.unlines
            [ "partialFix0 :: (a :: Type) -> (r :: a -> a -> Prop) -> (c :: a -> Type) -> ((x :: a) -> ((y :: a) -> r y x -> c y) -> c x) -> (x :: a) -> Acc a r x -> c x"
            , "partialFix0 = Acc.fix"
            , ""
            , "partialFix2 :: (c :: Nat -> Type) -> ((x :: Nat) -> ((y :: Nat) -> NatLt y x -> c y) -> c x) -> (x :: Nat) -> Acc Nat NatLt x -> c x"
            , "partialFix2 = Acc.fix Nat NatLt"
            , ""
            , "partialFix4 :: (x :: Nat) -> Acc Nat NatLt x -> Nat"
            , "partialFix4 = Acc.fix Nat NatLt (\\_ -> Nat) halfStep"
            , ""
            , "partialFix5 :: Acc Nat NatLt Zero -> Nat"
            , "partialFix5 = Acc.fix Nat NatLt (\\_ -> Nat) halfStep Zero"
            , ""
            , "partialFixEq4 :: (x :: Nat) -> (h :: Acc Nat NatLt x) -> (k :: (y :: Nat) -> NatLt y x -> Acc Nat NatLt y) -> Id Nat (Acc.fix Nat NatLt (\\_ -> Nat) halfStep x h) (halfStep x (\\y ry -> Acc.fix Nat NatLt (\\_ -> Nat) halfStep y (k y ry)))"
            , "partialFixEq4 = Acc.fixEq Nat NatLt (\\_ -> Nat) halfStep"
            , ""
            , "partialFixEq6 :: (k :: (y :: Nat) -> NatLt y Zero -> Acc Nat NatLt y) -> Id Nat (Acc.fix Nat NatLt (\\_ -> Nat) halfStep Zero (natAcc Zero)) (halfStep Zero (\\y ry -> Acc.fix Nat NatLt (\\_ -> Nat) halfStep y (k y ry)))"
            , "partialFixEq6 = Acc.fixEq Nat NatLt (\\_ -> Nat) halfStep Zero (natAcc Zero)"
            ]
      )
    , ( "proof irrelevance of accessibility proofs in Acc.fix"
      , "sameFix :: (x :: Nat) -> (h1 h2 :: Acc Nat NatLt x) -> Id Nat (Acc.fix Nat NatLt (\\_ -> Nat) halfStep x h1) (Acc.fix Nat NatLt (\\_ -> Nat) halfStep x h2)\nsameFix x h1 h2 = Refl Nat (Acc.fix Nat NatLt (\\_ -> Nat) halfStep x h1)\n"
      )
    , ( "multi-step equational proof using Acc.fixEq, transitivity, and cong"
      , Text.unlines
            [ "stepZero :: Id Nat (halfFix Zero) Zero"
            , "stepZero = Acc.fixEq Nat NatLt (\\_ -> Nat) halfStep Zero (natAcc Zero) noBelowZero"
            , ""
            , "stepTwo :: Id Nat (halfFix two) (Succ (halfFix Zero))"
            , "stepTwo = Acc.fixEq Nat NatLt (\\_ -> Nat) halfStep two (natAcc two) (ltStep (Succ Zero) (natAcc (Succ Zero)))"
            , ""
            , "stepFour :: Id Nat (halfFix four) (Succ (halfFix two))"
            , "stepFour = Acc.fixEq Nat NatLt (\\_ -> Nat) halfStep four (natAcc four) (ltStep (Succ (Succ (Succ Zero))) (natAcc (Succ (Succ (Succ Zero)))))"
            , ""
            , "halfFourProof :: Id Nat (halfFix four) two"
            , "halfFourProof = transitivity stepFour (cong Succ (transitivity stepTwo (cong Succ stepZero)))"
            ]
      )
    , ( "Acc.fix functional matching on recursive result"
      , Text.unlines
            [ "notHalfStep :: (x :: Nat) -> ((y :: Nat) -> NatLt y x -> Bool) -> Bool"
            , "notHalfStep Zero _ = True"
            , "notHalfStep (Succ Zero) _ = False"
            , "notHalfStep (Succ (Succ k)) rec = not (rec k (twoAbove k))"
            , ""
            , "notHalfFix :: Nat -> Bool"
            , "notHalfFix x = Acc.fix Nat NatLt (\\_ -> Bool) notHalfStep x (natAcc x)"
            , ""
            , "notHalfStepTwo :: Id Bool (notHalfFix two) (not (notHalfFix Zero))"
            , "notHalfStepTwo = Acc.fixEq Nat NatLt (\\_ -> Bool) notHalfStep two (natAcc two) (ltStep (Succ Zero) (natAcc (Succ Zero)))"
            ]
      )
    ]

-- | probes that must be refused: stuckness controls, sort violations, and wrong Acc.fixEq argument orders.
refusedProbes :: [(String, Text, Text)]
refusedProbes =
    [ ( "stuckness control: Refl cannot prove halfFix four equals two"
      , "stuckHalf :: Id Nat (halfFix four) two\nstuckHalf = Refl Nat two\n"
      , "Type mismatch"
      )
    , ( "stuckness control: Acc.fix on AccIntro does not unfold definitionally"
      , "stuckIntro :: Id Nat (Acc.fix Nat NatLt (\\_ -> Nat) halfStep Zero (AccIntro {Nat} {NatLt} Zero noBelowZero)) (halfStep Zero (\\y ry -> Acc.fix Nat NatLt (\\_ -> Nat) halfStep y (noBelowZero y ry)))\nstuckIntro = Refl Nat (halfStep Zero (\\y ry -> Acc.fix Nat NatLt (\\_ -> Nat) halfStep y (noBelowZero y ry)))\n"
      , "Type mismatch"
      )
    , ( "proposition in place of carrier a"
      , "badPropA = Acc.fix Holds\n"
      , "Type mismatch"
      )
    , ( "Type 1 in place of carrier a"
      , "badUniverseA = Acc.fix Type\n"
      , "Type mismatch"
      )
    , ( "proposition family in place of motive c"
      , "badPropC = Acc.fix Nat NatLt (\\_ -> Holds)\n"
      , "Type mismatch"
      )
    , ( "Type 1 family in place of motive c"
      , "badUniverseC = Acc.fix Nat NatLt (\\_ -> Type)\n"
      , "Type mismatch"
      )
    , ( "swapped proof and step in Acc.fixEq"
      , "swappedHK = Acc.fixEq Nat NatLt (\\_ -> Nat) halfStep Zero noBelowZero (natAcc Zero)\n"
      , "Type mismatch"
      )
    , ( "reversed relation direction in Acc.fixEq step"
      , "reversedRel :: ((y :: Nat) -> NatLt Zero y -> Acc Nat NatLt y) -> Id Nat (halfFix Zero) Zero\nreversedRel k = Acc.fixEq Nat NatLt (\\_ -> Nat) halfStep Zero (natAcc Zero) k\n"
      , "Type mismatch"
      )
    , ( "reversed identity sides in Acc.fixEq without symmetry"
      , "reversedEq :: (x :: Nat) -> (h :: Acc Nat NatLt x) -> (k :: (y :: Nat) -> NatLt y x -> Acc Nat NatLt y) -> Id Nat (halfStep x (\\y ry -> Acc.fix Nat NatLt (\\_ -> Nat) halfStep y (k y ry))) (Acc.fix Nat NatLt (\\_ -> Nat) halfStep x h)\nreversedEq x h k = Acc.fixEq Nat NatLt (\\_ -> Nat) halfStep x h k\n"
      , "Type mismatch"
      )
    ]

-- | standalone checks of Acc validation in emptyContext, with a standard Acc control.
testNonstandardAcc :: IO ()
testNonstandardAcc =
    assertProbes emptyContext standaloneControl standaloneRefused
  where
    natAndRel =
        Text.unlines
            [ "data Nat :: Type where"
            , "    Zero :: Nat"
            , "    Succ :: Nat -> Nat"
            , ""
            , "EmptyRel :: Nat -> Nat -> Prop"
            , "EmptyRel _ _ = Id Nat Zero (Succ Zero)"
            ]
    standardAcc =
        Text.unlines
            [ "data Acc (a :: Type) (r :: a -> a -> Prop) :: a -> Prop where"
            , "    AccIntro :: (x :: a) -> ((y :: a) -> r y x -> Acc a r y) -> Acc a r x"
            ]
    useBoth =
        Text.unlines
            [ "useFix :: (x :: Nat) -> Acc Nat EmptyRel x -> Nat"
            , "useFix x h = Acc.fix Nat EmptyRel (\\_ -> Nat) (\\_ _ -> Zero) x h"
            , ""
            , "useEq :: (x :: Nat) -> (h :: Acc Nat EmptyRel x) -> (k :: (y :: Nat) -> EmptyRel y x -> Acc Nat EmptyRel y) -> Id Nat (Acc.fix Nat EmptyRel (\\_ -> Nat) (\\_ _ -> Zero) x h) (((\\_ _ -> Zero) :: (x :: Nat) -> ((y :: Nat) -> EmptyRel y x -> Nat) -> Nat) x (\\y ry -> Acc.fix Nat EmptyRel (\\_ -> Nat) (\\_ _ -> Zero) y (k y ry)))"
            , "useEq x h k = Acc.fixEq Nat EmptyRel (\\_ -> Nat) (\\_ _ -> Zero) x h k"
            ]
    standaloneControl =
        [("control: standalone standard Acc accepts Acc.fix and Acc.fixEq", natAndRel <> standardAcc <> useBoth)]
    notStandard = "The datatype 'Acc' is not the one"
    standaloneRefused =
        [ ("Acc undeclared for Acc.fix", natAndRel <> "bad = Acc.fix\n", notStandard)
        , ("Acc undeclared for Acc.fixEq", natAndRel <> "bad = Acc.fixEq\n", notStandard)
        , ("relation parameter in Type instead of Prop", natAndRel <> "data Acc (a :: Type) (r :: a -> a -> Type) :: a -> Prop where\n    AccIntro :: (x :: a) -> ((y :: a) -> r y x -> Acc a r y) -> Acc a r x\n\nbad = Acc.fix\n", notStandard)
        , ("only one parameter on Acc", natAndRel <> "data Acc (a :: Type) :: a -> Prop where\n    AccIntro :: (x :: a) -> Acc a x\n\nbad = Acc.fix\n", notStandard)
        , ("missing recursive field in AccIntro", natAndRel <> "data Acc (a :: Type) (r :: a -> a -> Prop) :: a -> Prop where\n    AccIntro :: (x :: a) -> Acc a r x\n\nbad = Acc.fix\n", notStandard)
        , ("reversed relation in AccIntro", natAndRel <> "data Acc (a :: Type) (r :: a -> a -> Prop) :: a -> Prop where\n    AccIntro :: (x :: a) -> ((y :: a) -> r x y -> Acc a r y) -> Acc a r x\n\nbad = Acc.fix\n", notStandard)
        , ("reversed field order in AccIntro", natAndRel <> "data Acc (a :: Type) (r :: a -> a -> Prop) :: a -> Prop where\n    AccIntro :: ((y :: a) -> (x :: a) -> r y x -> Acc a r y) -> (x :: a) -> Acc a r x\n\nbad = Acc.fix\n", notStandard)
        , ("reversed parameter order on Acc", natAndRel <> "data Acc (r :: Nat -> Nat -> Prop) (a :: Type) :: Nat -> Prop where\n    AccIntro :: (x :: Nat) -> ((y :: Nat) -> r y x -> Acc r a y) -> Acc r a x\n\nbad = Acc.fix\n", notStandard)
        , ("second constructor on Acc", natAndRel <> "data Acc (a :: Type) (r :: a -> a -> Prop) :: a -> Prop where\n    AccIntro :: (x :: a) -> ((y :: a) -> r y x -> Acc a r y) -> Acc a r x\n    Fake :: (x :: a) -> Acc a r x\n\nbad = Acc.fix\n", notStandard)
        , ("Acc declared in Type instead of Prop", natAndRel <> "data Acc (a :: Type) (r :: a -> a -> Prop) :: a -> Type where\n    AccIntro :: (x :: a) -> ((y :: a) -> r y x -> Acc a r y) -> Acc a r x\n\nbad = Acc.fix\n", notStandard)
        ]

-- | axiomUses tracks direct and indirect dependents of Acc.fix and Acc.fixEq.
testTrustFootprint :: Context -> IO ()
testTrustFootprint base = do
    context <- checkText "access fix trust footprint" base trustSource
    let uses = axiomUses context
        names = map Identifier
        tracked = names ["directFix", "indirectFix", "directFixEq", "indirectFixEq", "unrelated"]
        listedFor key = fmap (filter (`elem` tracked)) (lookup key uses)
    assert (listedFor "Acc.fix" == Just (names ["directFix", "directFixEq", "indirectFix", "indirectFixEq"])) ("Acc.fix footprint mismatch: " ++ show (listedFor "Acc.fix"))
    assert (listedFor "Acc.fixEq" == Just (names ["directFixEq", "indirectFixEq"])) ("Acc.fixEq footprint mismatch: " ++ show (listedFor "Acc.fixEq"))
    assert (lookup "Acc.fix" (axiomUses emptyContext) == Nothing) "empty context lists no Acc.fix uses"
    assert (lookup "Acc.fixEq" (axiomUses emptyContext) == Nothing) "empty context lists no Acc.fixEq uses"
    let vouched = context{contextTrustedNames = Set.insert (Identifier "directFix") (contextTrustedNames context)}
        vouchedList = lookup "Acc.fix" (axiomUses vouched)
    assert (fmap (elem (Identifier "indirectFix")) vouchedList == Just True) "indirect dependent through trusted name stays listed"
    assert (fmap (elem (Identifier "directFix")) vouchedList == Just False) "trusted name itself is omitted from footprint"
  where
    trustSource =
        Text.unlines
            [ "directFix :: Nat"
            , "directFix = Acc.fix Nat NatLt (\\_ -> Nat) halfStep Zero (natAcc Zero)"
            , ""
            , "indirectFix :: Nat"
            , "indirectFix = directFix"
            , ""
            , "directFixEq :: (x :: Nat) -> (h :: Acc Nat NatLt x) -> (k :: (y :: Nat) -> NatLt y x -> Acc Nat NatLt y) -> Id Nat (Acc.fix Nat NatLt (\\_ -> Nat) halfStep x h) (halfStep x (\\y ry -> Acc.fix Nat NatLt (\\_ -> Nat) halfStep y (k y ry)))"
            , "directFixEq x h k = Acc.fixEq Nat NatLt (\\_ -> Nat) halfStep x h k"
            , ""
            , "indirectFixEq :: (x :: Nat) -> (h :: Acc Nat NatLt x) -> (k :: (y :: Nat) -> NatLt y x -> Acc Nat NatLt y) -> Id Nat (Acc.fix Nat NatLt (\\_ -> Nat) halfStep x h) (halfStep x (\\y ry -> Acc.fix Nat NatLt (\\_ -> Nat) halfStep y (k y ry)))"
            , "indirectFixEq = directFixEq"
            , ""
            , "unrelated :: Nat"
            , "unrelated = Zero"
            ]

-- | in Stage 1, neither strict evaluation nor LIR erasure handles Acc.fix.
testStage1NoRun :: Context -> IO ()
testStage1NoRun base = do
    let strictResult = evalStrictClosedErased (strictErasure base) 5000 (contextValues base) (constructorNames base) (Access AccessFix)
        eraseResult = eraseExpression base (Access AccessFix)
    assert (isLeft strictResult) "Stage 1 strict evaluator refuses Acc.fix"
    assert (isLeft eraseResult) "Stage 1 LIR erasure refuses Acc.fix"

-- | run an action inside a clean temporary directory under the system temp directory.
withScratchDir :: String -> (FilePath -> IO a) -> IO a
withScratchDir label action = do
    temporary <- getTemporaryDirectory
    let directory = temporary ++ "/ambiguos-access-fix-" ++ label
    Exception.bracket
        (removePathForcibly directory >> createDirectoryIfMissing True directory >> pure directory)
        removePathForcibly
        action
