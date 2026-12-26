{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-26
-- modified: 2026-12-26
module AccessFixTests (testAccessFix) where

import AST (AccessConstant (..), Expression (..), Identifier (..), PrimType (..), Visibility (..), isSourceIdentifier)
import Compiler.Driver (CompileOptions (..), CompileSummary (..), EmitTarget (..), compileFile)
import Compiler.LIR (LExpr (..), LModule (..))
import Compiler.LIR.Erase (eraseExpression, eraseSelectedDefinitions, reachableDefinitions)
import Compiler.LIR.Eval (LValue (..), evalExpression, evalModule)
import Compiler.LIR.Lint (lintModule)
import qualified Control.Exception as Exception
import Core.Gate (axiomUses)
import Core.RunFact (factFailure)
import Data.Either (isRight)
import qualified Data.Map.Strict as Map
import Data.Maybe (isJust)
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import Evaluation (evaluate, executeIO, quote)
import Evaluation.Strict (StrictCost (..), StrictErasure (..), StrictEvalError (..), StrictValue (..), evalStrictClosedCounted, evalStrictClosedErased)
import Evaluation.Value (skippedFieldMessage, skippedFieldName)
import qualified Module
import Parser (parseExpression, parseProgram)
import Pretty (defaultPrettyConfig, prettyExpression)
import ProbeSupport (assertAccepted, assertProbes, assertRejected, checkText, constructorNames, strictNat)
import Repl.Statement (displayIOResult, functionResultNotice)
import Substitution (freeVariables)
import Support (assert, orFail, unwrap)
import System.Directory (createDirectoryIfMissing, findExecutable, getTemporaryDirectory, removePathForcibly)
import System.Exit (ExitCode (..))
import System.Process (proc, readCreateProcessWithExitCode)
import System.Timeout (timeout)
import TypeChecker (Context (..), emptyContext, lookupContext, synthesize)
import TypeChecker.ProofErasure (strictErasure)
import TypeChecker.RunEnvironment (normalizeResult, runtimeEnvironment)
import WellFoundedTests (wellFoundedPreamble)

{- | accessibility recursion and its unfolding equation in the surface
language: spelling, module name shadowing, accepted and refused probes,
standard Acc validation, trust footprint, runtime evaluation, strict
stepping, interactive printing, and inconsistent context safety.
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
    testRuntimeAgreement base
    testStrictTicks base
    replBase <- checkText "access fix repl preamble" base replPreamble
    testReplPrintingEnds replBase
    testLinearAccessFixSearch replBase
    testInconsistentContextAndCycle replBase
    testByRunErasedTypeAndSingleProofMatch replBase
    testReplProofFieldsAndSkippedError replBase
    testQualifiedPreludeAccessFix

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
        , "isFive :: Nat -> Bool"
        , "isFive (Succ (Succ (Succ (Succ (Succ Zero))))) = True"
        , "isFive _ = False"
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

-- | shared proposition, cycling accessibility helper, and printing probes.
replPreamble :: Text
replPreamble =
    Text.unlines
        [ "data Truth :: Prop where"
        , "    MkTruth :: Truth"
        , ""
        , "All :: Unit -> Unit -> Prop"
        , "All _ _ = Truth"
        , ""
        , "cycleFix :: Acc Unit All Unit -> Nat"
        , "cycleFix h = Acc.fix Unit All (\\_ -> Nat) (\\u rec -> Succ (rec u MkTruth)) Unit h"
        , ""
        , "wrap :: (Nat -> Nat) -> Nat -> Nat"
        , "wrap = \\g -> \\y -> g (Succ y)"
        , ""
        , "wrapBool :: (Nat -> Bool) -> Nat -> Bool"
        , "wrapBool = \\g -> \\y -> g (Succ y)"
        , ""
        , "tagFix :: Nat -> (Acc Unit All Unit -> Nat) -> Acc Unit All Unit -> Nat"
        , "tagFix k f = \\h -> addition k (f h)"
        , ""
        , "mkFix :: Nat -> Acc Unit All Unit -> Nat"
        , "mkFix k = \\h -> Acc.fix Unit All (\\_ -> Nat) (\\_ _ -> k) Unit h"
        , ""
        , "pairFix :: (Acc Unit All Unit -> Nat) -> (Acc Unit All Unit -> Nat) -> Acc Unit All Unit -> Pair Nat Nat"
        , "pairFix f g = \\h -> Pair (f h) (g h)"
        , ""
        , "mutFixA :: Nat -> Nat"
        , "mutFixB :: Nat -> Nat"
        , ""
        , "mutFixA Zero = Zero"
        , "mutFixA (Succ k) = mutFixB k"
        , ""
        , "mutFixB Zero = Zero"
        , "mutFixB (Succ k) = Acc.fix Nat NatLt (\\_ -> Nat) (\\_ _ -> Succ (mutFixA k)) k (natAcc k)"
        , ""
        , "evenFix :: Nat -> Bool"
        , "oddFix :: Nat -> Bool"
        , ""
        , "evenFix Zero = True"
        , "evenFix (Succ k) = Acc.fix Nat NatLt (\\_ -> Bool) (\\_ _ -> oddFix k) k (natAcc k)"
        , ""
        , "oddFix Zero = False"
        , "oddFix (Succ k) = Acc.fix Nat NatLt (\\_ -> Bool) (\\_ _ -> evenFix k) k (natAcc k)"
        , ""
        , "plainEven :: Nat -> Bool"
        , "plainOdd :: Nat -> Bool"
        , ""
        , "plainEven Zero = True"
        , "plainEven (Succ k) = plainOdd k"
        , ""
        , "plainOdd Zero = False"
        , "plainOdd (Succ k) = plainEven k"
        , ""
        , "localMutFix :: Nat -> Nat -> Acc Unit All Unit -> Nat"
        , "localMutFix a = goA"
        , "  where"
        , "    goA :: Nat -> Acc Unit All Unit -> Nat"
        , "    goA Zero _ = a"
        , "    goA (Succ k) acc = goB k acc"
        , "    goB :: Nat -> Acc Unit All Unit -> Nat"
        , "    goB Zero _ = Zero"
        , "    goB (Succ k) acc = Acc.fix Unit All (\\_ -> Nat) (\\_ _ -> goA k acc) Unit acc"
        , ""
        , "cbStep :: (x :: Nat) -> ((y :: Nat) -> NatLt y x -> Nat -> Nat) -> Nat -> Nat"
        , "cbStep Zero _ = \\z -> z"
        , "cbStep (Succ Zero) _ = \\z -> z"
        , "cbStep (Succ (Succ k)) rec = \\z -> rec k (twoAbove k) (Succ z)"
        ]

-- | extra runtime definitions exercising accessibility recursion across all evaluators.
runtimePreamble :: Text
runtimePreamble =
    Text.unlines
        [ "halfFixLoop :: Nat -> Nat"
        , "halfFixLoop n = Acc.fix Nat NatLt (\\_ -> Nat) halfStep n (looping (natAcc n))"
        , ""
        , "halfFixLoopData :: Nat"
        , "halfFixLoopData = halfFix (loopNat Zero)"
        , ""
        , "partialHalf :: (x :: Nat) -> Acc Nat NatLt x -> Nat"
        , "partialHalf = Acc.fix Nat NatLt (\\_ -> Nat) halfStep"
        , ""
        , "partialHalfFour :: Nat"
        , "partialHalfFour = partialHalf four (looping (natAcc four))"
        , ""
        , "addHalfStep :: (x :: Nat) -> ((y :: Nat) -> NatLt y x -> Nat -> Nat) -> Nat -> Nat"
        , "addHalfStep Zero _ acc = acc"
        , "addHalfStep (Succ Zero) _ acc = acc"
        , "addHalfStep (Succ (Succ k)) rec acc = rec k (twoAbove k) (Succ acc)"
        , ""
        , "addHalfFix :: Nat -> Nat -> Nat"
        , "addHalfFix n acc = Acc.fix Nat NatLt (\\_ -> Nat -> Nat) addHalfStep n (looping (natAcc n)) acc"
        , ""
        , "depFixZero :: Decode Zero"
        , "depFixZero = Acc.fix Nat NatLt Decode decodeStep Zero (looping (natAcc Zero))"
        , ""
        , "depFixOne :: Decode (Succ Zero)"
        , "depFixOne = Acc.fix Nat NatLt Decode decodeStep (Succ Zero) (looping (natAcc (Succ Zero)))"
        , ""
        , "halfFixFour :: Nat"
        , "halfFixFour = halfFix four"
        , ""
        , "halfFixSix :: Nat"
        , "halfFixSix = halfFix six"
        , ""
        , "halfFixLoopSix :: Nat"
        , "halfFixLoopSix = halfFixLoop six"
        , ""
        , "addHalfFixSixTwo :: Nat"
        , "addHalfFixSixTwo = addHalfFix six two"
        ]

-- | all four evaluators and compile-time proof checks agree on accessibility recursion.
testRuntimeAgreement :: Context -> IO ()
testRuntimeAgreement base = do
    rtBase <- checkText "access fix runtime preamble" base runtimePreamble
    mapM_ (assertAccepted rtBase) byRunProbes
    checkRuntimeEval rtBase
    checkStrictEval rtBase
    checkLirEval rtBase
    checkNativeExe
  where
    byRunProbes =
        [ ("byRun half", "byRunHalf :: Id Bool (isTwo (halfFix four)) True\nbyRunHalf = byRun (isTwo (halfFix four))\n")
        , ("byRun looping proof", "byRunLoopProof :: Id Bool (isTwo (halfFixLoop four)) True\nbyRunLoopProof = byRun (isTwo (halfFixLoop four))\n")
        , ("byRun partial", "byRunPartial :: Id Bool (isTwo partialHalfFour) True\nbyRunPartial = byRun (isTwo partialHalfFour)\n")
        , ("byRun higher order", "byRunHigherOrder :: Id Bool (isFive (addHalfFix six two)) True\nbyRunHigherOrder = byRun (isFive (addHalfFix six two))\n")
        , ("byRun dependent family", "byRunDep :: Id Bool depFixOne True\nbyRunDep = byRun depFixOne\n")
        ]
    checkRuntimeEval rtBase = do
        let env = runtimeEnvironment rtBase
            runQuoted label source expected = do
                parsed <- orFail (label ++ " parse") (parseExpression source)
                (elaborated, _, _) <- orFail (label ++ " elab") (synthesize rtBase parsed)
                let rendered = prettyExpression (quote Set.empty (evaluate env elaborated))
                outcome <- timeout 5000000 (Exception.evaluate (Text.length rendered `seq` rendered))
                assert (outcome == Just expected) (label ++ " runtime eval gave " ++ show outcome ++ ", expected " ++ show expected)
        runQuoted "halfFix four" "halfFix four" "Succ (Succ Zero)"
        runQuoted "halfFix six" "halfFix six" "Succ (Succ (Succ Zero))"
        runQuoted "halfFixLoop six" "halfFixLoop six" "Succ (Succ (Succ Zero))"
        runQuoted "partialHalfFour" "partialHalfFour" "Succ (Succ Zero)"
        runQuoted "addHalfFix six two" "addHalfFix six two" "Succ (Succ (Succ (Succ (Succ Zero))))"
        runQuoted "depFixZero" "depFixZero" "Zero"
        runQuoted "depFixOne" "depFixOne" "True"
    checkStrictEval rtBase = do
        let runStrict limit expr = evalStrictClosedErased (strictErasure rtBase) limit (contextValues rtBase) (constructorNames rtBase) expr
            evalNamed label name expected = do
                let outcome = fmap fst (runStrict 50000 (Variable (Identifier name)))
                assert (outcome == Right expected) (label ++ " strict eval gave " ++ show outcome)
        evalNamed "halfFix four" "halfFixFour" (strictNat 2)
        evalNamed "halfFix six" "halfFixSix" (strictNat 3)
        evalNamed "halfFixLoop six" "halfFixLoopSix" (strictNat 3)
        evalNamed "partialHalfFour" "partialHalfFour" (strictNat 2)
        evalNamed "addHalfFix six two" "addHalfFixSixTwo" (strictNat 5)
        evalNamed "depFixZero" "depFixZero" (strictNat 0)
        evalNamed "depFixOne" "depFixOne" (SValCon (Identifier "True") [])
        assert (runStrict 5000 (Variable (Identifier "halfFixLoopData")) == Left (StrictStepLimitExceeded 5000)) "looping data argument hits strict step limit"
        assert (fmap fst (runStrict 50000 (Access AccessFixEq)) == Right SValProof) "Acc.fixEq evaluates to SValProof"
    checkLirEval rtBase = do
        let selected = reachableDefinitions rtBase (map Identifier ["halfFixFour", "halfFixSix", "halfFixLoopSix", "partialHalfFour", "addHalfFixSixTwo", "depFixZero", "depFixOne"])
        lmodule <- orFail "LIR module erasure" (eraseSelectedDefinitions rtBase selected)
        assert (lintModule lmodule == Right ()) ("LIR module failed lint: " ++ show (lintModule lmodule))
        let conVal name args = case Map.lookup (Identifier name) (lmoduleConstructors lmodule) of
                Just tag -> LValCon tag args
                Nothing -> LValErased
            lirNat :: Int -> LValue
            lirNat count
                | count <= 0 = conVal "Zero" []
                | otherwise = conVal "Succ" [lirNat (count - 1)]
            checkModule name expected =
                assert (evalModule lmodule (Identifier name) == Right expected) ("LIR evalModule " ++ Text.unpack name ++ " gave " ++ show (evalModule lmodule (Identifier name)))
        checkModule "halfFixFour" (lirNat 2)
        checkModule "halfFixSix" (lirNat 3)
        checkModule "halfFixLoopSix" (lirNat 3)
        checkModule "partialHalfFour" (lirNat 2)
        checkModule "addHalfFixSixTwo" (lirNat 5)
        checkModule "depFixZero" (lirNat 0)
        checkModule "depFixOne" (conVal "True" [])
        fullExpr <- orFail "full expr parse" (parseExpression "Acc.fix Nat NatLt (\\_ -> Nat) halfStep four (looping (natAcc four))")
        partialExpr <- orFail "partial expr parse" (parseExpression "Acc.fix Nat NatLt (\\_ -> Nat) halfStep")
        let erasedFull = eraseExpression rtBase fullExpr
            erasedPartial = eraseExpression rtBase partialExpr
        assert (isRight erasedFull) ("single full expression erasure failed: " ++ show erasedFull)
        assert (isRight erasedPartial) ("single partial expression erasure failed: " ++ show erasedPartial)
        case (erasedFull, erasedPartial) of
            (Right lexprFull, Right lexprPartial) -> do
                assert (evalExpression lmodule lexprFull == Right (lirNat 2)) ("LIR evalExpression full gave " ++ show (evalExpression lmodule lexprFull))
                let appliedPartial = LApp (LApp lexprPartial (LGlobal (Identifier "four"))) LUnitErased
                assert (evalExpression lmodule appliedPartial == Right (lirNat 2)) ("LIR evalExpression partial gave " ++ show (evalExpression lmodule appliedPartial))
            _ -> pure ()
    checkNativeExe = do
        clang <- findExecutable "clang"
        opt <- findExecutable "opt"
        assert (clang /= Nothing && opt /= Nothing) "clang and opt are required for the native Acc.fix test"
        withScratchDir "native" $ \directory -> do
            let sourcePath = directory ++ "/Main.amb"
                binaryPath = directory ++ "/Main"
                nativeSource =
                    Text.unlines ["import prelude", ""]
                        <> wellFoundedPreamble
                        <> accessFixPreamble
                        <> runtimePreamble
                        <> Text.unlines
                            [ ""
                            , "sayNat :: Nat -> IO Unit"
                            , "sayNat n = primIOPutStrLn (primIntToString (primNatToInt n))"
                            , ""
                            , "main :: IO Unit"
                            , "main = do"
                            , "    sayNat (halfFix six)"
                            , "    sayNat partialHalfFour"
                            , "    sayNat (addHalfFix six two)"
                            , "    sayNat (halfFixLoop six)"
                            ]
            TextIO.writeFile sourcePath nativeSource
            compiled <- compileFile (CompileOptions sourcePath (Just binaryPath) EmitNative)
            assert (isRight compiled && fmap summaryTarget compiled == Right EmitNative) ("native compilation failed: " ++ show compiled)
            (exitCode, stdoutText, stderrText) <- readCreateProcessWithExitCode (proc binaryPath []) ""
            assert (exitCode == ExitSuccess) ("native executable failed: " ++ stderrText)
            assert (stdoutText == "3\n2\n5\n3\n") ("native executable output mismatch: " ++ show stdoutText)

-- | strict evaluation ticks on every Acc.fix entry and recursive call.
testStrictTicks :: Context -> IO ()
testStrictTicks base = do
    parsedFix <- orFail "const fix parse" (parseExpression "Acc.fix Nat NatLt (\\_ -> Nat) (\\(x :: Nat) (rec :: (y :: Nat) -> NatLt y x -> Nat) -> Zero) Zero (natAcc Zero)")
    (elabFix, _, _) <- orFail "const fix elab" (synthesize base parsedFix)
    parsedCtrl <- orFail "const ctrl parse" (parseExpression "(\\(x :: Nat) (rec :: Nat) -> Zero) Zero Zero")
    (elabCtrl, _, _) <- orFail "const ctrl elab" (synthesize base parsedCtrl)
    let runCounted limit expr = evalStrictClosedCounted (strictErasure base) limit (contextValues base) (constructorNames base) expr
    case runCounted 5000 elabFix of
        Right (val, cost) -> do
            assert (val == SValCon (Identifier "Zero") []) ("const fix returned " ++ show val)
            assert (strictWork cost >= 3) ("const fix cost too small: " ++ show cost)
        Left err -> assert False ("const fix failed: " ++ show err)
    assert (runCounted 2 elabFix == Left (StrictStepLimitExceeded 2)) "const fix must exceed step limit 2"
    assert (fmap fst (runCounted 3 elabFix) == Right (SValCon (Identifier "Zero") [])) "const fix must succeed at step limit 3"
    assert (fmap fst (runCounted 2 elabCtrl) == Right (SValCon (Identifier "Zero") [])) "ordinary 2-arg lambda succeeds at step limit 2"
    parsedHalfTwo <- orFail "halfFix two parse" (parseExpression "halfFix two")
    (elabHalfTwo, _, _) <- orFail "halfFix two elab" (synthesize base parsedHalfTwo)
    assert (runCounted 5 elabHalfTwo == Left (StrictStepLimitExceeded 5)) "halfFix two exceeds tight step limit 5"
    assert (fmap fst (runCounted 5000 elabHalfTwo) == Right (strictNat 1)) "halfFix two returns 1 within step limit 5000"
    replBase <- checkText "strict ticks repl preamble" base replPreamble
    let fakeAccType = foldl (Application Explicit) (Variable (Identifier "Acc")) [Variable (Identifier "Unit"), Variable (Identifier "All"), Variable (Identifier "Unit")]
        cyclicCtx =
            replBase
                { contextTypes = Map.insert (Identifier "fakeAcc") fakeAccType (contextTypes replBase)
                , contextValues = Map.insert (Identifier "fakeAcc") (Variable (Identifier "fakeAcc")) (contextValues replBase)
                }
    parsedCycle <- orFail "cycle expr parse" (parseExpression "Acc.fix Unit All (\\_ -> Nat) (\\u rec -> Succ (rec u MkTruth)) Unit fakeAcc")
    (elabCycle, _, _) <- orFail "cycle expr elab" (synthesize cyclicCtx parsedCycle)
    let cycleOutcome = evalStrictClosedErased (strictErasure cyclicCtx) 100 (contextValues cyclicCtx) (constructorNames cyclicCtx) elabCycle
    assert (cycleOutcome == Left (StrictStepLimitExceeded 100)) ("cyclic Acc.fix must fail at step limit 100: " ++ show cycleOutcome)

-- | interactive normalization terminates under open accessibility binders while evaluating closed data and preserving ordinary functions.
testReplPrintingEnds :: Context -> IO ()
testReplPrintingEnds replBase = do
    checkQuoted "open direct Acc.fix" replBase "(\\(h :: Acc Unit All Unit) -> Acc.fix Unit All (\\_ -> Nat) (\\u rec -> Succ (rec u MkTruth)) Unit h)" >>= \_ -> pure ()
    checkQuoted "open global cycleFix" replBase "cycleFix" >>= \_ -> pure ()
    checkQuoted "open applied cycleFix" replBase "(\\(h :: Acc Unit All Unit) -> cycleFix h)" >>= \_ -> pure ()
    checkQuoted "open AccIntro Acc.fix" replBase "(\\(h :: Acc Unit All Unit) -> Acc.fix Unit All (\\_ -> Nat) (\\u rec -> Succ (rec u MkTruth)) Unit (AccIntro {Unit} {All} Unit (\\y _ -> case y as z return Acc Unit All z of { Unit -> h })))" >>= \_ -> pure ()
    (_, closedHalf) <- checkQuoted "halfFix four" replBase "halfFix four"
    assert (closedHalf == "Succ (Succ Zero)") ("halfFix four printing gave " ++ Text.unpack closedHalf)
    (_, closedEvenTrue) <- checkQuoted "evenFix two" replBase "evenFix two"
    assert (closedEvenTrue == "True") ("evenFix two printing gave " ++ Text.unpack closedEvenTrue)
    (_, closedEvenFalse) <- checkQuoted "evenFix three" replBase "evenFix (Succ two)"
    assert (closedEvenFalse == "False") ("evenFix three printing gave " ++ Text.unpack closedEvenFalse)
    (_, closedOddTrue) <- checkQuoted "oddFix three" replBase "oddFix (Succ two)"
    assert (closedOddTrue == "True") ("oddFix three printing gave " ++ Text.unpack closedOddTrue)
    (_, closedDataPair) <- checkQuoted "pair of computed Acc.fix data" replBase "Pair (halfFix four) (evenFix two)"
    assert (closedDataPair == "(Succ (Succ Zero), True)") ("pair of computed Acc.fix data gave " ++ Text.unpack closedDataPair)
    (_, closedJustData) <- checkQuoted "Just computed Acc.fix data" replBase "Just (halfFix four)"
    assert (closedJustData == "Just (Succ (Succ Zero))") ("Just computed Acc.fix data gave " ++ Text.unpack closedJustData)
    (_, closedListData) <- checkQuoted "list of computed Acc.fix data" replBase "[halfFix four, halfFix six]"
    assert (closedListData == "[Succ (Succ Zero), Succ (Succ (Succ Zero))]") ("list of computed Acc.fix data gave " ++ Text.unpack closedListData)
    rtBase <- checkText "repl loop control preamble" replBase runtimePreamble
    (_, closedLoop) <- checkQuoted "halfFixLoop four" rtBase "halfFixLoop four"
    assert (closedLoop == "Succ (Succ Zero)") ("halfFixLoop four printing gave " ++ Text.unpack closedLoop)

    (_, wrapSuccText) <- checkQuoted "nest wrap 2 succ" replBase "wrap (wrap (\\(n :: Nat) -> Succ n))"
    assert (wrapSuccText == "\\(y :: Nat) -> Succ (Succ (Succ y))") ("nest wrap 2 succ printing gave " ++ Text.unpack wrapSuccText)
    (_, wrap3Text) <- checkQuoted "wrap 3 id" replBase "wrap (wrap (wrap (\\(n :: Nat) -> n)))"
    assert (wrap3Text == "\\(y :: Nat) -> Succ (Succ (Succ y))") ("wrap 3 id printing gave " ++ Text.unpack wrap3Text)
    (_, wrap2Text) <- checkQuoted "wrap 2 id" replBase "wrap (wrap (\\(n :: Nat) -> n))"
    assert (wrap2Text == "\\(y :: Nat) -> Succ (Succ y)") ("wrap 2 id printing gave " ++ Text.unpack wrap2Text)
    (_, replK2Text) <- checkQuoted "repl nested const" replBase "(\\(x :: Nat -> Nat) -> \\(y :: Nat) -> x) ((\\(x :: Nat) -> \\(z :: Nat) -> x) (Succ (Succ Zero)))"
    assert (replK2Text == "\\(y :: Nat) -> \\(z :: Nat) -> Succ (Succ Zero)") ("repl nested const printing gave " ++ Text.unpack replK2Text)
    (_, replK1Text) <- checkQuoted "repl const" replBase "(\\(x :: Nat) -> \\(y :: Nat) -> x) (Succ Zero)"
    assert (replK1Text == "\\(y :: Nat) -> Succ Zero") ("repl const printing gave " ++ Text.unpack replK1Text)
    (_, intAddText) <- checkQuoted "int add under binder" replBase "\\(n :: Int) -> 1 + 2"
    assert (intAddText == "\\(n :: Int) -> 3") ("int add under binder printing gave " ++ Text.unpack intAddText)
    (_, betaText) <- checkQuoted "beta under binder" replBase "\\(n :: Nat) -> (\\(m :: Nat) -> Succ m) n"
    assert (betaText == "\\(n :: Nat) -> Succ n") ("beta under binder printing gave " ++ Text.unpack betaText)
    (_, replMapText) <- checkQuoted "repl map succ" replBase "map (\\(n :: Nat) -> Succ n) [Zero]"
    assert (replMapText == "[Succ Zero]") ("repl map succ printing gave " ++ Text.unpack replMapText)
    (_, replTwiceText) <- checkQuoted "repl twice succ" replBase "(\\(f :: Nat -> Nat) -> \\(y :: Nat) -> f (f y)) (\\(y :: Nat) -> Succ y)"
    assert (replTwiceText == "\\(y :: Nat) -> Succ (Succ y)") ("repl twice succ printing gave " ++ Text.unpack replTwiceText)

    (numCyclePairExpr, _) <- checkQuoted "pair of number and cycleFix" replBase "Pair (halfFix four) cycleFix"
    fstCycleOut <- evalElaborated replBase (Application Explicit (Variable (Identifier "fst")) numCyclePairExpr)
    assert (fstCycleOut == "Succ (Succ Zero)") ("fst of Pair (halfFix four) cycleFix gave " ++ Text.unpack fstCycleOut)
    (numHalfPairExpr, _) <- checkQuoted "pair of number and halfFix" replBase "Pair (halfFix four) halfFix"
    fstHalfOut <- evalElaborated replBase (Application Explicit (Variable (Identifier "fst")) numHalfPairExpr)
    assert (fstHalfOut == "Succ (Succ Zero)") ("fst of Pair (halfFix four) halfFix gave " ++ Text.unpack fstHalfOut)
    sndHalfOut <- evalElaborated replBase (Application Explicit (Application Explicit (Variable (Identifier "snd")) numHalfPairExpr) (Variable (Identifier "four")))
    assert (sndHalfOut == "Succ (Succ Zero)") ("snd of Pair (halfFix four) halfFix at four gave " ++ Text.unpack sndHalfOut)
    checkQuoted "partly applied Acc.fix" replBase "Acc.fix Nat NatLt" >>= \_ -> pure ()

    checkIOResult "IO returning cycleFix" replBase "primIOPure cycleFix" (Text.isInfixOf functionResultNotice)
    checkIOResult "IO returning pair with cycleFix" replBase "primIOPure (Pair (halfFix four) cycleFix)" (Text.isInfixOf functionResultNotice)
    checkIOResult "IO returning direct Acc.fix lambda" replBase "primIOPure (\\(h :: Acc Unit All Unit) -> Acc.fix Unit All (\\_ -> Nat) (\\u rec -> Succ (rec u MkTruth)) Unit h)" (Text.isInfixOf functionResultNotice)
    checkIOResult "IO returning computed Nat through Acc.fix" replBase "primIOPure (halfFix four)" (\out -> Text.isInfixOf "Succ (Succ Zero)" out && not (Text.isInfixOf functionResultNotice out))
    checkIOResult "IO returning computed Bool through Acc.fix" replBase "primIOPure (evenFix two)" (\out -> Text.isInfixOf "True" out && not (Text.isInfixOf functionResultNotice out))
    checkIOResult "IO returning computed Pair through Acc.fix" replBase "primIOPure (Pair (halfFix four) True)" (\out -> Text.isInfixOf "(Succ (Succ Zero), True)" out && not (Text.isInfixOf functionResultNotice out))
    checkIOResult "IO returning plain function without Acc.fix" replBase "primIOPure (\\(n :: Nat) -> Succ n)" (\out -> Text.isInfixOf "\\(n :: Nat) -> Succ n" out && not (Text.isInfixOf functionResultNotice out))

    (wrap2FixExpr, _) <- checkQuoted "wrap 2 halfFix" replBase "wrap (wrap halfFix)"
    assert (evalApplied replBase wrap2FixExpr (Variable (Identifier "Zero")) == "Succ Zero") "wrap (wrap halfFix) Zero must evaluate to Succ Zero"
    assert (evalApplied replBase wrap2FixExpr (Application Explicit (Variable (Identifier "Succ")) (Variable (Identifier "Zero"))) == "Succ Zero") "wrap (wrap halfFix) (Succ Zero) must evaluate to Succ Zero"
    (wrap3FixExpr, _) <- checkQuoted "wrap 3 halfFix" replBase "wrap (wrap (wrap halfFix))"
    assert (evalApplied replBase wrap3FixExpr (Variable (Identifier "Zero")) == "Succ Zero") "wrap (wrap (wrap halfFix)) Zero must evaluate to Succ Zero"
    assert (evalApplied replBase wrap3FixExpr (Application Explicit (Variable (Identifier "Succ")) (Variable (Identifier "Zero"))) == "Succ (Succ Zero)") "wrap (wrap (wrap halfFix)) (Succ Zero) must evaluate to Succ (Succ Zero)"

    (_, tagNestedText) <- checkQuoted "nested same-name captures" replBase "tagFix (Succ Zero) (tagFix (Succ (Succ Zero)) cycleFix)"
    assert
        (tagNestedText == "\\(h :: Acc Unit (\\(_arg0 :: Unit) -> \\(_arg1 :: Unit) -> Truth) Unit) -> Succ (Succ (Succ (addition Zero (cycleFix h))))")
        ("nested same-name captures printing gave: " ++ Text.unpack tagNestedText)

    (pairFixExpr, pairFixText) <- checkQuoted "sibling same-name captures" replBase "pairFix (mkFix (Succ Zero)) (mkFix (Succ (Succ Zero)))"
    let (pairBefore, pairAfter) = Text.breakOn "Succ (Succ Zero)" pairFixText
    assert (not (Text.null pairAfter) && Text.isInfixOf "Succ Zero" pairBefore) ("sibling same-name captures lost distinct values: " ++ Text.unpack pairFixText)
    assert (evalApplied replBase pairFixExpr (Hole Nothing) == "(Succ Zero, Succ (Succ Zero))") ("pairFix applied gave " ++ Text.unpack (evalApplied replBase pairFixExpr (Hole Nothing)))

    checkQuoted "mutFixA" replBase "mutFixA" >>= \_ -> pure ()
    checkQuoted "mutFixB" replBase "mutFixB" >>= \_ -> pure ()
    (wrapMutExpr, _) <- checkQuoted "wrap mutFixA" replBase "wrap mutFixA"
    assert (evalApplied replBase wrapMutExpr (Application Explicit (Variable (Identifier "Succ")) (Variable (Identifier "Zero"))) == "Succ Zero") "wrap mutFixA (Succ Zero) must evaluate to Succ Zero"
    (wrapEvenExpr, _) <- checkQuoted "wrapBool evenFix" replBase "wrapBool evenFix"
    assert (evalApplied replBase wrapEvenExpr (Variable (Identifier "Zero")) == "False") "wrapBool evenFix Zero must evaluate to False"
    assert (evalApplied replBase wrapEvenExpr (Application Explicit (Variable (Identifier "Succ")) (Variable (Identifier "Zero"))) == "True") "wrapBool evenFix (Succ Zero) must evaluate to True"

    (_, plainEvenText) <- checkQuoted "plainEven" replBase "plainEven"
    assert (plainEvenText == "\\(_arg0 :: Nat) -> case _arg0 of { Zero -> True; Succ _pat0 -> plainOdd _pat0 }") ("plainEven printing gave " ++ Text.unpack plainEvenText)
    (_, plainOddText) <- checkQuoted "plainOdd" replBase "plainOdd"
    assert (plainOddText == "\\(_arg0 :: Nat) -> case _arg0 of { Zero -> False; Succ _pat0 -> plainEven _pat0 }") ("plainOdd printing gave " ++ Text.unpack plainOddText)

    checkQuoted "localMutFix applied" replBase "localMutFix (Succ Zero)" >>= \_ -> pure ()
    checkQuoted "localMutFix under binder" replBase "\\(a :: Nat) -> localMutFix a" >>= \_ -> pure ()

    (cbExpr, cbText) <- checkQuoted "callback VPrimAccessRec" replBase "Acc.fix Nat NatLt (\\_ -> Nat -> Nat) cbStep (Succ (Succ Zero)) (natAcc (Succ (Succ Zero)))"
    assert (not (Text.isInfixOf "run#skipped-field" cbText)) ("callback printing leaked internal name: " ++ Text.unpack cbText)
    assert (evalApplied replBase cbExpr (Variable (Identifier "Zero")) == "Succ Zero") ("callback applied to Zero gave " ++ Text.unpack (evalApplied replBase cbExpr (Variable (Identifier "Zero"))))
    checkQuoted "open callback VPrimAccessRec" replBase "\\(n :: Nat) -> Acc.fix Nat NatLt (\\_ -> Nat -> Nat) cbStep (Succ (Succ n)) (natAcc (Succ (Succ n)))" >>= \_ -> pure ()
  where
    isDeclaredGlobal context name =
        isSourceIdentifier name
            && (Map.member name (contextTypes context) || Map.member name (contextData context) || Map.member name (contextRecords context))
    checkQuoted label context source = do
        expression <- orFail (label ++ " parse") (parseExpression source)
        (elaborated, resultType, _) <- orFail (label ++ " elaboration") (synthesize context expression)
        let quoted = normalizeResult context resultType elaborated
            text = prettyExpression quoted
        outcome <- timeout 5000000 (Exception.evaluate (Text.length text `seq` quoted))
        quotedExpr <- case outcome of
            Just q -> pure q
            Nothing -> assert False (label ++ " printing timed out") >> pure quoted
        let unbound = filter (not . isDeclaredGlobal context) (Set.toList (freeVariables quotedExpr))
        assert (null unbound) (label ++ " left unbound variables: " ++ show unbound ++ " in " ++ Text.unpack (prettyExpression quotedExpr))
        pure (quotedExpr, prettyExpression quotedExpr)
    evalApplied context fnExpr argExpr =
        prettyExpression (quote Set.empty (evaluate (runtimeEnvironment context) (Application Explicit fnExpr argExpr)))
    evalElaborated context expr = do
        (elaborated, _, _) <- orFail "evalElaborated synthesis" (synthesize context expr)
        pure (prettyExpression (quote Set.empty (evaluate (runtimeEnvironment context) elaborated)))
    checkIOResult label context source checkOutput = do
        expression <- orFail (label ++ " parse") (parseExpression source)
        (elaborated, _, _) <- orFail (label ++ " elaboration") (synthesize context expression)
        outcome <- timeout 5000000 $ do
            resultVal <- executeIO (evaluate (runtimeEnvironment context) elaborated)
            let rendered = displayIOResult context defaultPrettyConfig elaborated resultVal
            Exception.evaluate (either Text.length Text.length rendered `seq` rendered)
        case outcome of
            Nothing -> assert False (label ++ " timed out")
            Just (Left err) -> assert False (label ++ " returned error: " ++ Text.unpack err)
            Just (Right line) ->
                assert (checkOutput line) (label ++ " gave unexpected output: " ++ Text.unpack line)

{- | linear-time reachability and quoting checks on depth-24 global ladders,
depth-24 shared local function chains, aliases, class instances and defaults,
and later definitions.
-}
testLinearAccessFixSearch :: Context -> IO ()
testLinearAccessFixSearch replBase = do
    plainLadderCtx <- checkText "plain ladder 24" replBase (plainLadderSource 24)
    (_, plainLadder20Text) <- checkQuoted "plain ladder 20" plainLadderCtx "\\(n :: Nat) -> lf20 n"
    assert
        (plainLadder20Text == "\\(n :: Nat) -> case n of { Zero -> Zero; Succ _pat0 -> lf19 (lg19 _pat0) }")
        ("plain ladder 20 printing gave " ++ Text.unpack plainLadder20Text)
    (_, plainLadderText) <- checkQuoted "plain ladder 24" plainLadderCtx "\\(n :: Nat) -> lf24 n"
    assert
        (plainLadderText == "\\(n :: Nat) -> case n of { Zero -> Zero; Succ _pat0 -> lf23 (lg23 _pat0) }")
        ("plain ladder 24 printing gave " ++ Text.unpack plainLadderText)

    fixLadderCtx <- checkText "fix ladder 24" replBase (fixLadderSource 24)
    (fixLadder20Expr, _) <- checkQuoted "fix ladder 20 halfFix" fixLadderCtx "\\(n :: Nat) -> af20 n"
    assert (evalApplied fixLadderCtx fixLadder20Expr (Variable (Identifier "Zero")) == "Zero") "fix ladder 20 at Zero must evaluate to Zero"
    (fixLadderExpr, _) <- checkQuoted "fix ladder 24 halfFix" fixLadderCtx "\\(n :: Nat) -> af24 n"
    assert (evalApplied fixLadderCtx fixLadderExpr (Variable (Identifier "Zero")) == "Zero") "fix ladder 24 at Zero must evaluate to Zero"

    cycleLadderCtx <- checkText "cycle ladder 24" replBase (cycleLadderSource 24)
    checkQuoted "cycle ladder 20" cycleLadderCtx "\\(h :: Acc Unit All Unit) -> cf20 h" >>= \_ -> pure ()
    checkQuoted "cycle ladder 24" cycleLadderCtx "\\(h :: Acc Unit All Unit) -> cf24 h" >>= \_ -> pure ()

    localCtx <- checkText "local chain helpers" replBase localChainHelpers
    (_, twicePlainText) <- checkQuoted "twice 24 without Acc.fix" localCtx (nestedTwice 24 "\\(n :: Nat) -> Zero")
    assert (twicePlainText == "\\(x :: Nat) -> Zero") ("twice 24 without Acc.fix gave " ++ Text.unpack twicePlainText)

    checkQuoted "twice 24 with halfFix" localCtx (nestedTwice 24 "halfFix") >>= \_ -> pure ()
    (twiceConstExpr, _) <- checkQuoted "twice 24 with constHalfFix" localCtx (nestedTwice 24 "constHalfFix")
    assert (evalApplied localCtx twiceConstExpr (Variable (Identifier "Zero")) == "Zero") "twice 24 constHalfFix at Zero must evaluate to Zero"
    (twiceSmallExpr, _) <- checkQuoted "twice 3 with halfFix" localCtx (nestedTwice 3 "halfFix")
    assert (evalApplied localCtx twiceSmallExpr (Variable (Identifier "Zero")) == "Zero") "twice 3 halfFix at Zero must evaluate to Zero"

    checkQuoted "twice 24 with cycleFix" localCtx (nestedTwiceAcc 24 "cycleFix") >>= \_ -> pure ()

    (_, pairPlainText) <- checkQuoted "shared pair chain 24 without Acc.fix" localCtx (sharedPairChain 24 "\\(n :: Nat) -> Zero")
    assert (pairPlainText == "\\(x :: Nat) -> Zero") ("shared pair chain 24 without Acc.fix gave " ++ Text.unpack pairPlainText)

    (pairConstExpr, _) <- checkQuoted "shared pair chain 3 with constHalfFix" localCtx (sharedPairChain 3 "constHalfFix")
    assert (evalApplied localCtx pairConstExpr (Variable (Identifier "Zero")) == "Zero") "shared pair chain 3 constHalfFix at Zero must evaluate to Zero"
    (pairSmallExpr, _) <- checkQuoted "shared pair chain 3 with halfFix" localCtx (sharedPairChain 3 "halfFix")
    assert (evalApplied localCtx pairSmallExpr (Variable (Identifier "Zero")) == "Zero") "shared pair chain 3 halfFix at Zero must evaluate to Zero"

    checkQuoted "shared pair chain 3 with cycleFix" localCtx (sharedPairChainAcc 3 "cycleFix") >>= \_ -> pure ()

    (_, localDiamondPlainText) <- checkQuoted "local diamond 24 without Acc.fix" localCtx (localDiamondChain 24 "\\(n :: Nat) -> Zero")
    assert (localDiamondPlainText == "\\(x :: Nat) -> Zero") ("local diamond 24 without Acc.fix gave " ++ Text.unpack localDiamondPlainText)

    (localDiamondSmallExpr, _) <- checkQuoted "local diamond 3 with halfFix" localCtx (localDiamondChain 3 "halfFix")
    assert (evalApplied localCtx localDiamondSmallExpr (Variable (Identifier "Zero")) == "Zero") "local diamond 3 halfFix at Zero must evaluate to Zero"
    (localDiamondConstExpr, _) <- checkQuoted "local diamond 3 with constHalfFix" localCtx (localDiamondChain 3 "constHalfFix")
    assert (evalApplied localCtx localDiamondConstExpr (Variable (Identifier "Zero")) == "Zero") "local diamond 3 constHalfFix at Zero must evaluate to Zero"

    extraCtx <- checkText "aliases instances defaults" localCtx extraReachabilitySource
    checkQuoted "global alias to cycleFix" extraCtx "\\(h :: Acc Unit All Unit) -> aliasCycle h" >>= \_ -> pure ()
    checkQuoted "class default method reaching Acc.fix" extraCtx "useDefaultFix" >>= \_ -> pure ()
    checkQuoted "class default method applied" extraCtx "\\(h :: Acc Unit All Unit) -> runDefaultFix Unit h" >>= \_ -> pure ()
    checkQuoted "instance method reaching Acc.fix" extraCtx "useInstFix" >>= \_ -> pure ()
    checkQuoted "polymorphic caller capturing instance dictionary" extraCtx "polyInstFix Unit" >>= \_ -> pure ()
    checkQuoted "let binding reaching Acc.fix" extraCtx "let f = cycleFix in \\(h :: Acc Unit All Unit) -> f h" >>= \_ -> pure ()
    (_, shadowText) <- checkQuoted "let shadowing Acc.fix global" extraCtx "let cycleFix = \\(n :: Nat) -> Succ n in \\(x :: Nat) -> cycleFix x"
    assert (shadowText == "\\(x :: Nat) -> Succ x") ("let shadowing Acc.fix global gave " ++ Text.unpack shadowText)

    laterCtx <- checkText "later repl definition" plainLadderCtx "lateCycle :: Acc Unit All Unit -> Nat\nlateCycle h = cycleFix h\n\nlateWrap :: Acc Unit All Unit -> Nat\nlateWrap h = lateCycle h\n"
    checkQuoted "later repl definition reaching Acc.fix" laterCtx "\\(h :: Acc Unit All Unit) -> lateWrap h" >>= \_ -> pure ()

    testQualifiedAliasReachability
  where
    isDeclaredGlobal context name =
        isSourceIdentifier name
            && (Map.member name (contextTypes context) || Map.member name (contextData context) || Map.member name (contextRecords context))
    checkQuoted label context source = do
        expression <- orFail (label ++ " parse") (parseExpression source)
        (elaborated, resultType, _) <- orFail (label ++ " elaboration") (synthesize context expression)
        let quoted = normalizeResult context resultType elaborated
            text = prettyExpression quoted
        outcome <- timeout 5000000 (Exception.evaluate (Text.length text `seq` quoted))
        quotedExpr <- case outcome of
            Just q -> pure q
            Nothing -> assert False (label ++ " printing timed out") >> pure quoted
        let unbound = filter (not . isDeclaredGlobal context) (Set.toList (freeVariables quotedExpr))
        assert (null unbound) (label ++ " left unbound variables: " ++ show unbound ++ " in " ++ Text.unpack (prettyExpression quotedExpr))
        pure (quotedExpr, prettyExpression quotedExpr)
    evalApplied context fnExpr argExpr =
        prettyExpression (quote Set.empty (evaluate (runtimeEnvironment context) (Application Explicit fnExpr argExpr)))
    plainLadderSource :: Int -> Text
    plainLadderSource depth =
        Text.unlines
            ( [ "lf0 :: Nat -> Nat"
              , "lf0 x = Succ x"
              , ""
              , "lg0 :: Nat -> Nat"
              , "lg0 x = x"
              ]
                ++ concatMap plainStep [1 .. depth]
            )
      where
        plainStep i =
            let prev = Text.pack (show (i - 1))
                cur = Text.pack (show i)
             in [ ""
                , "lf" <> cur <> " :: Nat -> Nat"
                , "lf" <> cur <> " Zero = Zero"
                , "lf" <> cur <> " (Succ x) = lf" <> prev <> " (lg" <> prev <> " x)"
                , ""
                , "lg" <> cur <> " :: Nat -> Nat"
                , "lg" <> cur <> " Zero = Zero"
                , "lg" <> cur <> " (Succ x) = lg" <> prev <> " (lf" <> prev <> " x)"
                ]
    fixLadderSource :: Int -> Text
    fixLadderSource depth =
        Text.unlines
            ( [ "af0 :: Nat -> Nat"
              , "af0 x = halfFix x"
              , ""
              , "ag0 :: Nat -> Nat"
              , "ag0 x = x"
              ]
                ++ concatMap fixStep [1 .. depth]
            )
      where
        fixStep i =
            let prev = Text.pack (show (i - 1))
                cur = Text.pack (show i)
             in [ ""
                , "af" <> cur <> " :: Nat -> Nat"
                , "af" <> cur <> " Zero = Zero"
                , "af" <> cur <> " (Succ x) = af" <> prev <> " (ag" <> prev <> " x)"
                , ""
                , "ag" <> cur <> " :: Nat -> Nat"
                , "ag" <> cur <> " Zero = Zero"
                , "ag" <> cur <> " (Succ x) = ag" <> prev <> " (af" <> prev <> " x)"
                ]
    cycleLadderSource :: Int -> Text
    cycleLadderSource depth =
        Text.unlines
            ( [ "cf0 :: Acc Unit All Unit -> Nat"
              , "cf0 h = cycleFix h"
              , ""
              , "cg0 :: Acc Unit All Unit -> Nat"
              , "cg0 _ = Zero"
              ]
                ++ concatMap cycleStep [1 .. depth]
            )
      where
        cycleStep i =
            let prev = Text.pack (show (i - 1))
                cur = Text.pack (show i)
             in [ ""
                , "cf" <> cur <> " :: Acc Unit All Unit -> Nat"
                , "cf" <> cur <> " h = addition (cf" <> prev <> " h) (cg" <> prev <> " h)"
                , ""
                , "cg" <> cur <> " :: Acc Unit All Unit -> Nat"
                , "cg" <> cur <> " h = addition (cg" <> prev <> " h) (cf" <> prev <> " h)"
                ]
    localChainHelpers =
        Text.unlines
            [ "constHalfFix :: Nat -> Nat"
            , "constHalfFix _ = halfFix Zero"
            , ""
            , "twice :: (Nat -> Nat) -> Nat -> Nat"
            , "twice f = \\x -> f (f x)"
            , ""
            , "twiceAcc :: (Acc Unit All Unit -> Nat) -> Acc Unit All Unit -> Nat"
            , "twiceAcc f = \\h -> addition (f h) (f h)"
            ]
    nestedTwice :: Int -> Text -> Text
    nestedTwice depth baseExpr =
        foldr (\_ acc -> "twice (" <> acc <> ")") baseExpr [1 .. depth]
    nestedTwiceAcc :: Int -> Text -> Text
    nestedTwiceAcc depth baseExpr =
        foldr (\_ acc -> "twiceAcc (" <> acc <> ")") baseExpr [1 .. depth]
    sharedPairChain :: Int -> Text -> Text
    sharedPairChain depth baseExpr =
        Text.unlines
            ( ["let f0 = " <> baseExpr <> " in"]
                ++ concatMap step [1 .. depth]
                ++ ["f" <> Text.pack (show depth)]
            )
      where
        step i =
            let prev = Text.pack (show (i - 1))
                cur = Text.pack (show i)
             in [ "let p" <> cur <> " = Pair f" <> prev <> " f" <> prev <> " in"
                , "let f" <> cur <> " = \\(x :: Nat) -> fst p" <> cur <> " (snd p" <> cur <> " x) in"
                ]
    sharedPairChainAcc :: Int -> Text -> Text
    sharedPairChainAcc depth baseExpr =
        Text.unlines
            ( ["let f0 = " <> baseExpr <> " in"]
                ++ concatMap step [1 .. depth]
                ++ ["f" <> Text.pack (show depth)]
            )
      where
        step i =
            let prev = Text.pack (show (i - 1))
                cur = Text.pack (show i)
             in [ "let p" <> cur <> " = Pair f" <> prev <> " f" <> prev <> " in"
                , "let f" <> cur <> " = \\(h :: Acc Unit All Unit) -> addition (fst p" <> cur <> " h) (snd p" <> cur <> " h) in"
                ]
    localDiamondChain :: Int -> Text -> Text
    localDiamondChain depth baseExpr =
        Text.unlines
            ( [ "let f0 = " <> baseExpr <> " in"
              , "let g0 = " <> baseExpr <> " in"
              ]
                ++ concatMap step [1 .. depth]
                ++ ["f" <> Text.pack (show depth)]
            )
      where
        step i =
            let prev = Text.pack (show (i - 1))
                cur = Text.pack (show i)
             in [ "let f" <> cur <> " = \\(x :: Nat) -> f" <> prev <> " (g" <> prev <> " x) in"
                , "let g" <> cur <> " = \\(x :: Nat) -> g" <> prev <> " (f" <> prev <> " x) in"
                ]
    extraReachabilitySource =
        Text.unlines
            [ "aliasCycle :: Acc Unit All Unit -> Nat"
            , "aliasCycle = cycleFix"
            , ""
            , "class DefaultFix a where"
            , "    tagDefaultFix :: a -> Nat"
            , "    runDefaultFix :: a -> Acc Unit All Unit -> Nat = \\_ h -> cycleFix h"
            , ""
            , "instance DefaultFix Unit where"
            , "    tagDefaultFix _ = Zero"
            , ""
            , "useDefaultFix :: Acc Unit All Unit -> Nat"
            , "useDefaultFix h = runDefaultFix Unit h"
            , ""
            , "class InstFix a where"
            , "    runInstFix :: a -> Acc Unit All Unit -> Nat"
            , ""
            , "instance InstFix Unit where"
            , "    runInstFix _ h = cycleFix h"
            , ""
            , "useInstFix :: Acc Unit All Unit -> Nat"
            , "useInstFix h = runInstFix Unit h"
            , ""
            , "polyInstFix :: {a :: Type} -> {{InstFix a}} -> a -> Acc Unit All Unit -> Nat"
            , "polyInstFix x h = runInstFix x h"
            ]
    testQualifiedAliasReachability = do
        result <- withScratchDir "acc-qualified-alias" $ \directory -> do
            TextIO.writeFile (directory ++ "/FixMod.amb") fixModSource
            TextIO.writeFile (directory ++ "/Main.amb") mainModSource
            Module.loadModule (directory ++ "/Main.amb")
        loaded <- orFail "qualified alias reachability module load" result
        checkQuoted "qualified alias to Acc.fix" loaded "\\(h :: Acc Unit Q.All Unit) -> Q.cycleExport h" >>= \_ -> pure ()
        checkQuoted "wrapper over qualified alias" loaded "useQualifiedCycle" >>= \_ -> pure ()
      where
        fixModSource =
            Text.unlines
                [ "import prelude"
                , ""
                , "data TruthM :: Prop where"
                , "    MkTruthM :: TruthM"
                , ""
                , "All :: Unit -> Unit -> Prop"
                , "All _ _ = TruthM"
                , ""
                , "cycleExport :: Acc Unit All Unit -> Nat"
                , "cycleExport h = Acc.fix Unit All (\\_ -> Nat) (\\u rec -> Succ (rec u MkTruthM)) Unit h"
                ]
        mainModSource =
            Text.unlines
                [ "import prelude"
                , "import qualified FixMod as Q"
                , ""
                , "useQualifiedCycle :: Acc Unit Q.All Unit -> Nat"
                , "useQualifiedCycle h = Q.cycleExport h"
                ]

-- | inconsistent assumptions and cyclic proofs do not erase as proofs or pass Core.RunFact.
testInconsistentContextAndCycle :: Context -> IO ()
testInconsistentContextAndCycle replBase = do
    let fakeAccType = foldl (Application Explicit) (Variable (Identifier "Acc")) [Variable (Identifier "Unit"), Variable (Identifier "All"), Variable (Identifier "Unit")]
        badCtx =
            replBase
                { contextTypes =
                    Map.insert
                        (Identifier "fakeAcc")
                        fakeAccType
                        (Map.insert (Identifier "fakeProof") (Variable (Identifier "Truth")) (contextTypes replBase))
                }
        badErasure = strictErasure badCtx
    assert (not (erasureNameIsProof badErasure (Identifier "fakeAcc"))) "unjustified Acc assumption must not erase as proof"
    assert (not (erasureNameIsProof badErasure (Identifier "fakeProof"))) "unjustified Truth assumption must not erase as proof"
    assert (erasureNameIsProof badErasure (Identifier "natAcc")) "defined natAcc must erase as proof"
    assert (erasureNameIsProof badErasure (Identifier "looping")) "witnessed looping must erase as proof"
    parsedDirect <- orFail "stmtDirect parse" (parseExpression "Acc.fix Unit All (\\_ -> Bool) (\\_ _ -> True) Unit fakeAcc")
    (stmtDirect, _, _) <- orFail "stmtDirect elab" (synthesize badCtx parsedDirect)
    assert (isJust (factFailure badCtx stmtDirect)) ("factFailure must refuse direct unjustified Acc.fix: " ++ show (factFailure badCtx stmtDirect))
    sneakyCtx <- checkText "sneaky true" badCtx "sneakyTrue :: Bool\nsneakyTrue = Acc.fix Unit All (\\_ -> Bool) (\\_ _ -> True) Unit fakeAcc\n"
    assert (isJust (factFailure sneakyCtx (Variable (Identifier "sneakyTrue")))) ("factFailure must refuse sneakyTrue using unjustified Acc: " ++ show (factFailure sneakyCtx (Variable (Identifier "sneakyTrue"))))
    parsedCtrl <- orFail "ctrl fact parse" (parseExpression "isTwo (halfFix four)")
    (stmtCtrl, _, _) <- orFail "ctrl fact elab" (synthesize replBase parsedCtrl)
    assert (factFailure replBase stmtCtrl == Nothing) ("factFailure refused valid control: " ++ show (factFailure replBase stmtCtrl))
    let cyclicCtx =
            replBase
                { contextTypes = Map.insert (Identifier "cyclicAcc") fakeAccType (contextTypes replBase)
                , contextValues = Map.insert (Identifier "cyclicAcc") (Variable (Identifier "cyclicAcc")) (contextValues replBase)
                }
    parsedCycleBool <- orFail "cycleBool parse" (parseExpression "Acc.fix Unit All (\\_ -> Bool) (\\u rec -> not (rec u MkTruth)) Unit cyclicAcc")
    (cycleBool, _, _) <- orFail "cycleBool elab" (synthesize cyclicCtx parsedCycleBool)
    assert (isJust (factFailure cyclicCtx cycleBool)) ("factFailure must refuse cyclic Acc.fix: " ++ show (factFailure cyclicCtx cycleBool))
    let strictCycle = evalStrictClosedErased (strictErasure cyclicCtx) 200 (contextValues cyclicCtx) (constructorNames cyclicCtx) cycleBool
    assert (strictCycle == Left (StrictStepLimitExceeded 200)) ("cyclic Acc.fix strict evaluation must hit step limit 200: " ++ show strictCycle)

{- | byRun accepts a datatype name as an erased argument and skips evaluating the
scrutinee of a single-branch proof match, while still refusing reads of data
fields hidden in a proof.
-}
testByRunErasedTypeAndSingleProofMatch :: Context -> IO ()
testByRunErasedTypeAndSingleProofMatch replBase = do
    assertAccepted
        replBase
        ( "byRun with Acc.fix on a named proposition datatype"
        , Text.unlines
            [ "data TrueP :: Prop where"
            , "    MkTrueP :: TrueP"
            , ""
            , "data EmptyPropRel (x :: Prop) (y :: Prop) :: Prop where {}"
            , ""
            , "propAcc :: (p :: Prop) -> Acc Prop EmptyPropRel p"
            , "propAcc p = AccIntro {Prop} {EmptyPropRel} p (\\y h -> case h of {})"
            , ""
            , "propFixBool :: Bool"
            , "propFixBool = Acc.fix Prop EmptyPropRel (\\_ -> Bool) (\\x rec -> True) TrueP (propAcc TrueP)"
            , ""
            , "pPropFix :: Id Bool propFixBool True"
            , "pPropFix = byRun propFixBool"
            ]
        )
    assertAccepted
        replBase
        ( "byRun with inline two-constructor proposition match inside single-branch proof match"
        , Text.unlines
            [ "data TrueProp :: Prop where"
            , "    MkTrue :: TrueProp"
            , ""
            , "data Two :: Prop where"
            , "    LeftTwo :: Two"
            , "    RightTwo :: Two"
            , ""
            , "useTwo :: Bool"
            , "useTwo = case (case LeftTwo of { LeftTwo -> MkTrue; RightTwo -> MkTrue }) of"
            , "    MkTrue -> True"
            , ""
            , "pUseTwo :: Id Bool useTwo True"
            , "pUseTwo = byRun useTwo"
            , ""
            , "useTwoRefl :: Bool"
            , "useTwoRefl = case (case LeftTwo as _ return Id Bool True True of { LeftTwo -> Refl Bool True; RightTwo -> Refl Bool True }) of"
            , "    Refl -> True"
            , ""
            , "pUseTwoRefl :: Id Bool useTwoRefl True"
            , "pUseTwoRefl = byRun useTwoRefl"
            ]
        )
    assertRejected
        replBase
        ( "byRun still refuses reading a data field hidden in an AccIntro proof"
        , Text.unlines
            [ "accIndex :: (x :: Nat) -> Acc Nat NatLt x -> Nat"
            , "accIndex x (AccIntro y _) = y"
            , ""
            , "badStep :: (x :: Nat) -> ((y :: Nat) -> NatLt y x -> Nat) -> Nat"
            , "badStep x _ = accIndex x (natAcc x)"
            , ""
            , "badRead :: Bool"
            , "badRead = natEq (Acc.fix Nat NatLt (\\_ -> Nat) badStep four (natAcc four)) four"
            , ""
            , "badReadByRun :: Id Bool badRead True"
            , "badReadByRun = byRun badRead"
            ]
        , "is a data field of a proof, fixed by an index and not kept at run time"
        )

{- | interactive display reports skipped proof fields instead of printing the
name as a value, terminates on looping partial proofs inside data constructors,
and never shows an ill-typed runtime-reduced proof inside data.
-}
testReplProofFieldsAndSkippedError :: Context -> IO ()
testReplProofFieldsAndSkippedError replBase = do
    edgeCtx <-
        checkText "repl edge cases" replBase $
            Text.unlines
                [ "accIndex :: (x :: Nat) -> Acc Nat NatLt x -> Nat"
                , "accIndex x (AccIntro y _) = y"
                , ""
                , "badStep :: (x :: Nat) -> ((y :: Nat) -> NatLt y x -> Nat) -> Nat"
                , "badStep x _ = accIndex x (natAcc x)"
                , ""
                , "badRead :: Bool"
                , "badRead = natEq (Acc.fix Nat NatLt (\\_ -> Nat) badStep four (natAcc four)) four"
                , ""
                , "partial loopAcc :: {x :: Nat} -> Acc Nat NatLt x -> Acc Nat NatLt x"
                , "loopAcc p = loopAcc p"
                , ""
                , "data AccBox :: Type where"
                , "    MkAccBox :: Acc Nat NatLt Zero -> AccBox"
                , ""
                , "boxedLoop :: AccBox"
                , "boxedLoop = MkAccBox (loopAcc (natAcc Zero))"
                , ""
                , "constFix :: Nat -> Nat"
                , "constFix x = Acc.fix Nat NatLt (\\_ -> Nat) (\\_ _ -> Zero) x (natAcc x)"
                , ""
                , "data IdBox :: Type where"
                , "    MkIdBox :: Id Nat (constFix Zero) (constFix Zero) -> IdBox"
                , ""
                , "idBoxVal :: IdBox"
                , "idBoxVal = MkIdBox (Refl Nat (constFix Zero))"
                , ""
                , "data Cert :: Type where"
                , "    MkCert :: (n :: Nat) -> Acc Nat NatLt n -> Cert"
                , ""
                , "certVal :: Cert"
                , "certVal = MkCert (halfFix four) (loopAcc (natAcc (halfFix four)))"
                ]
    badReadExpr <- evalDisplay "badRead" edgeCtx "badRead"
    assert (Set.member skippedFieldName (freeVariables badReadExpr)) ("badRead must report skipped field, got: " ++ Text.unpack (prettyExpression badReadExpr))
    badReadIO <- evalIO "primIOPure badRead" edgeCtx "primIOPure badRead"
    assert (badReadIO == Left (Text.pack skippedFieldMessage)) ("primIOPure badRead must report skipped field, got: " ++ show badReadIO)
    boxedText <- prettyExpression <$> evalDisplay "boxedLoop" edgeCtx "boxedLoop"
    assert (boxedText == "MkAccBox <proof>") ("boxedLoop printing gave: " ++ Text.unpack boxedText)
    boxedFnText <- prettyExpression <$> evalDisplay "boxedLoop under lambda" edgeCtx "\\(n :: Nat) -> boxedLoop"
    assert (boxedFnText == "\\(n :: Nat) -> MkAccBox <proof>") ("boxedLoop under lambda gave: " ++ Text.unpack boxedFnText)
    boxedIO <- evalIO "primIOPure boxedLoop" edgeCtx "primIOPure boxedLoop"
    assert (either (const False) (Text.isInfixOf "MkAccBox <proof>") boxedIO) ("primIOPure boxedLoop gave: " ++ show boxedIO)
    accRecExpr <- evalDisplay "accRec partial" edgeCtx "accRec {Nat} {NatLt} {\\_ -> Nat} halfStep"
    assert (Text.isInfixOf "Acc.fix" (prettyExpression accRecExpr)) ("accRec printing gave: " ++ Text.unpack (prettyExpression accRecExpr))
    accRecIO <- evalIO "primIOPure accRec" edgeCtx "primIOPure {((x :: Nat) -> Acc Nat NatLt x -> Nat)} (accRec {Nat} {NatLt} {\\_ -> Nat} halfStep)"
    assert (either (const False) (Text.isInfixOf functionResultNotice) accRecIO) ("primIOPure accRec gave: " ++ show accRecIO)
    idBoxText <- prettyExpression <$> evalDisplay "idBoxVal" edgeCtx "idBoxVal"
    assert (idBoxText == "MkIdBox <proof>") ("idBoxVal printing gave: " ++ Text.unpack idBoxText)
    idBoxIO <- evalIO "primIOPure idBoxVal" edgeCtx "primIOPure idBoxVal"
    assert (either (const False) (Text.isInfixOf "MkIdBox <proof>") idBoxIO) ("primIOPure idBoxVal gave: " ++ show idBoxIO)
    certText <- prettyExpression <$> evalDisplay "certVal" edgeCtx "certVal"
    assert (certText == "MkCert (Succ (Succ Zero)) <proof>") ("certVal printing gave: " ++ Text.unpack certText)
    topProofText <- prettyExpression <$> evalDisplay "top-level proof" edgeCtx "Refl Nat (constFix Zero)"
    assert (topProofText == "Refl Nat (constFix Zero)") ("top-level proof printing gave: " ++ Text.unpack topProofText)
  where
    evalDisplay label context source = do
        expression <- orFail (label ++ " parse") (parseExpression source)
        (elaborated, resultType, _) <- orFail (label ++ " elaboration") (synthesize context expression)
        let shown = normalizeResult context resultType elaborated
            text = prettyExpression shown
        outcome <- timeout 5000000 (Exception.evaluate (Text.length text `seq` shown))
        case outcome of
            Just expr -> pure expr
            Nothing -> assert False (label ++ " display timed out") >> pure shown
    evalIO label context source = do
        expression <- orFail (label ++ " parse") (parseExpression source)
        (elaborated, _, _) <- orFail (label ++ " elaboration") (synthesize context expression)
        outcome <- timeout 5000000 $ do
            resultVal <- executeIO (evaluate (runtimeEnvironment context) elaborated)
            let rendered = displayIOResult context defaultPrettyConfig elaborated resultVal
            Exception.evaluate (either Text.length Text.length rendered `seq` rendered)
        case outcome of
            Just res -> pure res
            Nothing -> assert False (label ++ " IO display timed out") >> pure (Left "timeout")

{- | importing the prelude qualified allows Acc.fix, P.AccIntro, byRun, and
imported signatures whose canonical types name hidden prelude types, while
keeping unqualified source uses of Acc refused.
-}
testQualifiedPreludeAccessFix :: IO ()
testQualifiedPreludeAccessFix = do
    preludeSource <- TextIO.readFile "prelude.amb"
    withScratchDir "qualified-prelude-accfix" $ \directory -> do
        TextIO.writeFile (directory ++ "/prelude.amb") preludeSource
        let okPath = directory ++ "/UseQual.amb"
            badPath = directory ++ "/BadUnqual.amb"
        TextIO.writeFile okPath $
            Text.unlines
                [ "import qualified prelude as P"
                , ""
                , "data Rel (x :: P.Bool) (y :: P.Bool) :: Prop where {}"
                , ""
                , "useIt :: P.Bool"
                , "useIt = Acc.fix P.Bool Rel (\\_ -> P.Bool) (\\x rec -> P.True) P.False (P.AccIntro {P.Bool} {Rel} P.False (\\y h -> case h of {}))"
                , ""
                , "useItByRun :: Id P.Bool useIt P.True"
                , "useItByRun = byRun useIt"
                , ""
                , "emptyToNot :: Rel P.False P.False -> P.Bool"
                , "emptyToNot h = P.not (case h of {})"
                , ""
                , "lamBuiltin :: P.Bool"
                , "lamBuiltin = (\\(x :: P.Bool) -> primIntEq 1 1) P.True"
                ]
        loaded <- Module.loadModule okPath
        ctx <- orFail "qualified prelude Acc.fix load" loaded
        assert (factFailure ctx (Variable (Identifier "useIt")) == Nothing) "qualified prelude Acc.fix byRun fact must pass Core.RunFact"
        TextIO.writeFile badPath $
            Text.unlines
                [ "import qualified prelude as P"
                , ""
                , "data Rel (x :: P.Bool) (y :: P.Bool) :: Prop where {}"
                , ""
                , "badUnqual :: Acc P.Bool Rel P.False"
                , "badUnqual = P.AccIntro {P.Bool} {Rel} P.False (\\y h -> case h of {})"
                ]
        badLoaded <- Module.loadModule badPath
        case badLoaded of
            Left err ->
                assert
                    ("UnboundVariable (Identifier \"Acc\")" `Text.isInfixOf` Text.pack (show err))
                    ("unqualified Acc under qualified prelude gave unexpected error: " ++ show err)
            Right _ -> assert False "unqualified Acc under qualified prelude must remain refused"

-- | run an action inside a clean temporary directory under the system temp directory.
withScratchDir :: String -> (FilePath -> IO a) -> IO a
withScratchDir label action = do
    temporary <- getTemporaryDirectory
    let directory = temporary ++ "/ambiguos-access-fix-" ++ label
    Exception.bracket
        (removePathForcibly directory >> createDirectoryIfMissing True directory >> pure directory)
        removePathForcibly
        action
