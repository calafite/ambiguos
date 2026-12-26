{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-26
module QuotientTests (testQuotients) where

import AST (CaseBranch (..), Expression (..), GuardedRhs (..), Identifier (..), Literal (..), Pattern (..), QuotientConstant (..), Visibility (..))
import Compiler.LIR (LExpr (..), LModule (..))
import Compiler.LIR.Erase (eraseSelectedDefinitions)
import Compiler.LIR.Eval (LValue (..), evalExpression)
import Compiler.LIR.Lint (lintModule)
import Core.Gate (axiomUses, verifyCoreContext)
import Data.Text (Text)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import qualified Data.Text as Text
import Evaluation (Neutral (..), Value (..), emptyEnvironment, evaluate)
import Evaluation.Strict (StrictValue (..), evalStrictClosedErased)
import Parser (parseExpression, parseProgram)
import Pretty (prettyExpression)
import Support (assert, orFail, unwrap)
import TypeChecker (Context (..), checkStatements, renderTypeDiagnostic)
import TypeChecker.ProofErasure (strictErasure)

-- | the declarations the probes build on: a parity relation on numbers, its quotient, the
-- class of a number, the parity of a class and a relation on machine integers for the run.
preamble :: Text
preamble =
    Text.unlines
        [ "parity :: Nat -> Bool"
        , "parity Zero = True"
        , "parity (Succ Zero) = False"
        , "parity (Succ (Succ n)) = parity n"
        , ""
        , "SameParity :: Nat -> Nat -> Prop"
        , "SameParity a b = Id Bool (parity a) (parity b)"
        , ""
        , "ParityClass :: Type"
        , "ParityClass = Quot Nat SameParity"
        , ""
        , "classOf :: Nat -> ParityClass"
        , "classOf n = Quot.mk Nat SameParity n"
        , ""
        , "respectParity :: (a b :: Nat) -> SameParity a b -> Id Bool (parity a) (parity b)"
        , "respectParity a b h = h"
        , ""
        , "parityOf :: ParityClass -> Bool"
        , "parityOf q = Quot.lift Nat SameParity Bool parity respectParity q"
        , ""
        , "two :: Nat"
        , "two = Succ (Succ Zero)"
        , ""
        , "soundProof :: Id ParityClass (classOf Zero) (classOf two)"
        , "soundProof = Quot.sound Nat SameParity Zero two (Refl Bool True)"
        , ""
        , "usesSoundProof :: Id ParityClass (classOf Zero) (classOf two)"
        , "usesSoundProof = soundProof"
        , ""
        , "SameResidue :: Int -> Int -> Prop"
        , "SameResidue a b = Id Int (a % 2) (b % 2)"
        , ""
        , "ResidueClass :: Type"
        , "ResidueClass = Quot Int SameResidue"
        , ""
        , "respectResidue :: (a b :: Int) -> SameResidue a b -> Id Int (a % 2) (b % 2)"
        , "respectResidue a b h = h"
        , ""
        , "residueOf :: ResidueClass -> Int"
        , "residueOf q = Quot.lift Int SameResidue Int (\\n -> n % 2) respectResidue q"
        , ""
        , "classOfInt :: Int -> ResidueClass"
        , "classOfInt n = Quot.mk Int SameResidue n"
        , ""
        , "residueOfInt :: Int -> Int"
        , "residueOfInt n = residueOf (classOfInt n)"
        , ""
        , "partialMake :: Int -> ResidueClass"
        , "partialMake = Quot.mk Int SameResidue"
        , ""
        , "partialLift :: ResidueClass -> Int"
        , "partialLift = Quot.lift Int SameResidue Int (\\n -> n % 2) respectResidue"
        , ""
        , "partial loopNat :: Nat -> Nat"
        , "loopNat n = loopNat n"
        , ""
        , "loopingLift :: ResidueClass -> Int"
        , "loopingLift q = Quot.lift Int SameResidue Int (\\n -> n % 2) (case loopNat Zero of { Zero -> respectResidue; Succ k -> respectResidue }) q"
        , ""
        , "Holds :: Prop"
        , "Holds = Id Nat Zero Zero"
        , ""
        , "HoldsRelation :: Holds -> Holds -> Prop"
        , "HoldsRelation a b = Id Nat Zero Zero"
        , ""
        , "HoldsClass :: Prop"
        , "HoldsClass = Quot Holds HoldsRelation"
        , ""
        , "holdsProof :: Holds"
        , "holdsProof = Refl Nat Zero"
        , ""
        , "holdsValue :: Holds -> Int"
        , "holdsValue p = 7"
        , ""
        , "holdsRespect :: (a b :: Holds) -> HoldsRelation a b -> Id Int (holdsValue a) (holdsValue b)"
        , "holdsRespect a b h = Refl Int 7"
        , ""
        , "holdsOut :: HoldsClass -> Int"
        , "holdsOut q = Quot.lift Holds HoldsRelation Int holdsValue holdsRespect q"
        , ""
        , "holdsLifted :: Int"
        , "holdsLifted = holdsOut (Quot.mk Holds HoldsRelation holdsProof)"
        , ""
        , "loopingHolds :: Int"
        , "loopingHolds = holdsOut (Quot.mk Holds HoldsRelation (case loopNat Zero of { Zero -> holdsProof; Succ k -> holdsProof }))"
        , ""
        , "directLoopingHolds :: Int"
        , "directLoopingHolds = Quot.lift Holds HoldsRelation Int holdsValue holdsRespect (Quot.mk Holds HoldsRelation (case loopNat Zero of { Zero -> holdsProof; Succ k -> holdsProof }))"
        , ""
        , "data Tag :: ParityClass -> Type where"
        , "    TagZero :: Tag (classOf Zero)"
        , ""
        ]

-- | programs that must check in the elaborator and in the core.
acceptedProbes :: [(String, Text)]
acceptedProbes =
    [ ("a quotient is a type", "quotientIsType :: Type\nquotientIsType = Quot Nat SameParity\n")
    , ("a quotient of functions", "ofFunctions :: Type\nofFunctions = Quot (Nat -> Nat) (\\f g -> Id Nat (f Zero) (g Zero))\n")
    , ("a quotient over a higher universe stays in that universe", "highQuotient :: Type 1\nhighQuotient = Quot Type (\\a b -> Id Type a b)\n")
    , ("the class of a number", "classProbe :: ParityClass\nclassProbe = classOf (Succ Zero)\n")
    , ("lift computes on a class", "liftComputes :: Id Bool (parityOf (classOf (Succ Zero))) False\nliftComputes = Refl Bool False\n")
    , ("lift computes under a class built by a definition", "liftUnder :: (n :: Nat) -> Id Bool (parityOf (classOf (Succ (Succ n)))) (parity n)\nliftUnder n = Refl Bool (parity n)\n")
    , ("lift into a higher universe", "liftType :: ParityClass -> Type\nliftType q = Quot.lift Nat SameParity Type (\\n -> Nat) (\\a b h -> Refl Type Nat) q\n")
    , ("soundness identifies related elements", "soundUse :: Id ParityClass (classOf Zero) (classOf two)\nsoundUse = Quot.sound Nat SameParity Zero two (Refl Bool True)\n")
    , ("induction proves a statement about every class", "indProof :: (q :: ParityClass) -> Id ParityClass q q\nindProof q = Quot.ind Nat SameParity (\\x -> Id ParityClass x x) (\\a -> Refl ParityClass (classOf a)) q\n")
    , ("two respect proofs give equal lifts", "sameLift :: (r1 r2 :: (a b :: Nat) -> SameParity a b -> Id Bool (parity a) (parity b)) -> (q :: ParityClass) -> Id Bool (Quot.lift Nat SameParity Bool parity r1 q) (Quot.lift Nat SameParity Bool parity r2 q)\nsameLift r1 r2 q = Refl Bool (Quot.lift Nat SameParity Bool parity r1 q)\n")
    , ("a proof by induction equals reflexivity", "inductionIsRefl :: (q :: ParityClass) -> Id (Id ParityClass q q) (Quot.ind Nat SameParity (\\x -> Id ParityClass x x) (\\a -> Refl ParityClass (classOf a)) q) (Refl ParityClass q)\ninductionIsRefl q = Refl (Id ParityClass q q) (Refl ParityClass q)\n")
    , ("an identity between classes moves a proof", "symClass :: Id ParityClass (classOf two) (classOf Zero)\nsymClass = J ParityClass (classOf Zero) (\\y _ -> Id ParityClass y (classOf Zero)) (Refl ParityClass (classOf Zero)) (classOf two) soundProof\n")
    , ("a quotient identity uses the identity type of the quotient", "congLift :: Id Bool (parityOf (classOf Zero)) (parityOf (classOf two))\ncongLift = J ParityClass (classOf Zero) (\\y _ -> Id Bool (parityOf (classOf Zero)) (parityOf y)) (Refl Bool (parityOf (classOf Zero))) (classOf two) soundProof\n")
    , ("a run computes a lift on a class", "okLift :: Id Bool (not (parityOf (classOf (Succ Zero)))) True\nokLift = byRun (not (parityOf (classOf (Succ Zero))))\n")
    , ("a run ignores the respect proof", "okIgnore :: Id Bool (parityOf (classOf two)) True\nokIgnore = byRun (parityOf (classOf two))\n")
    , ("a quotient of a proposition is a proposition", "overProp :: Prop\noverProp = Quot (Id Nat Zero Zero) (\\p q -> Id Nat Zero Zero)\n")
    , ("a quotient of a definition that stands for a proposition", "hiddenCarrier :: Prop\nhiddenCarrier = Quot Holds (\\a b -> Id Nat Zero Zero)\n")
    , ("a quotient of a function into a proposition", "functionsIntoProp :: Prop\nfunctionsIntoProp = Quot (Nat -> Id Nat Zero Zero) (\\a b -> Id Nat Zero Zero)\n")
    , ("a quotient of a variable proposition", "variableCarrier :: (p :: Prop) -> Prop\nvariableCarrier p = Quot p (\\a b -> Id Nat Zero Zero)\n")
    , ("two members of a quotient of a proposition are equal", "holdsIrrelevant :: (q1 q2 :: HoldsClass) -> Id HoldsClass q1 q2\nholdsIrrelevant q1 q2 = Refl HoldsClass q1\n")
    , ("a lift on a class of a proposition ignores which proof it was made of", "holdsComputes :: (p other :: Holds) -> Id Int (holdsOut (Quot.mk Holds HoldsRelation p)) (holdsValue other)\nholdsComputes p other = Refl Int (holdsValue other)\n")
    , ("a lift out of a quotient of a proposition into data", "holdsData :: Id Int holdsLifted 7\nholdsData = Refl Int 7\n")
    , ("soundness over a proposition", "holdsSound :: (a b :: Holds) -> Id HoldsClass (Quot.mk Holds HoldsRelation a) (Quot.mk Holds HoldsRelation b)\nholdsSound a b = Quot.sound Holds HoldsRelation a b (Refl Nat Zero)\n")
    , ("induction over a quotient of a proposition", "holdsInduction :: (q :: HoldsClass) -> Id HoldsClass q q\nholdsInduction q = Quot.ind Holds HoldsRelation (\\x -> Id HoldsClass x x) (\\a -> Refl HoldsClass (Quot.mk Holds HoldsRelation a)) q\n")
    , ("a match with a variable pattern on a class", "caseVariable :: ParityClass -> Bool\ncaseVariable q = case q of { x -> parityOf x }\n")
    , ("a match with a wildcard pattern on a class", "caseWildcard :: ParityClass -> Nat\ncaseWildcard q = case q of { _ -> Zero }\n")
    , ("a match with a variable pattern on a class of a proposition", "holdsCase :: HoldsClass -> Int\nholdsCase q = case q of { x -> holdsOut x }\n")
    , ("a class in an index position", "castTag :: Tag (classOf Zero) -> Tag (classOf two)\ncastTag t = J ParityClass (classOf Zero) (\\y _ -> Tag y) t (classOf two) soundProof\n\nanyTag :: (q :: ParityClass) -> Tag q -> Nat\nanyTag q t = Zero\n\nuseCast :: Nat\nuseCast = anyTag (classOf two) (castTag TagZero)\n")
    , ("a run moves a value along soundness without reading the proof", "okCast :: Id Bool (J ParityClass (classOf Zero) (\\y _ -> Bool) True (classOf two) soundProof) True\nokCast = byRun (J ParityClass (classOf Zero) (\\y _ -> Bool) True (classOf two) soundProof)\n")
    ]

-- | programs that only the elaborator is asked about, because the core has no form for them.
elaboratorOnlyProbes :: [(String, Text)]
elaboratorOnlyProbes =
    [ ("a match on an identity between equal classes", "kClass :: (n :: Nat) -> Id ParityClass (classOf n) (classOf n) -> Nat\nkClass n h = case h of { Refl -> n }\n")
    ]

-- | programs that must be refused, with text the diagnostic must contain.
rejectedProbes :: [(String, Text, Text)]
rejectedProbes =
    [ ("a relation must return a proposition", "badRelation :: Type\nbadRelation = Quot Nat (\\a b -> Nat)\n", "Type mismatch")
    , ("a quotient of a proposition is not a type", "overPropType :: Type\noverPropType = Quot (Id Nat Zero Zero) (\\p q -> Id Nat Zero Zero)\n", "Type mismatch")
    , ("a relation over a proposition must return a proposition", "badHoldsRelation :: Prop\nbadHoldsRelation = Quot Holds (\\a b -> Nat)\n", "Type mismatch")
    , ("a lift out of a quotient of a proposition needs the right respect proof", "badHoldsRespect :: HoldsClass -> Int\nbadHoldsRespect q = Quot.lift Holds HoldsRelation Int holdsValue (\\a b h -> Refl Int 8) q\n", "Type mismatch")
    , ("a lift cannot read a proof of a proposition with several constructors", "data Pick :: Prop where\n    PickLeft :: Pick\n    PickRight :: Pick\n\nPickRelation :: Pick -> Pick -> Prop\nPickRelation a b = Id Nat Zero Zero\n\npickValue :: Quot Pick PickRelation -> Nat\npickValue q = Quot.lift Pick PickRelation Nat (\\p -> case p of { PickLeft -> Zero; PickRight -> Succ Zero }) (\\a b h -> Refl Nat Zero) q\n", "eliminate")
    , ("a constructor pattern on a class", "constructorPattern :: ParityClass -> Nat\nconstructorPattern q = case q of { Zero -> Zero }\n", "non-data")
    , ("lift needs a respect proof of the right statement", "badRespect :: ParityClass -> Bool\nbadRespect q = Quot.lift Nat SameParity Bool parity (\\a b h -> Refl Bool True) q\n", "Type mismatch")
    , ("lift needs a respect proof at all", "noRespect :: ParityClass -> Bool\nnoRespect q = Quot.lift Nat SameParity Bool parity q\n", "Type mismatch")
    , ("induction cannot return data", "indData :: ParityClass -> Nat\nindData q = Quot.ind Nat SameParity (\\x -> Nat) (\\a -> a) q\n", "Type mismatch")
    , ("soundness needs related elements", "badSound :: Id ParityClass (classOf Zero) (classOf (Succ Zero))\nbadSound = Quot.sound Nat SameParity Zero (Succ Zero) (Refl Bool True)\n", "Type mismatch")
    , ("distinct classes are not definitionally equal", "unequal :: Id ParityClass (classOf Zero) (classOf (Succ Zero))\nunequal = Refl ParityClass (classOf Zero)\n", "Type mismatch")
    , ("related classes are not definitionally equal", "related :: Id ParityClass (classOf Zero) (classOf two)\nrelated = Refl ParityClass (classOf Zero)\n", "Type mismatch")
    , ("a lift on an unknown class stays stuck", "stuckLift :: (q :: ParityClass) -> Id Bool (parityOf q) True\nstuckLift q = Refl Bool True\n", "Type mismatch")
    , ("a cast along soundness stays stuck", "stuckCast :: Id Nat (J ParityClass (classOf Zero) (\\y _ -> Nat) Zero (classOf two) soundProof) Zero\nstuckCast = Refl Nat Zero\n", "Type mismatch")
    , ("a match on classes of different variables does not refine them", "badMatch :: (a b :: Nat) -> Id ParityClass (classOf a) (classOf b) -> Id Nat a b\nbadMatch a b h = case h of { Refl -> Refl Nat a }\n", "Dependent elimination")
    , ("a match on classes of different numbers is not empty", "noClass :: Id ParityClass (classOf Zero) (classOf (Succ Zero)) -> Void\nnoClass h = case h of {}\n", "Non-exhaustive")
    , ("an index at another class is not an empty match", "noTag :: Tag (classOf (Succ Zero)) -> Void\nnoTag t = case t of {}\n", "Non-exhaustive")
    , ("an index at another class does not refine a constructor", "badTag :: Tag (classOf (Succ Zero)) -> Nat\nbadTag TagZero = Zero\n", "Dependent elimination")
    , ("a datatype cannot store a quotient of itself", "data Self :: Type where\n    MkSelf :: Quot Self (\\a b -> Id Nat Zero Zero) -> Self\n", "positive")
    , ("a match on soundness between concrete numbers is refused", "noMatch :: Id ParityClass (classOf Zero) (classOf two) -> Nat\nnoMatch h = case h of { Refl -> Zero }\n", "Dependent elimination")
    ]

-- | source text that must not parse, with the text the parse error must contain.
unparsableProbes :: [(String, Text)]
unparsableProbes =
    [ ("a pattern cannot take a class apart", "taken :: ParityClass -> Nat\ntaken q = case q of { Quot.mk _ _ a -> a }\n")
    , ("a quotient name cannot be defined", "Quot = Nat\n")
    ]

-- | run every probe against a context that already has the prelude.
testQuotients :: Context -> IO ()
testQuotients preludeContext = do
    base <- checkText "quotient preamble" preludeContext preamble
    assert (verifyCoreContext base == Right ()) "the core rejected the quotient preamble"
    assert (axiomUses base == [("Quot.sound", map Identifier ["soundProof", "usesSoundProof"])]) ("the trust footprint lists the definitions that depend on soundness: " ++ show (axiomUses base))
    mapM_ (assertAccepted base) acceptedProbes
    mapM_ (assertElaborated base) elaboratorOnlyProbes
    mapM_ (assertRejected base) rejectedProbes
    mapM_ assertUnparsable unparsableProbes
    testSpelling
    testSoundnessIsNotReflexivity
    testStrictRuns base
    testCompiledQuotients base

-- | parse and check source text in a context, stopping the suite on any failure.
checkText :: String -> Context -> Text -> IO Context
checkText label context source = do
    statements <- orFail (label ++ " parse") (parseProgram source)
    (updated, _, _) <- orFail label (checkStatements context statements)
    pure updated

-- | assert that the elaborator accepts a program and the core agrees on the whole context.
assertAccepted :: Context -> (String, Text) -> IO ()
assertAccepted base (label, source) = do
    updated <- checkText label base source
    assert (verifyCoreContext updated == Right ()) (label ++ ": the core rejected an accepted program")

-- | assert that the elaborator accepts a program.
assertElaborated :: Context -> (String, Text) -> IO ()
assertElaborated base (label, source) = do
    _ <- checkText label base source
    pure ()

-- | assert that the elaborator rejects a program with the expected diagnostic text.
assertRejected :: Context -> (String, Text, Text) -> IO ()
assertRejected base (label, source, expected) = do
    statements <- orFail (label ++ " parse") (parseProgram source)
    case checkStatements base statements of
        Left diagnostic ->
            assert
                (expected `Text.isInfixOf` renderTypeDiagnostic Nothing Nothing diagnostic)
                (label ++ ": diagnostic does not mention " ++ Text.unpack expected ++ ": " ++ show diagnostic)
        Right _ -> assert False (label ++ ": the elaborator accepted the program")

-- | assert that source text does not parse.
assertUnparsable :: (String, Text) -> IO ()
assertUnparsable (label, source) =
    assert (either (const True) (const False) (parseProgram source)) (label ++ ": the program parsed")

-- | the five constants parse to quotient constants and print with the names that parse back to them.
testSpelling :: IO ()
testSpelling = mapM_ assertSpelling [("Quot", QuotientType), ("Quot.mk", QuotientMake), ("Quot.lift", QuotientLift), ("Quot.ind", QuotientInduction), ("Quot.sound", QuotientSound)]
  where
    assertSpelling (name, constant) = do
        expression <- orFail (name ++ " parse") (parseExpression (Text.pack name))
        assert (unwrap expression == Quotient constant) (name ++ " is not read as a quotient constant: " ++ show expression)
        assert (prettyExpression (Quotient constant) == Text.pack name) (name ++ " does not print as written")

-- | a match on reflexivity that meets the proof from soundness stays stuck and never falls through to a later branch.
testSoundnessIsNotReflexivity :: IO ()
testSoundnessIsNotReflexivity = do
    let name = Identifier
        soundness = foldl (Application Explicit) (Quotient QuotientSound) (map (Literal . LitInt) [0, 0, 0, 0, 0])
        branch pattern result = CaseBranch pattern [GuardedRhs [] (Literal (LitInt result))] []
        matched = evaluate emptyEnvironment (Case soundness Nothing [branch (PatCon (name "Refl") []) 1, branch PatWild 2])
    assert (isStuck matched) ("a match on reflexivity must not select a later branch for a proof from soundness: " ++ show matched)
  where
    isStuck value = case value of
        VNeutral (NCase _ _ _ _) -> True
        _ -> False

-- | the strict evaluator takes a class as its representative and lifts by applying the function.
testStrictRuns :: Context -> IO ()
testStrictRuns base = do
    let name = Identifier
        constructors = Set.fromList (map name ["True", "False"])
        evaluates expression = fmap fst (evalStrictClosedErased (strictErasure base) 5000 (contextValues base) constructors expression)
        applied function argument = Application Explicit (Variable (name function)) argument
    assert (evaluates (applied "residueOfInt" (Literal (LitInt 7))) == Right (SValLit (LitInt 1))) "a strict run lifts a class to the residue of its representative"
    assert (evaluates (applied "classOfInt" (Literal (LitInt 7))) == Right (SValLit (LitInt 7))) "a strict run keeps the representative of a class"
    assert (evaluates (Variable (name "soundProof")) == Right SValProof) "a strict run never evaluates a soundness proof"
    assert (evaluates (applied "partialLift" (Literal (LitInt 9))) == Right (SValLit (LitInt 1))) "a strict run lifts through a partial application"
    assert (evaluates (applied "loopingLift" (Literal (LitInt 9))) == Right (SValLit (LitInt 1))) "a strict run never evaluates a respect proof that loops"
    assert (evaluates (Variable (name "holdsLifted")) == Right (SValLit (LitInt 7))) "a strict run lifts out of a quotient of a proposition"
    assert (evaluates (Variable (name "loopingHolds")) == Right (SValLit (LitInt 7))) "a strict run never evaluates the proof a class of a proposition is made of, passed as an argument"
    assert (evaluates (Variable (name "directLoopingHolds")) == Right (SValLit (LitInt 7))) "a strict run never evaluates the proof a class of a proposition is made of, written in place"

-- | the compiler stores a class as its representative and lifts by calling the function.
testCompiledQuotients :: Context -> IO ()
testCompiledQuotients base =
    case eraseSelectedDefinitions base (map Identifier ["residueOf", "classOfInt", "residueOfInt", "partialMake", "partialLift", "loopNat", "loopingLift", "holdsValue", "holdsOut", "holdsLifted", "loopingHolds", "directLoopingHolds"]) of
        Left errors -> assert False ("the quotient probes failed to erase: " ++ show errors)
        Right lmodule -> do
            let call name arguments = evalExpression lmodule (foldl LApp (LGlobal (Identifier name)) arguments)
                int = LLit . LitInt
            assert (lintModule lmodule == Right ()) ("the erased quotient probes lint: " ++ show (lintModule lmodule))
            assert (call "classOfInt" [int 7] == Right (LValLit (LitInt 7))) "a class is stored as its representative"
            assert (call "residueOfInt" [int 7] == Right (LValLit (LitInt 1))) "a lift applies its function to the representative"
            assert (call "residueOf" [int 9] == Right (LValLit (LitInt 1))) "a lift on a stored class applies its function"
            assert (call "partialMake" [int 5] == Right (LValLit (LitInt 5))) "a partly applied maker is the identity"
            assert (call "partialLift" [int 11] == Right (LValLit (LitInt 1))) "a partly applied lift applies its function"
            assert (call "loopingLift" [int 13] == Right (LValLit (LitInt 1))) "a compiled lift never evaluates a respect proof that loops"
            assert (call "holdsLifted" [] == Right (LValLit (LitInt 7))) "a compiled lift out of a quotient of a proposition computes"
            assert (call "loopingHolds" [] == Right (LValLit (LitInt 7))) "a compiled class of a proposition never evaluates its proof, passed as an argument"
            assert (call "directLoopingHolds" [] == Right (LValLit (LitInt 7))) "a compiled class of a proposition never evaluates its proof, written in place"
            assert (Map.member (Identifier "residueOf") (lmoduleDeclarations lmodule)) "the lifted function is a declaration"
