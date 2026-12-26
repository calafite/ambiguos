{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-23
module PropextTests (testPropext) where

import AST (AxiomConstant (..), Expression (..), Identifier (..))
import Compiler.LIR (LExpr (..), LModule (..))
import Compiler.LIR.Erase (eraseSelectedDefinitions)
import Compiler.LIR.Eval (LValue (..), evalExpression)
import Data.Text (Text)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import qualified Data.Text as Text
import Evaluation.Strict (StrictValue (..), evalStrictClosedErased)
import Core.Gate (axiomUses)
import Parser (parseExpression, parseProgram)
import Pretty (prettyExpression)
import ProbeSupport (assertAccepted, assertRejected, checkText)
import Support (assert, orFail, unwrap)
import TypeChecker (Context (..), emptyContext)
import TypeChecker.ProofErasure (strictErasure)

{- | propext as the elaborator sees it: typing, the identifications it allows
and the ones it refuses, the stuck cast, and the run and the compiler that
erase a cast along it. the kernel rule alone is tested in the core tests.
-}
testPropext :: Context -> IO ()
testPropext preludeContext = do
    base <- checkText "propext preamble" preludeContext preamble
    mapM_ (assertAccepted base) acceptedProbes
    mapM_ (assertRejected base) rejectedProbes
    assert (either (const True) (const False) (parseProgram "propext = Zero\n")) "the name of the axiom cannot be defined"
    testSpelling
    testTrustFootprint base
    testStrictRun base
    testCompiledCast base

-- | the propositions, the identification of two of them, a family indexed by propositions and a cast along the identification.
preamble :: Text
preamble =
    Text.unlines
        [ "data Truth :: Prop where"
        , "    TruthIntro :: Truth"
        , ""
        , "data Choice :: Prop where"
        , "    LeftChoice :: Choice"
        , "    RightChoice :: Choice"
        , ""
        , "data Falsum :: Prop where {}"
        , ""
        , "data Equivalent (p q :: Prop) :: Prop where"
        , "    EquivalentIntro :: (p -> q) -> (q -> p) -> Equivalent p q"
        , ""
        , "sameProp :: Id Prop Truth (Id Nat Zero Zero)"
        , "sameProp = propext (\\_ -> Refl Nat Zero) (\\_ -> TruthIntro)"
        , ""
        , "data Tagged :: Prop -> Type where"
        , "    TaggedTruth :: Tagged Truth"
        , "    TaggedEqual :: Tagged (Id Nat Zero Zero)"
        , ""
        , "castTagged :: Tagged Truth -> Tagged (Id Nat Zero Zero)"
        , "castTagged x = J Prop Truth (\\p _ -> Tagged p) x (Id Nat Zero Zero) sameProp"
        , ""
        , "tagBool :: {q :: Prop} -> Tagged q -> Bool"
        , "tagBool TaggedTruth = True"
        , "tagBool TaggedEqual = False"
        , ""
        , "stuckTag :: Bool"
        , "stuckTag = tagBool (castTagged TaggedTruth)"
        , ""
        , "castBool :: Bool"
        , "castBool = J Prop Truth (\\p _ -> Bool) True (Id Nat Zero Zero) sameProp"
        ]

-- | programs the elaborator and the core must both accept.
acceptedProbes :: [(String, Text)]
acceptedProbes =
    [ ("identification of two proved propositions", "agree :: Id Prop (Id Nat Zero Zero) (Id Nat (Succ Zero) (Succ Zero))\nagree = propext (\\_ -> Refl Nat (Succ Zero)) (\\_ -> Refl Nat Zero)\n")
    , ("identification from an equivalence", "fromEquivalence :: {p q :: Prop} -> Equivalent p q -> Id Prop p q\nfromEquivalence e = case e of { EquivalentIntro f g -> propext f g }\n")
    , ("identification of variables", "viaVariables :: {p q :: Prop} -> (p -> q) -> (q -> p) -> Id Prop p q\nviaVariables f g = propext f g\n")
    , ("symmetry through the axiom", "flipped :: Id Prop (Id Nat Zero Zero) Truth\nflipped = propext (\\_ -> TruthIntro) (\\_ -> Refl Nat Zero)\n")
    , ("identification of empty propositions", "emptyAgree :: Id Prop Falsum Falsum\nemptyAgree = propext (\\x -> x) (\\x -> x)\n")
    , ("a proof moved along the identification", "moved :: Id Nat Zero Zero\nmoved = J Prop Truth (\\p _ -> p) TruthIntro (Id Nat Zero Zero) sameProp\n")
    , ("a cast of data along the identification", "castData :: Bool\ncastData = J Prop Truth (\\p _ -> Bool) False (Id Nat Zero Zero) sameProp\n")
    , ("two identifications are equal", "unique :: Id (Id Prop Truth (Id Nat Zero Zero)) sameProp (propext (\\x -> case x of { TruthIntro -> Refl Nat Zero }) (\\_ -> TruthIntro))\nunique = Refl (Id Prop Truth (Id Nat Zero Zero)) sameProp\n")
    ]

-- | programs that must be refused, with text the diagnostic must contain.
rejectedProbes :: [(String, Text, Text)]
rejectedProbes =
    [ ("one direction missing", "half :: Id Prop Truth (Id Nat Zero Zero)\nhalf = propext (\\_ -> Refl Nat Zero)\n", "Type mismatch")
    , ("the axiom alone is not an identification", "bare :: Id Prop Truth (Id Nat Zero Zero)\nbare = propext\n", "Type mismatch")
    , ("a wrong direction", "wrong :: Id Prop Truth (Id Nat Zero Zero)\nwrong = propext (\\_ -> Refl Nat Zero) (\\_ -> Refl Nat Zero)\n", "Type mismatch")
    , ("types are not propositions", "types :: Id Type Nat Nat\ntypes = propext (\\x -> x) (\\x -> x)\n", "Type mismatch")
    , ("a proposition that is not proved", "unproved :: Id Prop Truth Falsum\nunproved = propext (\\_ -> abort Falsum) (\\x -> abort Truth)\n", "Type mismatch")
    , ("an empty match on an identification", "noMatch :: Id Prop Truth (Id Nat Zero Zero) -> Void\nnoMatch h = case h of {}\n", "Non-exhaustive")
    , ("a reflexivity match on an identification", "noRefl :: Id Prop Truth (Id Nat Zero Zero) -> Void\nnoRefl h = case h of { Refl -> abort Void }\n", "Dependent elimination")
    , ("a match cannot take a product apart", "decompose :: {a b c d :: Prop} -> Id Prop (a -> b) (c -> d) -> Id Prop a c\ndecompose h = case h of { Refl -> Refl Prop _ }\n", "Dependent elimination")
    , ("a cast along it is stuck", "stuckEqual :: Id Bool stuckTag True\nstuckEqual = Refl Bool True\n", "Type mismatch")
    , ("a cast along it is not the other value either", "stuckOther :: Id Bool stuckTag False\nstuckOther = Refl Bool False\n", "Type mismatch")
    , ("no closed contradiction from the stuck cast", "lie :: Id Bool True False\nlie = Refl Bool True\n", "Type mismatch")
    , ("a cast of data along it is stuck", "stuckData :: Id Bool castBool True\nstuckData = Refl Bool True\n", "Type mismatch")
    ]

-- | the axiom parses to its constant and prints with the name that parses back to it.
testSpelling :: IO ()
testSpelling = do
    expression <- orFail "propext parse" (parseExpression "propext")
    assert (unwrap expression == Axiom AxiomPropext) ("propext is not read as the axiom: " ++ show expression)
    assert (prettyExpression (Axiom AxiomPropext) == "propext") "the axiom does not print as written"

-- | the strict evaluator behind byRun never evaluates the proof of an identification and a cast along it is its base value.
testStrictRun :: Context -> IO ()
testStrictRun base = do
    let name = Identifier
        constructors = Set.fromList (map name ["True", "False", "TaggedTruth", "TaggedEqual"])
        evaluates expression = fmap fst (evalStrictClosedErased (strictErasure base) 5000 (contextValues base) constructors expression)
    assert (evaluates (Variable (name "sameProp")) == Right SValProof) "a strict run never evaluates the identification"
    written <- orFail "identification parse" (parseExpression "propext (\\_ -> Refl Nat Zero) (\\_ -> TruthIntro)")
    assert (evaluates written == Right SValProof) "a strict run takes the axiom applied to its arguments as a proof without evaluating them"
    assert (evaluates (Variable (name "castBool")) == Right (SValCon (name "True") [])) "a strict run moves a value along the identification without reading it"
    assert (evaluates (Variable (name "stuckTag")) == Right (SValCon (name "True") [])) "a strict run reads the tag of the value moved along the identification"

-- | the compiler erases the proof and a cast along it returns its base value.
testCompiledCast :: Context -> IO ()
testCompiledCast base =
    case eraseSelectedDefinitions base (map Identifier ["castBool", "tagBool", "castTagged", "stuckTag"]) of
        Left errors -> assert False ("the cast probes failed to erase: " ++ show errors)
        Right lmodule -> do
            let call name = evalExpression lmodule (LGlobal (Identifier name))
                truth = fmap (\tag -> LValCon tag []) (Map.lookup (Identifier "True") (lmoduleConstructors lmodule))
            assert (truth /= Nothing && fmap Right truth == Just (call "castBool")) "a compiled cast along the identification is its base value"
            assert (truth /= Nothing && fmap Right truth == Just (call "stuckTag")) ("a compiled tag of a value moved along the identification is the tag of the value: " ++ show (call "stuckTag"))

-- | declarations that reach the axiom in every way a dependency can be written, and one that does not.
trustSource :: Text
trustSource =
    Text.unlines
        [ "direct :: Id Prop Truth (Id Nat Zero Zero)"
        , "direct = propext (\\_ -> Refl Nat Zero) (\\_ -> TruthIntro)"
        , ""
        , "throughDefinition :: Id Prop Truth (Id Nat Zero Zero)"
        , "throughDefinition = direct"
        , ""
        , "throughType :: Id (Id Prop Truth (Id Nat Zero Zero)) direct direct -> Nat"
        , "throughType _ = Zero"
        , ""
        , "data Holder :: Type where"
        , "    MkHolder :: Id (Id Prop Truth (Id Nat Zero Zero)) direct direct -> Holder"
        , ""
        , "throughConstructor :: Holder -> Nat"
        , "throughConstructor _ = Zero"
        , ""
        , "independent :: Nat"
        , "independent = Zero"
        ]

-- | the footprint lists every definition that depends on the axiom, through values, types and constructors, and through names the prelude vouches for.
testTrustFootprint :: Context -> IO ()
testTrustFootprint base = do
    context <- checkText "trust footprint" base trustSource
    let listed = lookup "propext" (axiomUses context)
        names = map Identifier
    assert (fmap (filter (`elem` names ["direct", "throughDefinition", "throughType", "throughConstructor", "independent", "MkHolder", "Holder"])) listed == Just (names ["Holder", "MkHolder", "direct", "throughConstructor", "throughDefinition", "throughType"])) ("the footprint lists the dependents of propext: " ++ show listed)
    assert (lookup "Quot.sound" (axiomUses context) == Nothing) "an axiom nothing uses is not listed"
    assert (lookup "propext" (axiomUses emptyContext) == Nothing) "a context without the axiom lists nothing"
    let vouched = context{contextTrustedNames = Set.fromList (names ["direct"])}
        throughVouched = lookup "propext" (axiomUses vouched)
    assert (fmap (elem (Identifier "throughDefinition")) throughVouched == Just True) "a dependency through a name the prelude vouches for is still listed"
    assert (fmap (elem (Identifier "direct")) throughVouched == Just False) "a name the prelude vouches for is not printed"
