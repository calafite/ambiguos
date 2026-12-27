{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-24
-- modified: 2026-12-26

{- | comparisons that meet a proof whose reduction never ends.
with an impredicative proposition sort, two propositions known to be equal give the term of Abel and
Coquand: a closed proof that contracts to itself for ever. a checker that asks proof irrelevance
before it reduces a proof decides every comparison here at once, and one that does not never ends.
-}
module ProofConversionTests (testProofConversion) where

import AST (AccessConstant (..), AxiomConstant (..), CaseBranch (..), Expression (..), GuardedRhs (..), Identifier (..), Pattern (..), QuotientConstant (..), UniverseLevel (..), Visibility (..))
import qualified Control.Exception as Exception
import Core.Check (convertibleIn)
import Core.Gate (verifyCoreContext)
import qualified Core.Syntax as Core
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import Evaluation (areConvertible, areConvertibleWith, emptyEnvironment, normalize)
import Evaluation.TypeSort (neutralType, outerScopeWith, valueType)
import Evaluation.Value (Neutral (..), Value (..))
import qualified Module
import Parser (parseExpression)
import Pretty (prettyExpression)
import ProbeSupport (assertProbesWithin, checkText)
import Support (assert, orFail)
import System.Directory (createDirectoryIfMissing, getTemporaryDirectory, removeDirectoryRecursive)
import System.Timeout (timeout)
import TypeChecker (Context (..), synthesize)
import TypeChecker.Irrelevance (knownType)
import TypeChecker.Types (definitionallyEqual)
import TypeChecker.RunEnvironment (resultEnvironment)

-- | run every probe under a time limit, against a context that has the prelude and the looping proof.
testProofConversion :: Context -> IO ()
testProofConversion preludeContext = do
    base <- checkText "proof conversion preamble" preludeContext preamble
    assertProbesWithin 10000000 base (loopingProbes ++ hiddenProbes ++ computingProbes ++ unfoldedCaseAcceptedProbes ++ proofFormAcceptedProbes) (rejectedProbes ++ unfoldedCaseRefusedProbes ++ proofFormRefusedProbes)
    testJudgedSorts
    testDirectProofIrrelevance
    testSameNameAliasIrrelevance base
    testCoreUnfoldedCaseConversion
    testShownResults base

-- | the form the interactive session shows: a proof that would run for ever is shown as it stands, and data is still computed.
testShownResults :: Context -> IO ()
testShownResults base = do
    proof <- shown "looping Truth TruthIntro"
    assert (proof /= Nothing) "showing a looping proof did not end"
    number <- shown "J Prop Truth (\\p _ -> Nat) (Succ Zero) (Id Nat Zero Zero) (propext (\\_ -> Refl Nat Zero) (\\_ -> TruthIntro))"
    assert (number == Just "Succ Zero") ("a number moved along an identification is not computed: " ++ show number)
  where
    shown source = do
        expression <- orFail (Text.unpack source ++ " parse") (parseExpression source)
        (elaborated, resultType, _) <- orFail (Text.unpack source ++ " elaboration") (synthesize base expression)
        let text = prettyExpression (normalize (resultEnvironment base resultType) elaborated)
        timeout 5000000 (Exception.evaluate (Text.length text `seq` text))

{- | which eliminators compute, by the sort of their result type alone.
every case is one eliminator whose ends are equal, compared with its base case. it computes when its
result type is known to be a type of data, and stays stuck when that type is a proposition or unknown.
-}
testJudgedSorts :: IO ()
testJudgedSorts = do
    computes "a declared type" (Variable (name "D"))
    computes "a family applied to an argument" (apply (Variable (name "F")) (Variable (name "end")))
    computes "a sort" (Universe TypeLevel)
    computes "the empty type" VoidType
    computes "a function into data" (Pi Explicit (name "_") (Variable (name "P")) (Variable (name "D")))
    computes "a case whose branches are types of data" (choice (Variable (name "D")) (Variable (name "D")))
    computes "a case whose first branch says nothing" (choice (Variable (name "unknown")) (Variable (name "D")))
    computes "a function into a type bound by its domain" (Pi Explicit (name "t") (Universe TypeLevel) (Variable (name "t")))
    computes "a type bound outside a proposition" (Pi Explicit (name "t") (Universe TypeLevel) (Pi Explicit (name "p") (Universe PropLevel) (Variable (name "t"))))
    stuck "a proposition bound outside a type" (Pi Explicit (name "p") (Universe PropLevel) (Pi Explicit (name "t") (Universe TypeLevel) (Variable (name "p"))))
    stuck "a declared proposition" (Variable (name "P"))
    stuck "a predicate applied to an argument" (apply (Variable (name "Q")) (Variable (name "end")))
    stuck "an identity" (foldl apply Identity [Variable (name "D"), Variable (name "end"), Variable (name "end")])
    stuck "a function into a proposition" (Pi Explicit (name "_") (Variable (name "D")) (Variable (name "P")))
    stuck "a function into a proposition bound by its domain" (Pi Explicit (name "t") (Universe PropLevel) (Variable (name "t")))
    stuck "a case whose branches are propositions" (choice (Variable (name "P")) (Variable (name "P")))
    stuck "an unknown name" (Variable (name "unknown"))
    stuck "a metavariable" (MetaVar 0)
    assert (belowLambda (Just TypeLevel) (Just TypeLevel)) "an eliminator does not compute at a type bound by the two lambdas compared"
    assert (belowLambda Nothing (Just TypeLevel)) "an eliminator does not compute at a type bound by the lambda with a written domain"
    assert (not (belowLambda (Just PropLevel) (Just PropLevel))) "an eliminator computes at a proposition bound by the two lambdas compared"
    assert (same (lambda (Just TypeLevel) (eliminatorTo (apply (Variable (name "g")) bound) bound)) (Variable (name "g"))) "an eliminator does not compute at a type bound by eta"
    assert (same (product' (eliminatorTo (Variable (name "base")) bound)) (product' (Variable (name "base")))) "an eliminator does not compute at a type bound by a product"
  where
    bound = Variable (name "t")
    lambda sort = Lambda Explicit (name "t") (fmap Universe sort)
    product' = Pi Explicit (name "t") (Universe TypeLevel)
    belowLambda left right = same (lambda left (eliminator bound)) (lambda right (Variable (name "base")))
    same = areConvertible declared emptyEnvironment
    name = Identifier
    apply = Application Explicit
    predicate sort = Pi Explicit (name "_") (Variable (name "D")) (Universe sort)
    declared identifier =
        lookup
            identifier
            [ (name "D", Universe TypeLevel)
            , (name "P", Universe PropLevel)
            , (name "F", predicate TypeLevel)
            , (name "Q", predicate PropLevel)
            ]
    choice zeroType succType = Case (Variable (name "number")) Nothing [branch "Zero" zeroType, branch "Succ" succType]
    branch constructor body = CaseBranch (PatCon (name constructor) []) [GuardedRhs [] body] []
    eliminator = eliminatorTo (Variable (name "base"))
    eliminatorTo base result =
        foldl
            apply
            J
            [ Variable (name "D")
            , Variable (name "end")
            , Lambda Explicit (name "y") Nothing (Lambda Explicit (name "e") Nothing result)
            , base
            , Variable (name "end")
            , Axiom AxiomPropext
            ]
    contracts result = same (eliminator result) (Variable (name "base"))
    computes label result = assert (contracts result) ("an eliminator does not compute at " ++ label)
    stuck label result = assert (not (contracts result)) ("an eliminator computes at " ++ label)

-- | the looping proof, built from the axiom and from a hypothesis, and the data the probes put proofs into.
preamble :: Text
preamble =
    Text.unlines
        [ "data Truth :: Prop where"
        , "    TruthIntro :: Truth"
        , ""
        , "data Boxed :: Type where"
        , "    Box :: Truth -> Boxed"
        , ""
        , "Every :: Prop"
        , "Every = (a :: Prop) -> a -> a"
        , ""
        , "delta :: Every -> Every"
        , "delta z = z (Every -> Every) (\\x -> x) z"
        , ""
        , "omega :: Every"
        , "omega = \\a x -> J Prop (Every -> Every) (\\p _ -> p) delta a (propext (\\_ -> x) (\\_ -> delta))"
        , ""
        , "looping :: Every"
        , "looping = delta omega"
        , ""
        , "ident :: Every"
        , "ident = \\a x -> x"
        , ""
        , "Extensional :: Prop"
        , "Extensional = (p q :: Prop) -> p -> q -> Id Prop p q"
        , ""
        , "omegaFrom :: Extensional -> Every"
        , "omegaFrom ext = \\a x -> J Prop (Every -> Every) (\\p _ -> p) delta a (ext (Every -> Every) a delta x)"
        , ""
        , "Self :: Prop -> Prop"
        , "Self p = p"
        , ""
        , "data Indexed :: Every -> Type where"
        , "    MkIndexed :: Indexed ident"
        , ""
        , "data Holder :: Type where"
        , "    Hold :: ((a :: Prop) -> a -> a) -> Holder"
        , ""
        , "selfSame :: Id Prop (Every -> Every) (Every -> Every)"
        , "selfSame = propext (\\_ -> \\z -> z) (\\_ -> delta)"
        ]

-- | the first contraction of the looping proof, written out with the eliminator at its head.
eliminatorHead :: Text
eliminatorHead = "(J Prop (Every -> Every) (\\p _ -> p) delta (Every -> Every) selfSame omega)"

-- | comparisons of the looping proof with another proof, in every place that compares two terms.
loopingProbes :: [(String, Text)]
loopingProbes =
    [ ("two proofs, one headed by the eliminator", "same :: Id Every " <> eliminatorHead <> " ident\nsame = Refl Every ident\n")
    , ("the eliminator on the other side", "same :: Id Every ident " <> eliminatorHead <> "\nsame = Refl Every " <> eliminatorHead <> "\n")
    , ("a proof in a constructor below a lambda", "same :: Id (Nat -> Boxed) (\\(n :: Nat) -> Box (looping Truth TruthIntro)) (\\(n :: Nat) -> Box TruthIntro)\nsame = Refl (Nat -> Boxed) (\\(n :: Nat) -> Box TruthIntro)\n")
    , ("a match on reflexivity between the two proofs", "use :: Id Every looping ident -> Nat\nuse h = case h of { Refl -> Zero }\n")
    , ("a match on a family indexed by the proof", "use :: Indexed " <> eliminatorHead <> " -> Nat\nuse x = case x of { MkIndexed -> Zero }\n")
    , ("a loop from a hypothesis, with no axiom", "same :: (ext :: Extensional) -> Id Every (J Prop (Every -> Every) (\\p _ -> p) delta (Every -> Every) (ext (Every -> Every) (Every -> Every) delta delta) (omegaFrom ext)) ident\nsame ext = Refl Every ident\n")
    , ("a loop written out with no definition in it", "same :: Id " <> every <> " (" <> inlineLoop <> ") " <> inlineIdentity <> "\nsame = Refl " <> every <> " " <> inlineIdentity <> "\n")
    , ("the same loop in a constructor", "same :: Id Holder (Hold (" <> inlineLoop <> ")) (Hold " <> inlineIdentity <> ")\nsame = Refl Holder (Hold " <> inlineIdentity <> ")\n")
    , ("the ends of the eliminator are equal and its proof loops", "same :: Id Nat (J Nat Zero (\\y _ -> Nat) (Succ Zero) Zero (looping (Id Nat Zero Zero) (Refl Nat Zero))) (Succ Zero)\nsame = Refl Nat (Succ Zero)\n")
    , ("a proof out of the empty type", "same :: (v :: Void) -> Id Every (abort Every v) ident\nsame v = Refl Every ident\n")
    , ("an index that is a match once it is reduced", "castBy :: (p q :: Prop) -> Id Prop p q -> p -> q\ncastBy p q Refl x = x\n\nuse :: Indexed (castBy Every Every (propext (\\z -> z) (\\z -> z)) ident) -> Nat\nuse x = case x of { MkIndexed -> Zero }\n")
    , ("a loop below a field of a match", "same :: (n :: Nat) -> Id Boxed (case n of { Zero -> Box TruthIntro; Succ k -> Box (looping (Id Nat k k -> Truth) (\\_ -> TruthIntro) (Refl Nat k)) }) (case n of { Zero -> Box TruthIntro; Succ k -> Box TruthIntro })\nsame n = Refl Boxed (case n of { Zero -> Box TruthIntro; Succ k -> Box TruthIntro })\n")
    ]
  where
    every = "((a :: Prop) -> a -> a)"
    inlineIdentity = "(\\(a :: Prop) -> \\(x :: a) -> x)"
    inlineDelta = "(\\(z :: " <> every <> ") -> z (" <> every <> " -> " <> every <> ") (\\(x :: " <> every <> ") -> x) z)"
    inlineOmega = "(\\(a :: Prop) -> \\(x :: a) -> J Prop (" <> every <> " -> " <> every <> ") (\\(p :: Prop) -> \\(e :: Id Prop (" <> every <> " -> " <> every <> ") p) -> p) " <> inlineDelta <> " a (propext (\\(w :: " <> every <> " -> " <> every <> ") -> x) (\\(w :: a) -> " <> inlineDelta <> ")))"
    inlineLoop = inlineDelta <> " " <> inlineOmega

-- | the type that says the result is a proof is hidden behind something the checker must look through.
hiddenProbes :: [(String, Text)]
hiddenProbes =
    [ ("a motive that is a definition", "same :: Id Every (J Prop (Every -> Every) (\\p _ -> Self p) delta (Every -> Every) selfSame omega) ident\nsame = Refl Every ident\n")
    , ("a motive with a case that does not compute", "TruthAt :: Nat -> Prop\nTruthAt n = case n of { Zero -> Truth; Succ k -> Truth }\n\nsame :: (n :: Nat) -> (t :: TruthAt n) -> Id (Nat -> Boxed) (\\(m :: Nat) -> Box (J Prop (Every -> Every) (\\p _ -> TruthAt n -> p) (\\_ -> delta) (Every -> Every) selfSame t omega Truth TruthIntro)) (\\(m :: Nat) -> Box TruthIntro)\nsame n t = Refl (Nat -> Boxed) (\\(m :: Nat) -> Box TruthIntro)\n")
    , ("a motive that returns a function into a proof", "same :: Id (Nat -> Boxed) (\\(m :: Nat) -> Box (J Prop (Every -> Every) (\\p _ -> Nat -> p) (\\_ -> delta) (Every -> Every) selfSame m omega Truth TruthIntro)) (\\(m :: Nat) -> Box TruthIntro)\nsame = Refl (Nat -> Boxed) (\\(m :: Nat) -> Box TruthIntro)\n")
    , ("a proposition that is bound by the lambdas compared", "same :: Id ((a :: Prop) -> a -> (a -> Boxed) -> Boxed) (\\(a :: Prop) -> \\(x :: a) -> \\(f :: a -> Boxed) -> f (J Prop a (\\p _ -> p) x a (propext (\\y -> y) (\\y -> y)))) (\\(a :: Prop) -> \\(x :: a) -> \\(f :: a -> Boxed) -> f x)\nsame = Refl ((a :: Prop) -> a -> (a -> Boxed) -> Boxed) (\\(a :: Prop) -> \\(x :: a) -> \\(f :: a -> Boxed) -> f x)\n")
    ]

-- | the eliminator still computes on data, on types and on families of data when its ends are equal.
computingProbes :: [(String, Text)]
computingProbes =
    [ ("data in a type", "same :: (n :: Nat) -> (h :: Id Nat n n) -> Id Nat (J Nat n (\\y _ -> Nat) (Succ Zero) n h) (Succ Zero)\nsame n h = Refl Nat (Succ Zero)\n")
    , ("a member of a type variable", "same :: (a :: Type) -> (x :: a) -> (n :: Nat) -> (h :: Id Nat n n) -> Id a (J Nat n (\\y _ -> a) x n h) x\nsame a x n h = Refl a x\n")
    , ("a member of a family", "same :: (f :: Nat -> Type) -> (n :: Nat) -> (x :: f n) -> (h :: Id Nat n n) -> Id (f n) (J Nat n (\\y _ -> f y) x n h) x\nsame f n x h = Refl (f n) x\n")
    , ("a proposition, which is not a proof", "same :: (n :: Nat) -> (h :: Id Nat n n) -> Id Prop (J Nat n (\\y _ -> Prop) Truth n h) Truth\nsame n h = Refl Prop Truth\n")
    , ("a type", "same :: (n :: Nat) -> (h :: Id Nat n n) -> Id Type (J Nat n (\\y _ -> Type) Nat n h) Nat\nsame n h = Refl Type Nat\n")
    , ("a function into data, applied", "same :: (n :: Nat) -> (h :: Id Nat n n) -> Id Nat (J Nat n (\\y _ -> Nat -> Nat) (\\m -> Succ m) n h Zero) (Succ Zero)\nsame n h = Refl Nat (Succ Zero)\n")
    , ("a type that is a case that does not compute", "Pick :: Bool -> Type\nPick b = case b of { True -> Nat; False -> Bool }\n\nsame :: (b :: Bool) -> (x :: Pick b) -> (n :: Nat) -> (h :: Id Nat n n) -> Id (Pick b) (J Nat n (\\y _ -> Pick b) x n h) x\nsame b x n h = Refl (Pick b) x\n")
    , ("a member of a type bound by the lambdas compared", "same :: Id ((a :: Type) -> a -> (n :: Nat) -> Id Nat n n -> a) (\\(a :: Type) -> \\(x :: a) -> \\(n :: Nat) -> \\(h :: Id Nat n n) -> J Nat n (\\y _ -> a) x n h) (\\(a :: Type) -> \\(x :: a) -> \\(n :: Nat) -> \\(h :: Id Nat n n) -> x)\nsame = Refl ((a :: Type) -> a -> (n :: Nat) -> Id Nat n n -> a) (\\(a :: Type) -> \\(x :: a) -> \\(n :: Nat) -> \\(h :: Id Nat n n) -> x)\n")
    , ("data below a lambda", "same :: (n :: Nat) -> (h :: Id Nat n n) -> Id (Nat -> Nat) (\\(m :: Nat) -> J Nat n (\\y _ -> Nat) m n h) (\\(m :: Nat) -> m)\nsame n h = Refl (Nat -> Nat) (\\(m :: Nat) -> m)\n")
    ]

-- | looping proofs do not make different things equal.
rejectedProbes :: [(String, Text, Text)]
rejectedProbes =
    [ ("a looping proof of another identity", "bad :: Id Nat Zero (Succ Zero)\nbad = looping (Id Nat Zero Zero) (Refl Nat Zero)\n", "Type mismatch")
    , ("data next to a looping proof stays apart", "bad :: Id (Nat -> Pair Boxed Nat) (\\(n :: Nat) -> Pair (Box (looping Truth TruthIntro)) Zero) (\\(n :: Nat) -> Pair (Box TruthIntro) (Succ Zero))\nbad = Refl (Nat -> Pair Boxed Nat) (\\(n :: Nat) -> Pair (Box TruthIntro) (Succ Zero))\n", "Type mismatch")
    , ("the ends of the eliminator differ and its proof loops", "bad :: (n :: Nat) -> (h :: Id Nat Zero n) -> Id Nat (J Nat Zero (\\y _ -> Nat) (Succ Zero) n (looping (Id Nat Zero n) h)) (Succ Zero)\nbad n h = Refl Nat (Succ Zero)\n", "Type mismatch")
    , ("a match on reflexivity between a looping proof and data does not remove the case", "bad :: Id Nat (Succ Zero) Zero -> Id Every looping ident -> Void\nbad p h = case h of {}\n", "Non-exhaustive")
    ]

{- | direct conversion checks for proof irrelevance across same and different
propositions, same-name constructors, axioms, quotient proofs, accessibility
equations, byRun, and stuck cases.
-}
testDirectProofIrrelevance :: IO ()
testDirectProofIrrelevance = do
    assert (same (Variable (name "h")) (Variable (name "k"))) "two variables of one proposition are equal"
    assert (not (same (Variable (name "h")) (Variable (name "other")))) "variables of two different propositions stay distinct"
    assert (not (sameWith (Variable (name "xP")) (Variable (name "SameP")))) "ambiguous same-name proposition/constructor has no untyped proof reading"
    assert (sameWith (idOf (Variable (name "SameP")) (Variable (name "xP")) (Variable (name "SameP"))) (idOf (Variable (name "SameP")) (Variable (name "xP")) (Variable (name "xP")))) "same-name proposition constructor equals a proof variable at expected type SameP"
    assert (not (sameWith (apply (Variable (name "T")) (Variable (name "Zero"))) (apply (Variable (name "T")) (apply (Variable (name "Succ")) (Variable (name "Zero")))))) "same-name indexed proposition types T Zero and T (Succ Zero) stay distinct"
    assert (not (sameWith (idOf (Universe PropLevel) (apply (Variable (name "T")) (Variable (name "Zero"))) (apply (Variable (name "T")) (apply (Variable (name "Succ")) (Variable (name "Zero"))))) (idOf (Universe PropLevel) (apply (Variable (name "T")) (Variable (name "Zero"))) (apply (Variable (name "T")) (Variable (name "Zero")))))) "Id Prop distinguishes T Zero and T (Succ Zero)"
    assert (sameWith (idOf (apply (Variable (name "T")) (Variable (name "Zero"))) (apply (Variable (name "T")) (Variable (name "Zero"))) (apply (Variable (name "T")) (apply (Variable (name "Succ")) (Variable (name "Zero"))))) (idOf (apply (Variable (name "T")) (Variable (name "Zero"))) (apply (Variable (name "T")) (Variable (name "Zero"))) (apply (Variable (name "T")) (Variable (name "Zero"))))) "Id (T Zero) equates proofs T Zero and T (Succ Zero) via equalAtType"
    assert (not (sameWith (Variable (name "SameP")) (Variable (name "SameQ")))) "two different same-name propositions stay distinct"
    assert (not (sameWith (Variable (name "xBox")) (Variable (name "SameBox")))) "same-name data constructor stays distinct from a data variable"
    let propextPP = foldl apply (Application Implicit (Application Implicit (Axiom AxiomPropext) (Variable (name "Truth"))) (Variable (name "Truth"))) [Variable (name "idT"), Variable (name "idT")]
    assert (same propextPP (Variable (name "eqTT"))) "propext equals a proof of the same proposition equality"
    assert (not (same propextPP (Variable (name "eqTO")))) "propext stays distinct from a proof of a different proposition equality"
    let quotSoundDD = foldl apply (Quotient QuotientSound) [Variable (name "D"), Variable (name "Rel"), Variable (name "d"), Variable (name "d"), Variable (name "relDD")]
    assert (same quotSoundDD (Variable (name "eqQuotDD"))) "Quot.sound equals a proof of the same quotient equality"
    assert (not (same quotSoundDD (Variable (name "eqQuotDO")))) "Quot.sound stays distinct from a proof of a different quotient equality"
    let quotIndQ = foldl apply (Quotient QuotientInduction) [Variable (name "D"), Variable (name "Rel"), Variable (name "QMot"), Variable (name "qStep"), Variable (name "qVal")]
    assert (same quotIndQ (Variable (name "qProof"))) "Quot.ind equals a proof of the same motive application"
    assert (not (same quotIndQ (Variable (name "other")))) "Quot.ind stays distinct from a proof of another proposition"
    let fixEqTerm = foldl apply (Access AccessFixEq) [Variable (name "D"), Variable (name "Rel"), Variable (name "DMot"), Variable (name "fStep"), Variable (name "d"), Variable (name "accD"), Variable (name "kStep")]
    assert (same fixEqTerm (Variable (name "eqFixD"))) "Acc.fixEq equals a proof of the same unfolding identity"
    assert (not (same fixEqTerm (Variable (name "eqFixWrong")))) "Acc.fixEq stays distinct from a proof of a different identity"
    assert (same (ByRun (Variable (name "b"))) (Variable (name "eqBoolTrue"))) "byRun equals a proof of Id Bool b True"
    assert (not (same (ByRun (Variable (name "b"))) (Variable (name "eqBoolOther")))) "byRun stays distinct from a proof of a different boolean equality"
    let branch ctor body = CaseBranch (PatCon (name ctor) []) [GuardedRhs [] body] []
        caseWithMotive = Case (Variable (name "b")) (Just (name "_", Variable (name "Truth"))) [branch "True" (Variable (name "h")), branch "False" (Variable (name "k"))]
        caseNoMotive = Case (Variable (name "b")) Nothing [branch "True" (Variable (name "h")), branch "False" (Variable (name "k"))]
        caseDepMotive = Case (Variable (name "b")) (Just (name "v", apply (Variable (name "Fam")) (Variable (name "v")))) [branch "True" (Variable (name "famTrue")), branch "False" (Variable (name "famFalse"))]
        caseWithMeta = Case (Variable (name "b")) (Just (name "_", Variable (name "Truth"))) [branch "True" (MetaVar 0), branch "False" (Variable (name "k"))]
    assert (same caseWithMotive (Variable (name "h"))) "a stuck match with a written proposition motive equals a proof of that proposition"
    assert (not (same caseNoMotive (Variable (name "h")))) "a stuck match without a written motive does not guess its type from a branch"
    assert (not (same caseDepMotive (Variable (name "famTrue")))) "a stuck match with a dependent motive stays distinct from branch one's type"
    assert (not (same caseWithMeta (Variable (name "h")))) "a stuck match holding an unsolved metavariable is not equated by proof irrelevance"
  where
    same = areConvertible declared emptyEnvironment
    sameWith = areConvertibleWith declaredTerm declaredKind emptyEnvironment
    name = Identifier
    apply = Application Explicit
    idOf ty x y = foldl apply Identity [ty, x, y]
    quotOf = foldl apply (Quotient QuotientType) [Variable (name "D"), Variable (name "Rel")]
    mkOf x = foldl apply (Quotient QuotientMake) [Variable (name "D"), Variable (name "Rel"), x]
    fixOf x h = foldl apply (Access AccessFix) [Variable (name "D"), Variable (name "Rel"), Variable (name "DMot"), Variable (name "fStep"), x, h]
    recLam =
        Lambda Explicit (name "y") (Just (Variable (name "D")))
            $ Lambda Explicit (name "ry") (Just (foldl apply (Variable (name "Rel")) [Variable (name "y"), Variable (name "d")]))
            $ fixOf (Variable (name "y")) (foldl apply (Variable (name "kStep")) [Variable (name "y"), Variable (name "ry")])
    declared identifier =
        lookup
            identifier
            [ (name "Bool", Universe TypeLevel)
            , (name "D", Universe TypeLevel)
            , (name "Truth", Universe PropLevel)
            , (name "OtherTruth", Universe PropLevel)
            , (name "Fam", Pi Explicit (name "_") (Variable (name "Bool")) (Universe PropLevel))
            , (name "Rel", Pi Explicit (name "_") (Variable (name "D")) (Pi Explicit (name "_") (Variable (name "D")) (Universe PropLevel)))
            , (name "QMot", Pi Explicit (name "_") quotOf (Universe PropLevel))
            , (name "DMot", Pi Explicit (name "_") (Variable (name "D")) (Universe TypeLevel))
            , (name "h", Variable (name "Truth"))
            , (name "k", Variable (name "Truth"))
            , (name "other", Variable (name "OtherTruth"))
            , (name "b", Variable (name "Bool"))
            , (name "b2", Variable (name "Bool"))
            , (name "d", Variable (name "D"))
            , (name "d2", Variable (name "D"))
            , (name "famTrue", apply (Variable (name "Fam")) (Variable (name "True")))
            , (name "famFalse", apply (Variable (name "Fam")) (Variable (name "False")))
            , (name "eqTT", idOf (Universe PropLevel) (Variable (name "Truth")) (Variable (name "Truth")))
            , (name "eqTO", idOf (Universe PropLevel) (Variable (name "Truth")) (Variable (name "OtherTruth")))
            , (name "eqQuotDD", idOf quotOf (mkOf (Variable (name "d"))) (mkOf (Variable (name "d"))))
            , (name "eqQuotDO", idOf quotOf (mkOf (Variable (name "d"))) (mkOf (Variable (name "d2"))))
            , (name "qVal", quotOf)
            , (name "qProof", apply (Variable (name "QMot")) (Variable (name "qVal")))
            , (name "eqFixD", idOf (apply (Variable (name "DMot")) (Variable (name "d"))) (fixOf (Variable (name "d")) (Variable (name "accD"))) (foldl apply (Variable (name "fStep")) [Variable (name "d"), recLam]))
            , (name "eqFixWrong", idOf (apply (Variable (name "DMot")) (Variable (name "d"))) (fixOf (Variable (name "d")) (Variable (name "accD"))) (Variable (name "d2")))
            , (name "eqBoolTrue", idOf (Variable (name "Bool")) (Variable (name "b")) (Variable (name "True")))
            , (name "eqBoolOther", idOf (Variable (name "Bool")) (Variable (name "b2")) (Variable (name "True")))
            ]
    declaredTerm identifier =
        lookup
            identifier
            [ (name "Nat", Universe TypeLevel)
            , (name "Zero", Variable (name "Nat"))
            , (name "Succ", Pi Explicit (name "_") (Variable (name "Nat")) (Variable (name "Nat")))
            , (name "xP", Variable (name "SameP"))
            , (name "xBox", Variable (name "SameBox"))
            ]
    declaredKind identifier =
        lookup
            identifier
            [ (name "Nat", Universe TypeLevel)
            , (name "Zero", Variable (name "Nat"))
            , (name "Succ", Pi Explicit (name "_") (Variable (name "Nat")) (Variable (name "Nat")))
            , (name "SameP", Universe PropLevel)
            , (name "SameQ", Universe PropLevel)
            , (name "SameBox", Universe TypeLevel)
            , (name "T", Pi Explicit (name "_") (Variable (name "Nat")) (Universe PropLevel))
            , (name "xP", Variable (name "SameP"))
            , (name "xBox", Variable (name "SameBox"))
            ]

{- | a name that is both a datatype and a constructor has no known type directly
or through an alias, while a constructor with another name keeps its type.
-}
testSameNameAliasIrrelevance :: Context -> IO ()
testSameNameAliasIrrelevance base = do
    ctx0 <-
        checkText
            "same-name alias setup"
            base
            ( Text.unlines
                [ "data SameT :: Nat -> Prop where"
                , "    SameT :: (n :: Nat) -> SameT Zero"
                , ""
                , "data OtherT :: Nat -> Prop where"
                , "    MkOtherT :: (n :: Nat) -> OtherT Zero"
                , ""
                , "proofSameT :: SameT Zero"
                , "proofSameT = SameT Zero"
                ]
            )
    let aliasT = Identifier "Q.SameT"
        ctx =
            ctx0
                { contextAliases = Map.insert aliasT (Identifier "SameT") (contextAliases ctx0)
                , contextTypes = maybe (contextTypes ctx0) (\ty -> Map.insert aliasT ty (contextTypes ctx0)) (Map.lookup (Identifier "SameT") (contextTypes ctx0))
                }
        appZero ident = Application Explicit (Variable ident) (Variable (Identifier "Zero"))
    let scope =
            outerScopeWith
                (\ident -> if ident == Identifier "SameT" then Just (VNeutral (NVar (Identifier "SameT"))) else Nothing)
                (\ident -> if ident == Identifier "SameT" then Just (VUniverse PropLevel) else Nothing)
                emptyEnvironment
    assert (knownType ctx (Variable (Identifier "SameT")) == Nothing) "knownType answers nothing for a same-name datatype/constructor"
    assert (knownType ctx (appZero (Identifier "SameT")) == Nothing) "knownType answers nothing for an application headed by a same-name datatype/constructor"
    assert (knownType ctx (Variable aliasT) == Nothing) "knownType answers nothing for an alias of a same-name datatype/constructor"
    assert (knownType ctx (appZero aliasT) == Nothing) "knownType answers nothing for an application headed by an alias of a same-name datatype/constructor"
    assert (knownType ctx (appZero (Identifier "MkOtherT")) /= Nothing) "knownType still reads a distinct-name constructor"
    assert
        ( not
            ( definitionallyEqual
                ctx
                (appZero (Identifier "SameT"))
                (Application Explicit (Variable (Identifier "SameT")) (Application Explicit (Variable (Identifier "Succ")) (Variable (Identifier "Zero"))))
            )
        )
        "definitionallyEqual keeps distinct same-name indexed types apart"
    assert (knownType ctx (Variable (Identifier "proofSameT")) /= Nothing) "knownType still reads a proof definition of SameT Zero"
    assert (neutralType scope (NVar (Identifier "SameT")) == Nothing) "neutralType answers nothing for a name that is both a datatype and a constructor"
    assert (valueType scope (VCon (Identifier "SameT") [(Explicit, VCon (Identifier "Zero") [])]) == Nothing) "valueType answers nothing for a constructor that is also a datatype"
    preludeSource <- TextIO.readFile "prelude.amb"
    tmpBase <- getTemporaryDirectory
    let dir = tmpBase ++ "/ambiguos-same-name-alias-test"
    Exception.bracket_
        (createDirectoryIfMissing True dir)
        (removeDirectoryRecursive dir)
        ( do
            TextIO.writeFile (dir ++ "/prelude.amb") preludeSource
            TextIO.writeFile (dir ++ "/SameMod.amb") $
                Text.unlines
                    [ "import prelude"
                    , ""
                    , "data SameT :: Nat -> Prop where"
                    , "    SameT :: (n :: Nat) -> SameT Zero"
                    ]
            TextIO.writeFile (dir ++ "/QualOk.amb") $
                Text.unlines
                    [ "import prelude"
                    , "import qualified SameMod as Q"
                    , ""
                    , "ok :: Id (Q.SameT Zero) (Q.SameT Zero) (Q.SameT (Succ Zero))"
                    , "ok = Refl (Q.SameT Zero) (Q.SameT Zero)"
                    ]
            TextIO.writeFile (dir ++ "/QualBad.amb") $
                Text.unlines
                    [ "import prelude"
                    , "import qualified SameMod as Q"
                    , ""
                    , "bad :: Q.SameT Zero -> Q.SameT (Succ Zero)"
                    , "bad x = x"
                    ]
            okLoaded <- Module.loadModule (dir ++ "/QualOk.amb")
            okCtx <- orFail "qualified same-name proof equality load" okLoaded
            assert (verifyCoreContext okCtx == Right ()) "core accepts qualified same-name proof equality"
            badLoaded <- Module.loadModule (dir ++ "/QualBad.amb")
            case badLoaded of
                Left err ->
                    assert
                        ("TypeMismatch" `Text.isInfixOf` Text.pack (show err))
                        ("qualified same-name type mismatch gave unexpected error: " ++ show err)
                Right _ -> assert False "elaborator accepted distinct aliased same-name types Q.SameT Zero and Q.SameT (Succ Zero)"
        )

-- | hand-built core checks comparing unfolded case expressions whose scrutinees apply a function to proofs.
testCoreUnfoldedCaseConversion :: IO ()
testCoreUnfoldedCaseConversion = do
    assert (convertibleIn coreEnv [truthT, truthT, truthFunT] (app2 (defRef "neg") (Core.Bound 2) (Core.Bound 1)) (app1 (defRef "not") (app1 (Core.Bound 2) (Core.Bound 0))) == Right True) "core accepts neg g h == not (g k)"
    assert (convertibleIn coreEnv [truthT, truthFunT, truthFunT] (app2 (defRef "neg") (Core.Bound 2) (Core.Bound 0)) (app1 (defRef "not") (app1 (Core.Bound 1) (Core.Bound 0))) == Right False) "core refuses neg g h == not (g' h)"
    assert (convertibleIn coreEnv [otherTruthT, truthT] (Core.Bound 1) (Core.Bound 0) == Right False) "core refuses proofs of two different propositions"
    assert (convertibleIn coreEnv [otherTruthT, truthT, polyFunT] (app1 (defRef "not") (app2 (Core.Bound 2) truthT (Core.Bound 1))) (app1 (defRef "not") (app2 (Core.Bound 2) otherTruthT (Core.Bound 0))) == Right False) "core refuses not (f Truth h) == not (f OtherTruth k)"
    assert (convertibleIn coreEnv [natT, natT, natFunT] (app2 (defRef "negNat") (Core.Bound 2) (Core.Bound 1)) (app1 (defRef "not") (app1 (Core.Bound 2) (Core.Bound 0))) == Right False) "core refuses data arguments in place of proofs"
    assert (convertibleIn coreEnv [truthT, truthT, truthFunT] (app2 (defRef "neg") (Core.Bound 2) (Core.Bound 1)) (app1 (defRef "otherBool") (app1 (Core.Bound 2) (Core.Bound 0))) == Right False) "core refuses branches in another order with other results"
  where
    app1 = Core.Application Explicit
    app2 f x y = Core.Application Explicit (Core.Application Explicit f x) y
    defRef = Core.Global . Core.DefinitionRef . Identifier
    boolT = Core.Global (Core.DataRef (Identifier "Bool"))
    truthT = Core.Global (Core.DataRef (Identifier "Truth"))
    otherTruthT = Core.Global (Core.DataRef (Identifier "OtherTruth"))
    natT = Core.Global (Core.DataRef (Identifier "Nat"))
    truthFunT = Core.Pi Explicit truthT boolT
    natFunT = Core.Pi Explicit natT boolT
    polyFunT = Core.Pi Explicit Core.Prop (Core.Pi Explicit (Core.Bound 0) boolT)
    falseC = Core.Global (Core.ConstructorRef (Identifier "Bool") (Identifier "False"))
    trueC = Core.Global (Core.ConstructorRef (Identifier "Bool") (Identifier "True"))
    boolDecl =
        Core.DataDecl
            Core.typeSort
            0
            ( Map.fromList
                [ (Identifier "False", boolT)
                , (Identifier "True", boolT)
                ]
            )
    truthDecl =
        Core.DataDecl
            Core.Prop
            0
            (Map.singleton (Identifier "TruthIntro") truthT)
    otherTruthDecl =
        Core.DataDecl
            Core.Prop
            0
            (Map.singleton (Identifier "OtherIntro") otherTruthT)
    natDecl =
        Core.DataDecl
            Core.typeSort
            0
            ( Map.fromList
                [ (Identifier "Zero", natT)
                , (Identifier "Succ", Core.Pi Explicit natT natT)
                ]
            )
    notType = Core.Pi Explicit boolT boolT
    notBody =
        Core.Lambda Explicit boolT
            $ Core.Case
                (Core.Bound 0)
                (Core.Lambda Explicit boolT boolT)
                [ Core.ConstructorAlt (Core.ConstructorRef (Identifier "Bool") (Identifier "False")) 0 trueC
                , Core.ConstructorAlt (Core.ConstructorRef (Identifier "Bool") (Identifier "True")) 0 falseC
                ]
    negType = Core.Pi Explicit truthFunT (Core.Pi Explicit truthT boolT)
    negBody =
        Core.Lambda Explicit truthFunT
            $ Core.Lambda Explicit truthT
            $ app1 (defRef "not") (app1 (Core.Bound 1) (Core.Bound 0))
    negNatType = Core.Pi Explicit natFunT (Core.Pi Explicit natT boolT)
    negNatBody =
        Core.Lambda Explicit natFunT
            $ Core.Lambda Explicit natT
            $ app1 (defRef "not") (app1 (Core.Bound 1) (Core.Bound 0))
    otherBoolType = Core.Pi Explicit boolT boolT
    otherBoolBody =
        Core.Lambda Explicit boolT
            $ Core.Case
                (Core.Bound 0)
                (Core.Lambda Explicit boolT boolT)
                [ Core.ConstructorAlt (Core.ConstructorRef (Identifier "Bool") (Identifier "False")) 0 falseC
                , Core.ConstructorAlt (Core.ConstructorRef (Identifier "Bool") (Identifier "True")) 0 trueC
                ]
    coreEnv =
        Core.emptyGlobalEnv
            { Core.globalDataDeclarations =
                Map.fromList
                    [ (Identifier "Bool", boolDecl)
                    , (Identifier "Truth", truthDecl)
                    , (Identifier "OtherTruth", otherTruthDecl)
                    , (Identifier "Nat", natDecl)
                    ]
            , Core.globalDataConstructorOrder =
                Map.fromList
                    [ (Identifier "Bool", [Identifier "False", Identifier "True"])
                    , (Identifier "Truth", [Identifier "TruthIntro"])
                    , (Identifier "OtherTruth", [Identifier "OtherIntro"])
                    , (Identifier "Nat", [Identifier "Zero", Identifier "Succ"])
                    ]
            , Core.globalTypes =
                Map.fromList
                    [ (Identifier "not", notType)
                    , (Identifier "neg", negType)
                    , (Identifier "negNat", negNatType)
                    , (Identifier "otherBool", otherBoolType)
                    ]
            , Core.globalDefinitions =
                Map.fromList
                    [ (Identifier "not", notBody)
                    , (Identifier "neg", negBody)
                    , (Identifier "negNat", negNatBody)
                    , (Identifier "otherBool", otherBoolBody)
                    ]
            }

-- | surface accepted probes for unfolded case expressions matching on functions applied to proofs.
unfoldedCaseAcceptedProbes :: [(String, Text)]
unfoldedCaseAcceptedProbes =
    [ ( "unfolded neg g h equals not (g k)"
      , Text.unlines
            [ "neg :: (Truth -> Bool) -> Truth -> Bool"
            , "neg g t = not (g t)"
            , ""
            , "q :: (g :: Truth -> Bool) -> (h k :: Truth) -> Id Bool (neg g h) (not (g k))"
            , "q g h k = Refl Bool (neg g h)"
            ]
      )
    , ( "control: not (g h) equals not (g k)"
      , "q :: (g :: Truth -> Bool) -> (h k :: Truth) -> Id Bool (not (g h)) (not (g k))\nq g h k = Refl Bool (not (g h))\n"
      )
    , ( "unfolded neg g h equals not (g TruthIntro)"
      , Text.unlines
            [ "neg :: (Truth -> Bool) -> Truth -> Bool"
            , "neg g t = not (g t)"
            , ""
            , "q :: (g :: Truth -> Bool) -> (h :: Truth) -> Id Bool (neg g h) (not (g TruthIntro))"
            , "q g h = Refl Bool (neg g h)"
            ]
      )
    , ( "unfolded neg under lambda binder equals not (g k)"
      , Text.unlines
            [ "neg :: (Truth -> Bool) -> Truth -> Bool"
            , "neg g t = not (g t)"
            , ""
            , "q :: Id ((g :: Truth -> Bool) -> Truth -> Truth -> Bool) (\\g h k -> neg g h) (\\g h k -> not (g k))"
            , "q = Refl ((g :: Truth -> Bool) -> Truth -> Truth -> Bool) (\\g h k -> neg g h)"
            ]
      )
    ]

-- | surface refused controls that must fail conversion with Type mismatch.
unfoldedCaseRefusedProbes :: [(String, Text, Text)]
unfoldedCaseRefusedProbes =
    [ ( "different functions g and g' stay refused"
      , Text.unlines
            [ "neg :: (Truth -> Bool) -> Truth -> Bool"
            , "neg g t = not (g t)"
            , ""
            , "bad :: (g g2 :: Truth -> Bool) -> (h :: Truth) -> Id Bool (neg g h) (not (g2 h))"
            , "bad g g2 h = Refl Bool (neg g h)"
            ]
      , "Type mismatch"
      )
    , ( "proofs of two different propositions stay refused"
      , Text.unlines
            [ "data OtherTruth :: Prop where"
            , "    OtherIntro :: OtherTruth"
            , ""
            , "negPoly :: (f :: (p :: Prop) -> p -> Bool) -> (p :: Prop) -> p -> Bool"
            , "negPoly f p t = not (f p t)"
            , ""
            , "bad :: (f :: (p :: Prop) -> p -> Bool) -> (h :: Truth) -> (k :: OtherTruth) -> Id Bool (negPoly f Truth h) (not (f OtherTruth k))"
            , "bad f h k = Refl Bool (negPoly f Truth h)"
            ]
      , "Type mismatch"
      )
    , ( "data arguments in place of proofs stay refused"
      , Text.unlines
            [ "negNat :: (Nat -> Bool) -> Nat -> Bool"
            , "negNat g x = not (g x)"
            , ""
            , "bad :: (g :: Nat -> Bool) -> (x y :: Nat) -> Id Bool (negNat g x) (not (g y))"
            , "bad g x y = Refl Bool (negNat g x)"
            ]
      , "Type mismatch"
      )
    , ( "branches in another order with other results stay refused"
      , Text.unlines
            [ "neg :: (Truth -> Bool) -> Truth -> Bool"
            , "neg g t = not (g t)"
            , ""
            , "otherBool :: Bool -> Bool"
            , "otherBool False = False"
            , "otherBool True = True"
            , ""
            , "bad :: (g :: Truth -> Bool) -> (h k :: Truth) -> Id Bool (neg g h) (otherBool (g k))"
            , "bad g h k = Refl Bool (neg g h)"
            ]
      , "Type mismatch"
      )
    , ( "branches in another order with swapped clauses stay refused"
      , Text.unlines
            [ "neg :: (Truth -> Bool) -> Truth -> Bool"
            , "neg g t = not (g t)"
            , ""
            , "swapNot :: Bool -> Bool"
            , "swapNot False = True"
            , "swapNot True = False"
            , ""
            , "bad :: (g :: Truth -> Bool) -> (h k :: Truth) -> Id Bool (neg g h) (swapNot (g k))"
            , "bad g h k = Refl Bool (neg g h)"
            ]
      , "Type mismatch"
      )
    ]

{- | surface probes for proof equalities accepted by the core: same-name
constructors, accessibility equations, propositional extensionality, quotient
soundness and induction, byRun, and stuck matches.
-}
proofFormAcceptedProbes :: [(String, Text)]
proofFormAcceptedProbes =
    [ ( "same-name proposition constructor in J contraction"
      , Text.unlines
            [ "data SameP :: Prop where"
            , "    SameP :: SameP"
            , ""
            , "sameNameJ :: (x :: SameP) -> (eq :: Id SameP x SameP) -> Id Nat (J SameP x (\\_ _ -> Nat) Zero SameP eq) Zero"
            , "sameNameJ x eq = Refl Nat Zero"
            ]
      )
    , ( "Acc.fixEq in J contraction"
      , Text.unlines
            [ "data EmptyRel (x :: Nat) (y :: Nat) :: Prop where {}"
            , ""
            , "noRel :: (y :: Nat) -> EmptyRel y Zero -> Acc Nat EmptyRel y"
            , "noRel y h = case h of {}"
            , ""
            , "zeroAcc :: Acc Nat EmptyRel Zero"
            , "zeroAcc = AccIntro {Nat} {EmptyRel} Zero noRel"
            , ""
            , "stepFn :: (x :: Nat) -> ((y :: Nat) -> EmptyRel y x -> Nat) -> Nat"
            , "stepFn _ _ = Zero"
            , ""
            , "fixEqJ :: (p :: Id Nat (Acc.fix Nat EmptyRel (\\_ -> Nat) stepFn Zero zeroAcc) (stepFn Zero (\\y ry -> Acc.fix Nat EmptyRel (\\_ -> Nat) stepFn y (noRel y ry)))) -> (eq :: Id (Id Nat (Acc.fix Nat EmptyRel (\\_ -> Nat) stepFn Zero zeroAcc) (stepFn Zero (\\y ry -> Acc.fix Nat EmptyRel (\\_ -> Nat) stepFn y (noRel y ry)))) (Acc.fixEq Nat EmptyRel (\\_ -> Nat) stepFn Zero zeroAcc noRel) p) -> Id Nat (J (Id Nat (Acc.fix Nat EmptyRel (\\_ -> Nat) stepFn Zero zeroAcc) (stepFn Zero (\\y ry -> Acc.fix Nat EmptyRel (\\_ -> Nat) stepFn y (noRel y ry)))) (Acc.fixEq Nat EmptyRel (\\_ -> Nat) stepFn Zero zeroAcc noRel) (\\_ _ -> Nat) Zero p eq) Zero"
            , "fixEqJ p eq = Refl Nat Zero"
            ]
      )
    , ( "propext in J contraction"
      , Text.unlines
            [ "propextJ :: (p :: Id Prop Truth Truth) -> (eq :: Id (Id Prop Truth Truth) (propext (\\x -> x) (\\x -> x)) p) -> Id Nat (J (Id Prop Truth Truth) (propext (\\x -> x) (\\x -> x)) (\\_ _ -> Nat) Zero p eq) Zero"
            , "propextJ p eq = Refl Nat Zero"
            ]
      )
    , ( "Quot.sound in J contraction"
      , Text.unlines
            [ "quotSoundJ :: (p :: Id (Quot Nat (\\x y -> Id Nat x y)) (Quot.mk Nat (\\x y -> Id Nat x y) Zero) (Quot.mk Nat (\\x y -> Id Nat x y) Zero)) -> (eq :: Id (Id (Quot Nat (\\x y -> Id Nat x y)) (Quot.mk Nat (\\x y -> Id Nat x y) Zero) (Quot.mk Nat (\\x y -> Id Nat x y) Zero)) (Quot.sound Nat (\\x y -> Id Nat x y) Zero Zero (Refl Nat Zero)) p) -> Id Nat (J (Id (Quot Nat (\\x y -> Id Nat x y)) (Quot.mk Nat (\\x y -> Id Nat x y) Zero) (Quot.mk Nat (\\x y -> Id Nat x y) Zero)) (Quot.sound Nat (\\x y -> Id Nat x y) Zero Zero (Refl Nat Zero)) (\\_ _ -> Nat) Zero p eq) Zero"
            , "quotSoundJ p eq = Refl Nat Zero"
            ]
      )
    , ( "Quot.ind in J contraction"
      , Text.unlines
            [ "data EqRel (x :: Nat) (y :: Nat) :: Prop where"
            , "    MkEqRel :: Id Nat x y -> EqRel x y"
            , ""
            , "quotIndJ :: (q :: Quot Nat EqRel) -> (p :: Truth) -> (eq :: Id Truth (Quot.ind Nat EqRel (\\_ -> Truth) (\\_ -> TruthIntro) q) p) -> Id Nat (J Truth (Quot.ind Nat EqRel (\\_ -> Truth) (\\_ -> TruthIntro) q) (\\_ _ -> Nat) Zero p eq) Zero"
            , "quotIndJ q p eq = Refl Nat Zero"
            ]
      )
    , ( "byRun equals Refl at Id Bool True True"
      , Text.unlines
            [ "byRunVsRefl :: Id (Id Bool True True) (byRun True) (Refl Bool True)"
            , "byRunVsRefl = Refl (Id Bool True True) (Refl Bool True)"
            ]
      )
    , ( "stuck case returning a proposition equals another proof of it"
      , Text.unlines
            [ "casePropEq :: (b :: Bool) -> (p q :: Truth) -> Id Truth (case b of { True -> p; False -> q }) p"
            , "casePropEq b p q = Refl Truth p"
            ]
      )
    , ( "stuck case with written proposition motive inside function argument"
      , Text.unlines
            [ "caseMotiveArg :: (f :: Truth -> Nat) -> (b :: Bool) -> (p q :: Truth) -> Id Nat (f (case b as _ return Truth of { True -> p; False -> q })) (f p)"
            , "caseMotiveArg f b p q = Refl Nat (f p)"
            ]
      )
    , ( "stuck case without motive inside function argument taking a proposition"
      , Text.unlines
            [ "casePlainArg :: (f :: Truth -> Nat) -> (b :: Bool) -> (p q :: Truth) -> Id Nat (f (case b of { True -> p; False -> q })) (f p)"
            , "casePlainArg f b p q = Refl Nat (f p)"
            ]
      )
    , ( "same-name indexed family true control (m6_family_true)"
      , Text.unlines
            [ "data T :: Nat -> Prop where"
            , "    T :: (n :: Nat) -> T Zero"
            , ""
            , "f :: (t :: Prop -> Type) -> t (T Zero) -> t (T Zero)"
            , "f t x = x"
            , ""
            , "g :: (t :: T Zero -> Type) -> (x y :: T Zero) -> t x -> t y"
            , "g t x y z = z"
            ]
      )
    , ( "same-name indexed proofs equal at known type T Zero"
      , Text.unlines
            [ "data T :: Nat -> Prop where"
            , "    T :: (n :: Nat) -> T Zero"
            , ""
            , "sameProof :: Id (T Zero) (T Zero) (T (Succ Zero))"
            , "sameProof = Refl (T Zero) (T Zero)"
            , ""
            , "sameProofBare :: Id (T Zero) (T Zero) (T (Succ Zero))"
            , "sameProofBare = Refl"
            , ""
            , "sameProofVar :: (x :: T Zero) -> Id (T Zero) x (T Zero)"
            , "sameProofVar x = Refl (T Zero) x"
            , ""
            , "sameProofApp :: (t :: T Zero -> Type) -> t (T Zero) -> t (T (Succ Zero))"
            , "sameProofApp t z = z"
            ]
      )
    ]

{- | controls that must stay refused: different propositions, same-name data,
dependent match mismatch, polymorphic data, and unsolved metavariables.
-}
proofFormRefusedProbes :: [(String, Text, Text)]
proofFormRefusedProbes =
    [ ( "two different same-name propositions stay distinct"
      , Text.unlines
            [ "data SameP :: Prop where"
            , "    SameP :: SameP"
            , ""
            , "data SameQ :: Prop where"
            , "    SameQ :: SameQ"
            , ""
            , "bad :: Id Prop SameP SameQ"
            , "bad = Refl Prop SameP"
            ]
      , "Type mismatch"
      )
    , ( "same-name data constructor does not become proof-irrelevant"
      , Text.unlines
            [ "data SameBox :: Type where"
            , "    SameBox :: SameBox"
            , ""
            , "bad :: (x :: SameBox) -> Id SameBox x SameBox"
            , "bad x = Refl SameBox x"
            ]
      , "Type mismatch"
      )
    , ( "bare Refl refuses distinct values of a same-name data type"
      , Text.unlines
            [ "data SameBox :: Type where"
            , "    SameBox :: SameBox"
            , ""
            , "bad :: (x :: SameBox) -> Id SameBox x SameBox"
            , "bad x = Refl"
            ]
      , "Type mismatch"
      )
    , ( "bare Refl refuses distinct values of a type variable"
      , Text.unlines
            [ "bad :: (a :: Type) -> (x y :: a) -> Id a x y"
            , "bad a x y = Refl"
            ]
      , "Type mismatch"
      )
    , ( "bare Refl refuses distinct types in domain Type"
      , Text.unlines
            [ "bad :: Id Type Nat Bool"
            , "bad = Refl"
            ]
      , "Type mismatch"
      )
    , ( "bare Refl refuses distinct same-name types in domain Prop"
      , Text.unlines
            [ "data T :: Nat -> Prop where"
            , "    T :: (n :: Nat) -> T Zero"
            , ""
            , "bad :: Id Prop (T Zero) (T (Succ Zero))"
            , "bad = Refl"
            ]
      , "Type mismatch"
      )
    , ( "stuck case returning data stays distinct"
      , Text.unlines
            [ "bad :: (b :: Bool) -> Id Bool (case b of { True -> True; False -> False }) True"
            , "bad b = Refl Bool True"
            ]
      , "Type mismatch"
      )
    , ( "polymorphic type variable does not equate elements"
      , Text.unlines
            [ "bad :: (a :: Type) -> (x y :: a) -> Id a x y"
            , "bad a x y = Refl a x"
            ]
      , "Type mismatch"
      )
    , ( "unsolved metavariables in J do not equate False and True"
      , Text.unlines
            [ "bad :: Id Bool False True"
            , "bad = J _ False (\\_ _ -> Id Bool False _) (Refl Bool False) True _"
            ]
      , "Type mismatch"
      )
    , ( "dependent match over a proposition family does not match one branch's type"
      , Text.unlines
            [ "data DepP :: Bool -> Prop where"
            , "    DepT :: DepP True"
            , "    DepF :: DepP False"
            , ""
            , "bad :: (b :: Bool) -> Id (DepP True) (case b as x return DepP x of { True -> DepT; False -> DepF }) DepT"
            , "bad b = Refl (DepP True) DepT"
            ]
      , "Type mismatch"
      )
    , ( "same-name indexed proposition types stay distinct directly (m2_direct)"
      , Text.unlines
            [ "data T :: Nat -> Prop where"
            , "    T :: (n :: Nat) -> T Zero"
            , ""
            , "castT :: T Zero -> T (Succ Zero)"
            , "castT x = x"
            ]
      , "Type mismatch"
      )
    , ( "same-name indexed proposition types stay distinct as family arguments (m3_family)"
      , Text.unlines
            [ "data T :: Nat -> Prop where"
            , "    T :: (n :: Nat) -> T Zero"
            , ""
            , "f :: (t :: Prop -> Type) -> t (T Zero) -> t (T (Succ Zero))"
            , "f t x = x"
            ]
      , "Type mismatch"
      )
    , ( "same-name indexed proposition types stay distinct in Id Prop (m4_id)"
      , Text.unlines
            [ "data T :: Nat -> Prop where"
            , "    T :: (n :: Nat) -> T Zero"
            , ""
            , "same :: Id Prop (T Zero) (T (Succ Zero))"
            , "same = Refl Prop (T Zero)"
            ]
      , "Type mismatch"
      )
    , ( "same-name indexed proposition types stay distinct in arrow under Id Prop (m5_id_arrow)"
      , Text.unlines
            [ "data T :: Nat -> Prop where"
            , "    T :: (n :: Nat) -> T Zero"
            , ""
            , "same :: Id Prop (T Zero -> T Zero) (T Zero -> T (Succ Zero))"
            , "same = Refl Prop (T Zero -> T Zero)"
            ]
      , "Type mismatch"
      )
    , ( "distinct-name indexed proposition types stay distinct directly (control)"
      , Text.unlines
            [ "data T :: Nat -> Prop where"
            , "    MkT :: (n :: Nat) -> T Zero"
            , ""
            , "castT :: T Zero -> T (Succ Zero)"
            , "castT x = x"
            ]
      , "Type mismatch"
      )
    , ( "distinct-name indexed proposition types stay distinct as family arguments (control)"
      , Text.unlines
            [ "data T :: Nat -> Prop where"
            , "    MkT :: (n :: Nat) -> T Zero"
            , ""
            , "f :: (t :: Prop -> Type) -> t (T Zero) -> t (T (Succ Zero))"
            , "f t x = x"
            ]
      , "Type mismatch"
      )
    , ( "distinct-name indexed proposition types stay distinct in Id Prop (control)"
      , Text.unlines
            [ "data T :: Nat -> Prop where"
            , "    MkT :: (n :: Nat) -> T Zero"
            , ""
            , "same :: Id Prop (T Zero) (T (Succ Zero))"
            , "same = Refl Prop (T Zero)"
            ]
      , "Type mismatch"
      )
    , ( "distinct-name indexed proposition types stay distinct in arrow under Id Prop (control)"
      , Text.unlines
            [ "data T :: Nat -> Prop where"
            , "    MkT :: (n :: Nat) -> T Zero"
            , ""
            , "same :: Id Prop (T Zero -> T Zero) (T Zero -> T (Succ Zero))"
            , "same = Refl Prop (T Zero -> T Zero)"
            ]
      , "Type mismatch"
      )
    ]
