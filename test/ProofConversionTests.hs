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

import AST (AxiomConstant (..), CaseBranch (..), Expression (..), GuardedRhs (..), Identifier (..), Pattern (..), UniverseLevel (..), Visibility (..))
import qualified Control.Exception as Exception
import Core.Check (convertibleIn)
import qualified Core.Syntax as Core
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation (areConvertible, emptyEnvironment, normalize)
import Parser (parseExpression)
import Pretty (prettyExpression)
import ProbeSupport (assertProbesWithin, checkText)
import Support (assert, orFail)
import System.Timeout (timeout)
import TypeChecker (Context, synthesize)
import TypeChecker.RunEnvironment (resultEnvironment)

-- | run every probe under a time limit, against a context that has the prelude and the looping proof.
testProofConversion :: Context -> IO ()
testProofConversion preludeContext = do
    base <- checkText "proof conversion preamble" preludeContext preamble
    assertProbesWithin 10000000 base (loopingProbes ++ hiddenProbes ++ computingProbes ++ unfoldedCaseAcceptedProbes) (rejectedProbes ++ unfoldedCaseRefusedProbes)
    testJudgedSorts
    testDirectProofIrrelevance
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

-- | direct conversion checks for proof irrelevance across same and different propositions.
testDirectProofIrrelevance :: IO ()
testDirectProofIrrelevance = do
    assert (same (Variable (name "h")) (Variable (name "k"))) "two variables of one proposition are equal"
    assert (not (same (Variable (name "h")) (Variable (name "other")))) "variables of two different propositions stay distinct"
  where
    same = areConvertible declared emptyEnvironment
    name = Identifier
    declared identifier =
        lookup
            identifier
            [ (name "Truth", Universe PropLevel)
            , (name "OtherTruth", Universe PropLevel)
            , (name "h", Variable (name "Truth"))
            , (name "k", Variable (name "Truth"))
            , (name "other", Variable (name "OtherTruth"))
            ]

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
