{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-24
-- modified: 2026-12-25

{- | recursion as the elaborator accepts it: an argument gets smaller only when the recursor of a
datatype says so. the refused programs recurse on a value whose type is a variable, or on a field
whose declared type is a parameter, and an equation between types then gives a loop. the accepted
ones are the recursions that such a rule must keep.
-}
module TerminationTests (testTermination) where

import AST (CaseBranch (..), Expression (..), GuardedRhs (..), Identifier (..), Pattern (..), Statement (..), Visibility (..))
import Data.Text (Text)
import qualified Data.Text as Text
import ProbeSupport (assertProbes, checkText)
import Support (assert)
import TypeChecker (Context)
import TypeChecker.Termination (checkMutualTerminationElab, checkTerminationElab)
import TypeChecker.Types (emptyContext, runElab)

-- | run every probe against a context that already has the prelude.
testTermination :: Context -> IO ()
testTermination preludeContext = do
    base <- checkText "termination preamble" preludeContext preamble
    assertProbes base acceptedProbes (unsizedProbes ++ hiddenProbes ++ groupProbes ++ messageProbes)
    testAnalysisAlone base

{- | the analysis on expressions built by hand, some of them ill typed or with names that shadow.
the elaborator never hands these over, so each one shows that a guard holds without the others.
-}
testAnalysisAlone :: Context -> IO ()
testAnalysisAlone context = do
    accepted "a call on the matched predecessor" (overNat (call "k"))
    refusedAlone "a lambda that shadows the predecessor" (overNat (Application Explicit (Lambda Explicit k (Just nat) (call "k")) (Variable (Identifier "whole"))))
    refusedAlone "a let that shadows the predecessor" (overNat (Let k (Just nat) (Variable (Identifier "whole")) (call "k")))
    refusedAlone "a nested pattern that shadows the predecessor" (overNat (Case (Variable (Identifier "whole")) Nothing [branch (PatCon (Identifier "Succ") [PatVar k]) [] (Variable k), branch (PatVar k) [] (call "k")]))
    refusedAlone "a call in the type of a lambda" (overNat (Lambda Explicit (Identifier "x") (Just (call "whole")) zero))
    refusedAlone "a call in the type of a let" (overNat (Let (Identifier "x") (Just (call "whole")) zero zero))
    refusedAlone "a call in a motive" (overNat (Case zero (Just (Identifier "x", call "whole")) []))
    refusedAlone "a call in a local definition" (matching (Identifier "Succ") [Definition False (Identifier "local") Nothing (call "whole")] zero)
    refusedAlone "a call in a product" (overNat (Pi Explicit (Identifier "x") nat (call "whole")))
    refusedAlone "a call under an annotation" (overNat (Annotation zero (call "whole")))
    assert (isLoop (checkTerminationElab context f (Pi Implicit k nat (function nat nat)) (overNat (call "k")))) "a lambda that does not agree with the declared type has no size"
    assert (isLoop (checkTerminationElab context f (function (Variable (Identifier "Unary")) nat) (matching (Identifier "MkUnary") [] (call "k")))) "a field of an older datatype is not a recursive field"
    assert (isLoop (checkMutualTerminationElab context [(False, f, function nat nat, overNat (callOf "g" "k")), (False, Identifier "g", function (Variable (Identifier "Unit")) nat, Lambda Explicit k Nothing (call "k"))])) "sizes of two groups do not compare"
  where
    f = Identifier "f"
    k = Identifier "k"
    nat = Variable (Identifier "Nat")
    zero = Variable (Identifier "Zero")
    function = Pi Explicit (Identifier "_")
    call = callOf "f"
    callOf name argument = Application Explicit (Variable (Identifier name)) (Variable (Identifier argument))
    branch pattern wheres body = CaseBranch pattern [GuardedRhs [] body] wheres
    matching constructor wheres body = Lambda Explicit (Identifier "whole") Nothing (Case (Variable (Identifier "whole")) Nothing [branch (PatCon constructor [PatVar k]) wheres body])
    overNat = matching (Identifier "Succ") []
    isLoop = either (const True) (const False) . runElab emptyContext
    accepted label definition = assert (not (isLoop (checkTerminationElab context f (function nat nat) definition))) label
    refusedAlone label definition = assert (isLoop (checkTerminationElab context f (function nat nat) definition)) label

-- | two equal propositions whose proofs have different depth, and a proposition with a function field.
preamble :: Text
preamble =
    Text.unlines
        [ "plus :: Nat -> Nat -> Nat"
        , "plus Zero n = n"
        , "plus (Succ m) n = Succ (plus m n)"
        , ""
        , "data Falsum :: Prop where {}"
        , ""
        , "data Truth :: Prop where"
        , "    TruthIntro :: Truth"
        , ""
        , "data Wrap :: Prop where"
        , "    MkWrap :: Truth -> Wrap"
        , ""
        , "same :: Id Prop Wrap Truth"
        , "same = propext (\\_ -> TruthIntro) (\\t -> MkWrap t)"
        , ""
        , "data Box :: Prop where"
        , "    MkBox :: (Falsum -> Box) -> Box"
        , ""
        , "boxed :: Box"
        , "boxed = MkBox (\\(v :: Falsum) -> case v of {})"
        , ""
        , "sameBox :: Id Prop Box (Falsum -> Box)"
        , "sameBox = propext (\\_ -> \\(v :: Falsum) -> case v of {}) (\\_ -> boxed)"
        , ""
        , "data Single (p :: Prop) :: Prop where"
        , "    MkSingle :: p -> Single p"
        , ""
        , "sameSingle :: Id Prop (Single Truth) Truth"
        , "sameSingle = propext (\\_ -> TruthIntro) (\\t -> MkSingle t)"
        , ""
        , "data Ev :: Nat -> Prop where"
        , "    EvZero :: Ev Zero"
        , "    EvNext :: (m :: Nat) -> Ev m -> Ev (Succ m)"
        , ""
        , "data Tree :: Type where"
        , "    Leaf :: Tree"
        , "    Branch :: (Nat -> Tree) -> Tree"
        , ""
        , "data Unary :: Type where"
        , "    MkUnary :: Unit -> Unary"
        , ""
        , "data Forest :: Type where"
        , "    Empty :: Forest"
        , "    Grow :: Rose -> Forest -> Forest"
        , ""
        , "data Rose :: Type where"
        , "    MkRose :: Forest -> Rose"
        , ""
        ]

-- | recursions that the rule must keep, each with a call that some recursor justifies.
acceptedProbes :: [(String, Text)]
acceptedProbes =
    [ ("recursion on the proof of an indexed family", "again :: (n :: Nat) -> Ev n -> Ev n\nagain n EvZero = EvZero\nagain n (EvNext m y) = EvNext m (again m y)\n")
    , ("recursion two constructors deep", "half2 :: Nat -> Nat\nhalf2 (Succ (Succ k)) = Succ (half2 k)\nhalf2 _ = Zero\n")
    , ("recursion on a list whose elements have a variable type", "lengthOf :: {a :: Type} -> List a -> Nat\nlengthOf [] = Zero\nlengthOf (x : xs) = Succ (lengthOf xs)\n")
    , ("an equation between data that refines an index", "recast :: (n m :: Nat) -> Id Nat n m -> Ev n -> Nat -> Ev m\nrecast n m Refl y Zero = y\nrecast n m Refl y (Succ k) = recast n n (Refl Nat n) y k\n")
    , ("members of a mutual group of datatypes", "sizeForest :: Forest -> Nat\nsizeRose :: Rose -> Nat\nsizeForest Empty = Zero\nsizeForest (Grow tree rest) = plus (sizeRose tree) (sizeForest rest)\nsizeRose (MkRose trees) = Succ (sizeForest trees)\n")
    , ("one function over a pattern that crosses a mutual group", "deepForest :: Forest -> Nat\ndeepForest Empty = Zero\ndeepForest (Grow (MkRose trees) rest) = plus (deepForest trees) (deepForest rest)\n")
    , ("a type that unfolds to a datatype", "Count :: Type\nCount = Nat\n\ndown :: Count -> Nat\ndown Zero = Zero\ndown (Succ k) = down k\n")
    , ("a parameter of the datatype that changes in the call", "swapping :: (a b :: Type) -> List a -> List b -> Nat\nswapping a b [] ys = Zero\nswapping a b (x : xs) ys = Succ (swapping a a xs [])\n")
    , ("an argument of a variable type that is only carried along", "carry :: (a :: Type) -> a -> Nat -> a\ncarry a x Zero = x\ncarry a x (Succ k) = carry a x k\n")
    , ("a lexicographic order of two numbers", "ackermann :: Nat -> Nat -> Nat\nackermann Zero n = Succ n\nackermann (Succ m) Zero = ackermann m (Succ Zero)\nackermann (Succ m) (Succ n) = ackermann m (ackermann (Succ m) n)\n")
    , ("an integer above a literal", "countDown :: Int -> Int\ncountDown n = if n <= 0 then 0 else countDown (n - 1)\n")
    , ("a constructor rebuilt from its fields beside a decrease", "rebuilt :: Nat -> List Nat -> Nat\nrebuilt Zero ys = Zero\nrebuilt (Succ k) [] = rebuilt k []\nrebuilt (Succ k) (y : ys) = rebuilt (Succ k) ys\n")
    , ("a rebuilt constructor beside a smaller tree", "refilled :: Nat -> Forest -> Nat -> Nat\nrefilled Zero t w = Zero\nrefilled (Succ k) Empty w = refilled k (Grow (MkRose Empty) Empty) w\nrefilled (Succ k) (Grow r rest) w = refilled (Succ k) rest w\n")
    , ("a partial application whose given argument is smaller", "applied :: Nat -> Nat -> Nat\napplied Zero n = n\napplied (Succ k) n = applyTo (applied k) n\n  where\n    applyTo :: (Nat -> Nat) -> Nat -> Nat\n    applyTo f x = f x\n")
    , ("the methods of a recursive instance", "class Measured (a :: Type) where\n    measured :: a -> Nat\n\ninstance Measured Tree where\n    measured Leaf = Zero\n    measured (Branch f) = Succ (measured (f Zero))\n")
    ]

-- | recursion on a value whose declared type is a variable, or on a field declared with a parameter.
unsizedProbes :: [(String, Text, Text)]
unsizedProbes =
    [ refused "a value of a variable proposition" "descend :: (p :: Prop) -> Id Prop Wrap p -> p -> Falsum\ndescend p Refl (MkWrap t) = descend Truth same t\n"
    , refused "the same with an explicit match" "descend :: (p :: Prop) -> Id Prop Wrap p -> p -> Falsum\ndescend p e x = case e of { Refl -> case x of { MkWrap t -> descend Truth same t } }\n"
    , refused "a function field handed over whole" "descend :: (p :: Prop) -> Id Prop Box p -> p -> Falsum\ndescend p Refl (MkBox f) = descend (Falsum -> Box) sameBox f\n"
    , refused "a field declared with the parameter" "descend :: (p :: Prop) -> Id Prop (Single Truth) p -> Single p -> Falsum\ndescend p Refl (MkSingle y) = descend Truth sameSingle y\n"
    , refused "a parameter instantiated by the datatype itself" "descend :: (p :: Prop) -> Id Prop (Single Truth) p -> Single (Single p) -> Falsum\ndescend p Refl (MkSingle y) = descend Truth sameSingle y\n"
    , refused "an equation carried by an indexed family" "data Is :: Prop -> Type where\n    IsWrap :: Is Wrap\n\nisTruth :: Is Truth\nisTruth = J Prop Wrap (\\p _ -> Is p) IsWrap Truth same\n\ndescend :: (p :: Prop) -> Is p -> p -> Falsum\ndescend p IsWrap (MkWrap t) = descend Truth isTruth t\n"
    , refused "an equation taken as a hypothesis" "descend :: Id Prop Wrap Truth -> (p :: Prop) -> Id Prop Wrap p -> p -> Falsum\ndescend eq p Refl (MkWrap t) = descend eq Truth eq t\n"
    , refused "an equation between types of data" "descend :: Id Type Unary Unit -> (a :: Type) -> Id Type Unary a -> a -> Void\ndescend eq a Refl (MkUnary u) = descend eq Unit eq u\n"
    , refused "a recursive field of a family behind a variable" "sameEv :: (m :: Nat) -> Ev m -> Id Prop (Ev (Succ m)) (Ev m)\nsameEv m y = propext {Ev (Succ m)} {Ev m} (\\_ -> y) (\\_ -> EvNext m y)\n\ncollapse :: (n :: Nat) -> (p :: Prop) -> Id Prop (Ev n) p -> p -> Id Nat n Zero\ncollapse n p e x = case e of { Refl -> case x of { EvZero -> Refl Nat Zero; EvNext m y -> collapse (Succ m) (Ev m) (sameEv m y) y } }\n"
    , refused "a boolean result" "forever :: (p :: Prop) -> Id Prop Wrap p -> p -> Bool\nforever p Refl (MkWrap t) = forever Truth same t\n"
    , refused "a variable applied to an index" "descend :: (f :: Nat -> Prop) -> Id Prop Wrap (f Zero) -> f Zero -> Falsum\ndescend f e x = case (J Prop (f Zero) (\\p _ -> p) x Wrap (symmetry e)) of { MkWrap t -> descend (\\_ -> Truth) same t }\n"
    , refused "an element of a list" "descend :: (a :: Type) -> Id Type (List Unit) a -> Id Type (List Unit) Unit -> List a -> Nat\ndescend a Refl eq [] = Zero\ndescend a Refl eq (y : ys) = descend Unit eq eq y\n"
    , refused "a proof of accessibility behind a variable" "descend :: (r :: Nat -> Nat -> Prop) -> (n m :: Nat) -> Id Prop (Acc Nat r n) (Acc Nat r m) -> r m n -> (p :: Prop) -> Id Prop (Acc Nat r n) p -> p -> Nat\ndescend r n m eq l p e x = case e of { Refl -> case x of { AccIntro _ h -> descend r n m eq l (Acc Nat r m) eq (h m l) } }\n"
    ]

-- | the same recursion behind a local function, a definition, an instance or a rebuilt value.
hiddenProbes :: [(String, Text, Text)]
hiddenProbes =
    [ refused "a local function" "con :: Box -> Falsum\ncon x = go Box (Refl Prop Box) x\n  where\n    go :: (p :: Prop) -> Id Prop p Box -> p -> Falsum\n    go p Refl (MkBox f) = go (Falsum -> Box) (symmetry sameBox) f\n"
    , refused "the field moved by the eliminator" "con :: Box -> Falsum\ncon (MkBox f) = con (J Prop (Falsum -> Box) (\\p _ -> p) f Box (symmetry sameBox))\n"
    , refused "the moved field behind a name" "con :: Box -> Falsum\ncon (MkBox f) = let g :: Box = J Prop (Falsum -> Box) (\\p _ -> p) f Box (symmetry sameBox) in con g\n"
    , refused "a definition that returns its argument" "Self :: Type -> Type\nSelf a = a\n\ndescend :: Id Type Unary Unit -> (a :: Type) -> Id Type Unary a -> Self a -> Void\ndescend eq a e x = case e of { Refl -> case x of { MkUnary u -> descend eq Unit eq u } }\n"
    , refused "a type computed by a match" "Pick :: Bool -> Type\nPick True = Unary\nPick False = Unit\n\ndescend :: (b :: Bool) -> Pick b -> Void\ndescend b x = case b of { True -> case x of { MkUnary u -> descend False u }; False -> descend True (MkUnary x) }\n"
    , refused "the method of an instance" "class Sinks (p :: Prop) where\n    sink :: (q :: Prop) -> Id Prop Wrap q -> q -> p\n\ninstance Sinks Falsum where\n    sink q Refl (MkWrap t) = sink Truth same t\n"
    , refused "a rebuilt constructor alone" "whole :: Nat -> Nat\nwhole Zero = Zero\nwhole (Succ k) = whole (Succ k)\n"
    , refused "a partial application without the smaller argument" "applied :: Nat -> Nat -> Nat\napplied n Zero = n\napplied n (Succ k) = later (applied n)\n  where\n    later :: (Nat -> Nat) -> Nat\n    later f = f (Succ k)\n"
    , refused "an integer that no guard bounds" "sinking :: Int -> Int\nsinking n = if n <= 0 then sinking (n - 1) else 0\n"
    , refused "a constructor rebuilt from another field" "refilled :: Nat -> Forest -> Nat -> Nat\nrefilled Zero t w = Zero\nrefilled (Succ k) Empty w = refilled k (Grow (MkRose Empty) Empty) w\nrefilled (Succ k) (Grow r rest) w = refilled (Succ w) rest w\n"
    , refused "a rebuilt constructor whose hidden recursive field may differ" "data Hiding :: Type where\n    Bottom :: Hiding\n    MkHiding :: {h :: Hiding} -> Hiding -> Hiding\n\nrefilled :: Hiding -> Forest -> Nat\nrefilled Bottom t = Zero\nrefilled (MkHiding x) Empty = refilled x (Grow (MkRose Empty) Empty)\nrefilled (MkHiding x) (Grow r rest) = refilled (MkHiding {Bottom} x) rest\n"
    , refused "a value of a type equal to the integers" "sinking :: (a :: Type) -> Id Type Int a -> a -> Nat\nsinking a Refl n = if n <= 0 then Zero else sinking Int (Refl Type Int) (n - 1)\n"
    ]

-- | mutual recursion in which only the types of one member hide the size.
groupProbes :: [(String, Text, Text)]
groupProbes =
    [ refused "a member with a variable type" "hop :: (p :: Prop) -> Id Prop Box p -> p -> Falsum\ncon :: Box -> Falsum\nhop p Refl x = con x\ncon (MkBox f) = hop (Falsum -> Box) sameBox f\n"
    , refused "a member with a variable type that matches first" "hop :: (p :: Prop) -> Id Prop Box p -> p -> Falsum\ncon :: Box -> Falsum\nhop p Refl (MkBox g) = con (MkBox g)\ncon (MkBox f) = hop (Falsum -> Box) sameBox f\n"
    , refused "a size of one datatype read as a size of another" "ofUnary :: Unary -> Nat -> Nat\nofNat :: Nat -> Unary -> Nat\nofUnary u Zero = Zero\nofUnary u (Succ k) = ofNat (Succ k) u\nofNat k u = ofUnary u k\n"
    ]

-- | the message names the argument by its position and says why it is not smaller.
messageProbes :: [(String, Text, Text)]
messageProbes =
    [ ("the type has no size", descendText, "argument 3, '_pat0', is not smaller: its declared type 'p' is neither a datatype nor Int")
    , ("the field has another type", "f :: List Nat -> Nat\nf [] = Zero\nf (x : xs) = f [x]\n", "argument 1")
    , ("the field is declared with a parameter", "data Pack (a :: Type) :: Type where\n    MkPack :: a -> Pack a\n\nf :: Pack Nat -> Nat -> Nat\nf (MkPack x) n = f (MkPack x) x\n", "argument 2, '_pat0', is not smaller: it comes from a field of 'MkPack' that is not declared with the datatype itself")
    , ("the argument is as large as the parameter", "f :: Nat -> Nat\nf n = f n\n", "argument 1, 'n', is not smaller: it can be as large as parameter 1 of the caller")
    , ("the argument is unrelated", "f :: Nat -> Nat\nf Zero = Zero\nf (Succ k) = f (plus k k)\n", "is not smaller: it is not a recursive field of a matched parameter")
    , ("no argument at all", "f :: Nat\nf = f\n", "is given no argument that could be smaller")
    ]
  where
    descendText = "descend :: (p :: Prop) -> Id Prop Wrap p -> p -> Falsum\ndescend p Refl (MkWrap t) = descend Truth same t\n"

-- | a probe that must be refused by the termination check.
refused :: String -> Text -> (String, Text, Text)
refused label source = (label, source, "Non-terminating")
