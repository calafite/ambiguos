{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-25

{- | the core reads a match at an index that is not a variable, and one on an equation between built values.

such a match is written with matches that the eliminators can do, from equations between the indices. the
core checks the term that comes out, so the tests ask three things: nothing stays unread, the term
computes, and an error in the body of the match is found by the core without the elaborator.
-}
module CoreIndexEquationTests (testCoreIndexEquations) where

import AST (Expression, Identifier (..))
import Core.Gate (coreFailures, verifyCoreContext)
import Data.Either (isLeft)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text
import ProbeSupport (assertProbes, checkText)
import Support (assert)
import TypeChecker (Context (..))

-- | run the programs over a few families, then the errors that the core has to find alone.
testCoreIndexEquations :: Context -> IO ()
testCoreIndexEquations preludeContext = do
    base <- checkText "indexed families" preludeContext families
    assertProbes base (readPrograms ++ computedPrograms) refusedPrograms
    mapM_ (testRead base) (readPrograms ++ computedPrograms)
    mapM_ (testCoreAlone base) wrongBodies
    mapM_ (testUnread base) unreadPrograms

-- | vectors, bounded numbers, families over pairs, numbers and characters, and a family that fixes two indices.
families :: Text
families =
    Text.unlines
        [ "data Vec (a :: Type) :: Nat -> Type where"
        , "    VNil :: Vec a Zero"
        , "    VCons :: {n :: Nat} -> a -> Vec a n -> Vec a (Succ n)"
        , ""
        , "data Fin :: Nat -> Type where"
        , "    FZ :: {n :: Nat} -> Fin (Succ n)"
        , "    FS :: {n :: Nat} -> Fin n -> Fin (Succ n)"
        , ""
        , "data Sized :: Nat -> Type where"
        , "    MkSized :: (i :: Nat) -> Vec Nat i -> Sized i"
        , ""
        , "data At :: Pair Nat Nat -> Type where"
        , "    MkAt :: {i :: Nat} -> {j :: Nat} -> Fin i -> Fin j -> At (Pair i j)"
        , ""
        , "data Below :: Nat -> Nat -> Type where"
        , "    BelowZero :: {n :: Nat} -> Below Zero (Succ n)"
        , "    BelowNext :: {m n :: Nat} -> Below m n -> Below (Succ m) (Succ n)"
        , ""
        , "data Coded :: Int -> Type where"
        , "    CodeOne :: Coded 1"
        , "    CodeTwo :: Coded 2"
        , ""
        , "data Hidden :: Type where"
        , "    Hide :: {a b :: Nat} -> Hidden"
        , ""
        , "data Two :: Type where"
        , "    MkTwo :: Nat -> Nat -> Two"
        ]

-- | matches that need equations between indices, one for each way to solve one.
readPrograms :: [(String, Text)]
readPrograms =
    [ ("the tail of a vector", "vtail :: {a :: Type} -> {n :: Nat} -> Vec a (Succ n) -> Vec a n\nvtail (VCons _ xs) = xs\n")
    , ("no number is below zero", "absurdFin :: {a :: Type} -> Fin Zero -> a\nabsurdFin x = case x of {}\n")
    , ("no number is below zero, from two indices", "absurdBelow :: {n :: Nat} -> Below n Zero -> Void\nabsurdBelow x = case x of {}\n")
    , ("a number below one", "belowOne :: {n :: Nat} -> Below (Succ n) (Succ Zero) -> Void\nbelowOne (BelowNext x) = case x of {}\n")
    , ("the numbers before two next ones", "before :: {m n :: Nat} -> Below (Succ m) (Succ n) -> Below m n\nbefore (BelowNext x) = x\n")
    , ("the number below a bounded one", "below :: {n :: Nat} -> Fin (Succ n) -> Maybe (Fin n)\nbelow FZ = Nothing\nbelow (FS i) = Just i\n")
    , ("a hidden field that no index determines", "data Some :: Nat -> Type where\n    MkSome :: {k :: Nat} -> Fin k -> Some (Succ Zero)\n\nplace :: {n :: Nat} -> Fin n -> Nat\nplace FZ = Zero\nplace (FS i) = Succ (place i)\n\nplaceOf :: Some (Succ Zero) -> Nat\nplaceOf (MkSome i) = place i\n")
    , ("a default for the constructors that are left", "below :: {n :: Nat} -> Fin (Succ n) -> Maybe (Fin n)\nbelow x = case x of { FS i -> Just i; _ -> Nothing }\n")
    , ("an index that is a pair", "firstOf :: {i j :: Nat} -> At (Pair i j) -> Fin i\nfirstOf (MkAt x y) = x\n")
    , ("a constructor with a variable index", "open :: (n :: Nat) -> Sized (Succ n) -> Vec Nat (Succ n)\nopen n (MkSized i v) = v\n")
    , ("another argument with the same index", "both :: {n :: Nat} -> Vec Nat (Succ n) -> Fin n -> Pair (Vec Nat n) (Fin n)\nboth (VCons _ xs) i = Pair xs i\n")
    , ("a constructor is injective", "sameNumber :: (m n :: Nat) -> Id Nat (Succ m) (Succ n) -> Id Nat m n\nsameNumber m n h = case h of { Refl -> Refl Nat m }\n")
    , ("two constructors on each side", "sameTwice :: (m n :: Nat) -> Id Nat (Succ (Succ m)) (Succ (Succ n)) -> Id Nat m n\nsameTwice m n h = case h of { Refl -> Refl Nat m }\n")
    , ("the first of two fields", "samePair :: (m n :: Nat) -> Id Two (MkTwo m Zero) (MkTwo n Zero) -> Id Nat m n\nsamePair m n h = case h of { Refl -> Refl Nat m }\n")
    , ("both fields", "sameBoth :: (a b c d :: Nat) -> Id Two (MkTwo a b) (MkTwo c d) -> Id Two (MkTwo b a) (MkTwo d c)\nsameBoth a b c d h = case h of { Refl -> Refl Two (MkTwo b a) }\n")
    , ("two constructors are different", "noConfusion :: Id Bool True False -> Void\nnoConfusion h = case h of {}\n")
    , ("a difference in the second field", "noPair :: (m n :: Nat) -> Id Two (MkTwo m Zero) (MkTwo n (Succ n)) -> Void\nnoPair m n h = case h of {}\n")
    , ("a difference that follows from the first field", "noTwo :: (m :: Nat) -> Id Two (MkTwo m m) (MkTwo Zero (Succ Zero)) -> Void\nnoTwo m h = case h of {}\n")
    , ("two numbers are different", "noNumber :: Id Int 1 2 -> Void\nnoNumber h = case h of {}\n")
    , ("two characters are different", "noCharacter :: Id Char 'a' 'b' -> Void\nnoCharacter h = case h of {}\n")
    , ("hidden fields", "sameHidden :: (a b c d :: Nat) -> Id Hidden (Hide {a} {b}) (Hide {c} {d}) -> Id Two (MkTwo a b) (MkTwo c d)\nsameHidden a b c d h = case h of { Refl -> Refl Two (MkTwo a b) }\n")
    , ("a default that names the value", "renew :: {n :: Nat} -> Fin (Succ n) -> Fin (Succ n)\nrenew x = case x of { FS i -> FS i; other -> other }\n")
    , ("a variable on the left of a constant", "atZero :: (n :: Nat) -> Id Nat n Zero -> Vec Nat n -> Vec Nat Zero\natZero n h v = case h of { Refl -> v }\n")
    , ("a variable on the left of a constructor", "atNext :: (n m :: Nat) -> Id Nat n (Succ m) -> Vec Nat n -> Vec Nat (Succ m)\natNext n m h v = case h of { Refl -> v }\n")
    ]

-- | the same with an equation that both checkers have to compute, also for recursion under an equation.
computedPrograms :: [(String, Text)]
computedPrograms =
    [ ("the head of a vector", vhead <> "value :: Id Nat (vhead (VCons (Succ Zero) VNil)) (Succ Zero)\nvalue = Refl\n")
    , ("the second element", "vsecond :: {a :: Type} -> {n :: Nat} -> Vec a (Succ (Succ n)) -> a\nvsecond (VCons _ (VCons y _)) = y\n\nvalue :: Id Int (vsecond (VCons 1 (VCons 2 (VCons 3 VNil)))) 2\nvalue = Refl\n")
    , ("two vectors of one length", vzip <> "value :: Id (Vec (Pair Int Char) (Succ Zero)) (vzip (VCons 1 VNil) (VCons 'a' VNil)) (VCons (Pair 1 'a') VNil)\nvalue = Refl\n")
    , ("a result that is a type", "shape :: {n :: Nat} -> Vec Nat (Succ n) -> Type\nshape (VCons x _) = Fin x\n\nvalue :: shape (VCons (Succ Zero) VNil)\nvalue = FZ\n")
    , ("an element at a place", "at :: {a :: Type} -> {n :: Nat} -> Fin n -> Vec a n -> a\nat FZ (VCons x _) = x\nat (FS i) (VCons _ xs) = at i xs\n\nvalue :: Id Int (at (FS FZ) (VCons 1 (VCons 2 VNil))) 2\nvalue = Refl\n")
    , ("recursion on a value put together again", "final :: {a :: Type} -> {n :: Nat} -> Vec a (Succ n) -> a\nfinal (VCons x VNil) = x\nfinal (VCons x (VCons y ys)) = final (VCons y ys)\n\nvalue :: Id Int (final (VCons 1 (VCons 2 (VCons 3 VNil)))) 3\nvalue = Refl\n")
    , ("recursion under a built index", "depth :: {n :: Nat} -> Below Zero n -> Below n n -> Nat\ndepth z x = Zero\n\nsteps :: {m n :: Nat} -> Below (Succ m) (Succ n) -> Nat\nsteps (BelowNext BelowZero) = Zero\nsteps (BelowNext (BelowNext x)) = Succ (steps (BelowNext x))\n\nvalue :: Id Nat (steps (BelowNext (BelowNext (BelowNext (BelowZero {Zero}))))) (Succ (Succ Zero))\nvalue = Refl\n")
    , ("a family over numbers", "decode :: Coded 1 -> Int\ndecode x = case x of { CodeOne -> 7 }\n\nvalue :: Id Int (decode CodeOne) 7\nvalue = Refl\n")
    ]

-- | the head of a vector.
vhead :: Text
vhead = "vhead :: {a :: Type} -> {n :: Nat} -> Vec a (Succ n) -> a\nvhead (VCons x _) = x\n\n"

-- | the pairs of two vectors, where the length of the second is known only from the first.
vzip :: Text
vzip = "vzip :: {a b :: Type} -> {n :: Nat} -> Vec a n -> Vec b n -> Vec (Pair a b) n\nvzip VNil VNil = VNil\nvzip (VCons x xs) (VCons y ys) = VCons (Pair x y) (vzip xs ys)\n\n"

-- | equations with another value.
refusedPrograms :: [(String, Text, Text)]
refusedPrograms =
    [ ("another head", vhead <> "value :: Id Nat (vhead (VCons (Succ Zero) VNil)) Zero\nvalue = Refl\n", "Type mismatch")
    , ("another pair", vzip <> "value :: Id (Vec (Pair Int Char) (Succ Zero)) (vzip (VCons 1 VNil) (VCons 'a' VNil)) (VCons (Pair 2 'a') VNil)\nvalue = Refl\n", "Type mismatch")
    ]

-- | the definitions of a program that the core does not read, beside those of the context it extends.
unread :: Context -> Context -> [Text]
unread base updated = filter (`notElem` coreFailures base) (coreFailures updated)

-- | the core reads the program.
testRead :: Context -> (String, Text) -> IO ()
testRead base (label, source) = do
    updated <- checkText label base source
    assert (null (unread base updated)) (label ++ ": " ++ show (unread base updated))

{- | functions with a wrong body of the same form. the first text is a valid definition, the second one with
another type whose body is put in its place, so the body is well formed and only its use is wrong.
-}
wrongBodies :: [(String, Identifier, Text, Text)]
wrongBodies =
    [ ("the head for the tail", Identifier "f", "f :: {n :: Nat} -> Vec Nat (Succ n) -> Vec Nat n\nf (VCons x xs) = xs\n", "f :: {n :: Nat} -> Vec Nat (Succ n) -> Nat\nf (VCons x xs) = x\n")
    , ("the other place", Identifier "f", "f :: {i j :: Nat} -> At (Pair i j) -> Fin i\nf (MkAt x y) = x\n", "f :: {i j :: Nat} -> At (Pair i j) -> Fin j\nf (MkAt x y) = y\n")
    , ("the other field", Identifier "f", "f :: (a b c d :: Nat) -> Id Two (MkTwo a b) (MkTwo c d) -> Id Nat a c\nf a b c d h = case h of { Refl -> Refl Nat a }\n", "f :: (a b c d :: Nat) -> Id Two (MkTwo a b) (MkTwo c d) -> Id Nat b d\nf a b c d h = case h of { Refl -> Refl Nat b }\n")
    , ("a possible constructor left out", Identifier "f", "f :: Fin (Succ Zero) -> Void -> Nat\nf x v = Zero\n", "f :: Fin Zero -> Void -> Nat\nf x v = case x of {}\n")
    , ("an equation that holds", Identifier "f", "f :: Id Bool True True -> Nat\nf h = Zero\n", "f :: Id Bool True False -> Nat\nf h = case h of {}\n")
    ]

-- | the core alone refuses the wrong body and accepts the right one, and it does not call the wrong one unread.
testCoreAlone :: Context -> (String, Identifier, Text, Text) -> IO ()
testCoreAlone base (label, name, source, other) = do
    checked <- checkText label base source
    replacement <- checkText label base other
    let judged body = verifyCoreContext checked{contextValues = Map.insert name body (contextValues checked)}
        bodyOf context = Map.lookup name (contextValues context) :: Maybe Expression
    assert (fmap judged (bodyOf checked) == Just (Right ())) (label ++ ": the core refuses the right body: " ++ show (fmap judged (bodyOf checked)))
    assert (fmap (isLeft . judged) (bodyOf replacement) == Just True) (label ++ ": the core accepts the wrong body")

-- | equations that no such match solves: they need a proof by induction, or the result mentions the value.
unreadPrograms :: [(String, Text)]
unreadPrograms =
    [ ("a number that is its own successor", "noLoop :: (n :: Nat) -> Id Nat n (Succ n) -> Void\nnoLoop n h = case h of {}\n")
    , ("a result that mentions the value", "same :: (x :: Vec Nat (Succ Zero)) -> Id (Vec Nat (Succ Zero)) x x\nsame (VCons x xs) = Refl\n")
    ]

-- | the core does not read the program, and says so without an error.
testUnread :: Context -> (String, Text) -> IO ()
testUnread base (label, source) = do
    updated <- checkText label base source
    assert (length (unread base updated) == 1) (label ++ ": " ++ show (unread base updated))
