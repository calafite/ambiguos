{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-25

{- | a local definition is a function of the values around it, not only of its own arguments.

a function with a local definition gives another one for every argument. if the checker compares two of them
by name, they are equal although they captured different values, and that proves everything. the refused
programs go through the elaborator alone, since the core would hide the fault.
-}
module LocalDefinitionTests (testLocalDefinitions) where

import Data.Text (Text)
import ProbeSupport (assertProbes, checkText)
import TypeChecker (Context)

-- | valid programs through both checkers, those that the core cannot read yet through the elaborator, and false statements.
testLocalDefinitions :: Context -> IO ()
testLocalDefinitions preludeContext = do
    assertProbes preludeContext acceptedPrograms refusedPrograms
    mapM_ (\(label, source) -> checkText label preludeContext source) elaboratedPrograms

-- | statements about local functions that hold by computation and that the core reads too.
acceptedPrograms :: [(String, Text)]
acceptedPrograms =
    [ ("a type that a definition computes to", "F :: Nat -> Prop\nF n = Unit -> Id Nat (go Zero) Zero\n  where\n    go :: Nat -> Nat\n    go _ = n\n\natZero :: F Zero\natZero = \\_ -> Refl Nat Zero\n")
    , ("the same captured value", branches <> "same :: (x y :: Nat) -> Id Nat (choose x y) (choose x y)\nsame x y = Refl Nat (choose x y)\n")
    , ("a captured value that computes to the other one", branches <> "same :: (x y :: Nat) -> Id Nat (choose x y) (choose x (addition Zero y))\nsame x y = Refl Nat (choose x y)\n")
    ]

-- | statements that hold by computation with a recursive or a partial local function.
elaboratedPrograms :: [(String, Text)]
elaboratedPrograms =
    [ ("the same recursive function twice", waiting <> "same :: (n m :: Nat) -> Id Nat (f n m) (f n m)\nsame n m = Refl Nat (f n m)\n")
    , ("a recursive function with convertible captured values", waiting <> "same :: (n m :: Nat) -> Id Nat (f n m) (f (addition Zero n) m)\nsame n m = Refl Nat (f n m)\n")
    , ("the unfolding of a recursive function", waiting <> "same :: Id Nat (f (Succ Zero) (Succ (Succ Zero))) (Succ Zero)\nsame = Refl Nat (Succ Zero)\n")
    , ("the same partial constant", hidden <> "same :: (n :: Nat) -> Id Nat (f n) (f n)\nsame n = Refl Nat (f n)\n")
    , ("a partial constant with convertible captured values", hidden <> "same :: (n :: Nat) -> Id Nat (f n) (f (addition Zero n))\nsame n = Refl Nat (f n)\n")
    , ("a sibling that captures another value", "f :: Nat -> Nat -> Nat -> Nat\nf n m k = go k\n  where\n    go :: Nat -> Nat\n    go Zero = n\n    go (Succ j) = go j\n    other :: Nat -> Nat\n    other Zero = m\n    other (Succ j) = other j\n\nsame :: (n k :: Nat) -> Id Nat (f n Zero k) (f n (Succ Zero) k)\nsame n k = Refl Nat (f n Zero k)\n")
    , ("a local function in a type that is matched", "Even :: Nat -> Nat -> Type\nEven d n = case go n of { True -> Unit; False -> Void }\n  where\n    go :: Nat -> Bool\n    go Zero = True\n    go (Succ k) = not (go k)\n\nstart :: (d :: Nat) -> Even d (Succ (Succ Zero))\nstart d = unit\n")
    ]

-- | a local function that is not recursive, below a match that waits.
branches :: Text
branches = "choose :: Nat -> Nat -> Nat\nchoose x y = case x of { Zero -> go Zero; Succ k -> go k }\n  where\n    go :: Nat -> Nat\n    go _ = y\n\n"

-- | a recursive local function that returns what it captured.
waiting :: Text
waiting = "f :: Nat -> Nat -> Nat\nf n m = go m\n  where\n    go :: Nat -> Nat\n    go Zero = n\n    go (Succ k) = go k\n\n"

-- | a partial local constant with the captured value.
hidden :: Text
hidden = "f :: Nat -> Nat\nf n = p\n  where\n    partial p :: Nat\n    p = n\n\n"

-- | two results of one function that differ in what the local definition captured, taken for equal by its name.
refusedPrograms :: [(String, Text, Text)]
refusedPrograms =
    [ ("a function that is not recursive, below a match", branches <> "same :: (x :: Nat) -> Id Nat (choose x Zero) (choose x (Succ Zero))\nsame x = Refl Nat (choose x Zero)\n", mismatch)
    , ("a recursive function on a variable", waiting <> atVariable, mismatch)
    , ("a recursive function in a sibling", "f :: Nat -> Nat -> Nat\nf n m = pick m\n  where\n    go :: Nat -> Nat\n    go Zero = n\n    go (Succ k) = go k\n    pick :: Nat -> Nat\n    pick Zero = go Zero\n    pick (Succ _) = go Zero\n\n" <> atVariable, mismatch)
    , ("two functions that call each other", "f :: Nat -> Nat -> Nat\nf n m = go m\n  where\n    go :: Nat -> Nat\n    go Zero = n\n    go (Succ k) = back k\n    back :: Nat -> Nat\n    back Zero = n\n    back (Succ k) = go k\n\n" <> atVariable, mismatch)
    , ("a block inside a block", "f :: Nat -> Nat -> Nat\nf n m = outer m\n  where\n    outer :: Nat -> Nat\n    outer j = inner j\n      where\n        inner :: Nat -> Nat\n        inner Zero = n\n        inner (Succ k) = inner k\n\n" <> atVariable, mismatch)
    , ("a function in a let", "f :: Nat -> Nat -> Nat\nf n m = let go = \\(k :: Nat) -> case k of { Zero -> n; Succ _ -> n } in go m\n\n" <> atVariable, mismatch)
    , ("a function that is passed on", "apply :: (Nat -> Nat) -> Nat -> Nat\napply g Zero = g Zero\napply g (Succ _) = g Zero\n\nf :: Nat -> Nat -> Nat\nf n m = apply go m\n  where\n    go :: Nat -> Nat\n    go Zero = n\n    go (Succ k) = go k\n\n" <> atVariable, mismatch)
    , ("a function given as a result", "f :: Nat -> Nat -> Nat\nf n = go\n  where\n    go :: Nat -> Nat\n    go Zero = n\n    go (Succ k) = go k\n\nsame :: Id (Nat -> Nat) (f Zero) (f (Succ Zero))\nsame = Refl (Nat -> Nat) (f Zero)\n", mismatch)
    , ("a partial constant", hidden <> "same :: Id Nat (f Zero) (f (Succ Zero))\nsame = Refl Nat (f Zero)\n", mismatch)
    , ("a partial function", "f :: Nat -> Nat -> Nat\nf n m = p m\n  where\n    partial p :: Nat -> Nat\n    p k = n\n\n" <> atVariable, mismatch)
    , ("a function over a partial constant", "f :: Nat -> Nat -> Nat\nf n m = go m\n  where\n    partial p :: Nat\n    p = n\n    go :: Nat -> Nat\n    go Zero = p\n    go (Succ k) = go k\n\n" <> atVariable, mismatch)
    , ("a function type that keeps the name", "Holds :: Bool -> Type\nHolds True = Unit\nHolds False = Void\n\nGives :: Bool -> Type\nGives b = Unit -> Holds (go Zero)\n  where\n    go :: Nat -> Bool\n    go _ = b\n\nmoved :: Gives False\nmoved = given\n  where\n    given :: Gives True\n    given = \\_ -> unit\n", mismatch)
    , ("a function type that keeps the name of a recursive function", "Holds :: Bool -> Type\nHolds True = Unit\nHolds False = Void\n\nGives :: Bool -> Nat -> Type\nGives b n = Unit -> Holds (go n)\n  where\n    go :: Nat -> Bool\n    go Zero = b\n    go (Succ k) = go k\n\nmoved :: (n :: Nat) -> Gives True n -> Gives False n\nmoved n h = h\n", mismatch)
    ]
  where
    mismatch = "Type mismatch"
    atVariable = "same :: (m :: Nat) -> Id Nat (f Zero m) (f (Succ Zero) m)\nsame m = Refl Nat (f Zero m)\n"
