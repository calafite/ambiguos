{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-25

{- | a metavariable never leaves the place and the declaration it was made in.

a metavariable stands for any term of its type, so one that is stored, that is taken for another one with
its number, that is solved by a term of another type, or whose level nobody compared, is a proof of
everything. every program here goes through the elaborator alone, since the core would hide its fault.
-}
module MetavariableScopeTests (testMetavariableScope) where

import Data.List (nub)
import Data.Text (Text)
import qualified Data.Text as Text
import Parser (parseProgram)
import ProbeSupport (checkText, probeFailures)
import Support (assert, orFail)
import TypeChecker (Context, Goal (..), checkStatements, renderTypeDiagnostic)

-- | the programs that stay valid through both checkers, and the refused ones through the elaborator.
testMetavariableScope :: Context -> IO ()
testMetavariableScope preludeContext = do
    refused <- concat <$> traverse (unexpected preludeContext) refusedPrograms
    assert (null (refused ++ accepted)) (unlines (refused ++ accepted))
    _ <- checkText "a proof found in a branch that holds outside" preludeContext foundOutside
    testNumbers preludeContext
  where
    accepted = probeFailures preludeContext acceptedPrograms []

{- | two goals of one session never have the same number, also when each comes from a declaration of its own.
the second declaration starts from the context that the first one left, as at the prompt.
-}
testNumbers :: Context -> IO ()
testNumbers preludeContext = do
    (first, firstGoals) <- declare preludeContext "first :: Nat\nfirst = ?\n"
    (_, secondGoals) <- declare first "second :: Bool -> Nat\nsecond b = ?\n"
    let numbers = map goalId (firstGoals ++ secondGoals)
    assert (length numbers == 2 && nub numbers == numbers) ("the goals of two declarations: " ++ show numbers)
  where
    declare context source = do
        statements <- orFail "a goal parse" (parseProgram source)
        (updated, _, goals) <- orFail "a goal" (checkStatements context statements)
        pure (updated, goals)

{- | what is wrong with a program that must be refused with one of the given texts, or nothing.
a hole that is reported as a goal refuses a program too.
-}
unexpected :: Context -> (String, Text, [Text]) -> IO [String]
unexpected base (label, source, expected) = do
    statements <- orFail (label ++ " parse") (parseProgram source)
    pure $ case checkStatements base statements of
        Right (_, _, []) -> [label ++ ": the elaborator accepted the program"]
        Right _ -> [label ++ ": reported as a goal" | "goal" `notElem` expected]
        Left diagnostic
            | any (`Text.isInfixOf` message) expected -> []
            | otherwise -> [label ++ ": another refusal: " ++ Text.unpack message]
          where
            message = renderTypeDiagnostic Nothing Nothing diagnostic

-- | holes that the rest of the declaration determines, in every kind of declaration.
acceptedPrograms :: [(String, Text)]
acceptedPrograms =
    [ ("the kind of a record parameter", "record Big (a :: _) :: Type where\n    element :: a -> Nat\n\nx :: Type\nx = Big Nat\n")
    , ("the type in the index of a record parameter", "record Box (n :: Nat) (p :: Id _ n Zero) :: Type where\n    value :: Nat\n\nu :: Type\nu = Box Zero (Refl Nat Zero)\n")
    , ("the type in the field of a record", "record Box (n :: Nat) :: Type where\n    value :: Id _ n Zero\n\nu :: Box Zero\nu = mkBox (Refl Nat Zero)\n")
    , ("the kind of an alias parameter", "type Fam (a :: _) = a -> Nat\n\nx :: Fam Nat\nx n = n\n")
    , ("the type of an index of a datatype", "data Box :: _ -> Type where\n    MkBox :: (n :: Nat) -> Box n\n\nu :: Type\nu = Box Zero\n")
    , ("the type in the field of a constructor", "data Box :: Type where\n    MkBox :: (n :: Nat) -> Id _ n Zero -> Box\n\nu :: Box\nu = MkBox Zero (Refl Nat Zero)\n")
    , ("the kind of a class parameter", "class Fam (f :: _) where\n    size :: f Nat -> Nat\n\ninstance Fam Maybe where\n    size _ = Zero\n")
    , ("the type in a signature", "x :: Id _ True True\nx = Refl Bool True\n")
    ]

{- | an implicit proof that is found in a branch and has its type outside of it too.
the core refuses the program as Lean does, since the type of the parameter mentions the matched value and
the match does not say so. the elaborator reads it.
-}
foundOutside :: Text
foundOutside = wrapped <> "found :: (b :: Bool) -> Id Bool b b\nfound b = pull b (\\w -> case b as x return Nat of { True -> both w (MkWrap (Refl Bool b)); False -> Zero })\n"

-- | a way to make a metavariable for a proof and to use it in a function: once for an equation with itself.
wrapped :: Text
wrapped =
    Text.unlines
        [ "data Wrap (b :: Bool) (c :: Bool) :: Id Bool b c -> Type where"
        , "    MkWrap :: (p :: Id Bool b c) -> Wrap b c p"
        , ""
        , "both :: {b :: Bool} -> {c :: Bool} -> {p :: Id Bool b c} -> Wrap b c p -> Wrap b c p -> Nat"
        , "both _ _ = Zero"
        , ""
        , "pull :: (b :: Bool) -> {p :: Id Bool b b} -> (Wrap b b p -> Nat) -> Id Bool b b"
        , "pull b f = p"
        , ""
        , "only :: (b :: Bool) -> (c :: Bool) -> {p :: Id Bool b c} -> (Wrap b c p -> Nat) -> Id Bool b c"
        , "only b c f = p"
        , ""
        ]

-- | the same for an equation between values of any type.
anyWrapped :: Text
anyWrapped =
    Text.unlines
        [ "data Hold (a :: Type) (x :: a) (y :: a) :: Id a x y -> Type where"
        , "    MkHold :: (p :: Id a x y) -> Hold a x y p"
        , ""
        , "meet :: {a :: Type} -> {x :: a} -> {y :: a} -> {p :: Id a x y} -> Hold a x y p -> Hold a x y p -> Nat"
        , "meet _ _ = Zero"
        , ""
        , "gain :: (a :: Type) -> (x :: a) -> (y :: a) -> {p :: Id a x y} -> (Hold a x y p -> Nat) -> Id a x y"
        , "gain a x y f = p"
        , ""
        , "data Below :: Nat -> Type where"
        , "    First :: (n :: Nat) -> Below (Succ n)"
        , ""
        ]

-- | faults of the five causes, each in the forms that need another part of the checker.
refusedPrograms :: [(String, Text, [Text])]
refusedPrograms =
    [ ("a proof found in a branch", wrapped <> "allTrue :: (b :: Bool) -> Id Bool b True\nallTrue b = only b True (\\w -> case b of { True -> both w (MkWrap (Refl Bool b)); False -> Zero })\n", mismatch)
    , ("a proof found in a branch with a motive", wrapped <> "allTrue :: (b :: Bool) -> Id Bool b True\nallTrue b = only b True (\\w -> case b as x return Nat of { True -> both w (MkWrap (Refl Bool b)); False -> Zero })\n", mismatch)
    , ("a proof found in the branch of an equation", wrapped <> "allSame :: (b c :: Bool) -> (Id Bool b c -> Nat) -> Id Bool b c\nallSame b c f = only b c (\\w -> apart (\\h -> case h of { Refl -> both w (MkWrap (Refl Bool b)) }))\n  where\n    apart :: (Id Bool b c -> Nat) -> Nat\n    apart g = Zero\n", mismatch)
    , ("a proof found in a nested branch", wrapped <> "allTrue :: (b :: Bool) -> Nat -> Id Bool b True\nallTrue b n = only b True (\\w -> case n of { Zero -> case b of { True -> both w (MkWrap (Refl Bool b)); False -> Zero }; Succ _ -> Zero })\n", mismatch)
    , ("a proof found in a local function", wrapped <> "allTrue :: (b :: Bool) -> Id Bool b True\nallTrue b = only b True go\n  where\n    go w = case b of { True -> both w (MkWrap (Refl Bool b)); False -> Zero }\n", mismatch ++ ["out of scope", "scope"])
    , ("a proof found in the branch of a literal", anyWrapped <> "allZero :: (n :: Int) -> Id Int n 0\nallZero n = gain Int n 0 (\\w -> case n of { 0 -> meet w (MkHold (Refl Int n)); _ -> Zero })\n", mismatch)
    , ("a proof found below a pattern guard", anyWrapped <> "allEqual :: (x y :: Nat) -> Id Nat x y -> Id Nat y y -> Id Nat x y\nallEqual x y h k = gain Nat x y (\\w -> case k of { _ | Refl <- h -> meet w (MkHold (Refl Nat x)); _ -> Zero })\n", mismatch)
    , ("a proof found where an index is refined", anyWrapped <> "allOne :: (n :: Nat) -> Below n -> Id Nat n (Succ Zero)\nallOne n b = gain Nat n (Succ Zero) (\\w -> case b of { First k -> case k of { Zero -> meet w (MkHold (Refl Nat (Succ Zero))); Succ _ -> Zero } })\n", mismatch)
    , ("a hole as the type of a field", "data Any :: Type where\n    MkAny :: ? -> Any\n", hole)
    , ("a blank as the type of a field", "data Any :: Type where\n    MkAny :: _ -> Any\n", hole)
    , ("a hole in the index of a constructor", "data Any :: Nat -> Type where\n    MkAny :: Any ?\n", hole)
    , ("a blank kind of an unused parameter", "data Any (a :: _) :: Type where\n    MkAny :: Any a\n", hole)
    , ("a hole as the type of a record field", "record Any :: Type where\n    field :: ?\n", hole)
    , ("a blank kind of an unused record parameter", "record Any (a :: _) :: Type where\n    field :: Nat\n", hole)
    , ("a hole in an alias", "type Any = ?\n", hole)
    , ("a hole in a method", "class Magic a where\n    magic :: a -> Void\n\ninstance Magic Unit where\n    magic _ = ?\n", hole)
    , ("a hole in the type of a method", "class Magic a where\n    magic :: a -> ?\n", hole)
    , ("a hole in a default that an instance uses", "class Law a where\n    op :: a -> Nat\n    law :: a -> Void = \\x -> ?\n\ninstance Law Bool where\n    op x = Zero\n", hole)
    , ("a blank in a signature", emptyIndex <> "x :: Held _ Zero\nx = MkHeld\n", hole)
    , ("a blank in the signature of a function", emptyIndex <> "x :: Nat -> Held _ Zero\nx n = MkHeld\n", hole)
    , ("a blank in the signature of a group", emptyIndex <> "x :: Nat -> Held _ Zero\nx n = y n\n\ny :: Nat -> Held _ Zero\ny Zero = MkHeld\ny (Succ n) = x n\n", hole)
    , ("a blank in a signature that only the body fills", "x :: Id Bool _ True\nx = Refl Bool True\n", hole)
    , ("a blank in the type of a function that only the body fills", "f :: Nat -> _\nf x = x\n", hole)
    , ("an implicit argument in a type that only the body fills", "flat :: {n :: Nat} -> Nat\nflat = \\{n} -> n\n\nx :: Id Nat flat Zero\nx = Refl Nat (flat {Zero})\n", hole)
    , ("a blank that hides a level in a constructor", "data Big :: Type where\n    MkBig :: (a :: _) -> (a -> Nat) -> Big\n", universe)
    , ("a blank that hides a level in a group", "data Big :: Type where\n    MkBig :: (a :: _) -> (a -> Small) -> Big\n\ndata Small :: Type where\n    MkSmall :: Big -> Small\n", universe)
    , ("a blank that hides a level in a record", "record Big :: Type where\n    carrier :: _\n    element :: carrier\n", universe)
    , ("a large type for a small record parameter", "record Box (a :: _) :: Type where\n    value :: a\n\nbig :: Type\nbig = Box Type\n", mismatch ++ universe)
    ]
  where
    mismatch = ["Type mismatch"]
    hole = ["goal", "Cannot synthesize"]
    universe = ["Universe", "universe"]
    emptyIndex = "data Held :: Void -> Nat -> Type where\n    MkHeld :: {v :: Void} -> {n :: Nat} -> Held v n\n\n"
