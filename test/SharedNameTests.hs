{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-25

{- | a datatype that shares its name with its constructor is still a type.

constructors of data are injective and disjoint, and types are neither: two types with other names may be
equal to someone who is given a proof, and extensionality of propositions gives such proofs. an equation
between two types therefore never makes a match impossible and never gives an equation between their
arguments, also when the names of the types are names of constructors too.
-}
module SharedNameTests (testSharedNames) where

import Data.Text (Text)
import qualified Data.Text as Text
import ProbeSupport (assertProbes)
import TypeChecker (Context)

-- | run the probes over the prelude, whose unit and pairs share their names.
testSharedNames :: Context -> IO ()
testSharedNames preludeContext = assertProbes preludeContext valuePrograms typePrograms

-- | equations between values, where the shared name is a constructor.
valuePrograms :: [(String, Text)]
valuePrograms =
    [ ("units in two constructors", "data Two = First Unit | Second Unit\n\nother :: Id Two (First Unit) (Second Unit) -> Void\nother h = case h of {}\n")
    , ("the parts of a pair", "left :: (a b c d :: Nat) -> Id (Pair Nat Nat) (a, b) (c, d) -> Id Nat a c\nleft a b c d h = case h of { Refl -> Refl Nat a }\n")
    , ("boxes with another content", boxes <> "other :: Id (Box Nat) (Box Zero) (Box (Succ Zero)) -> Void\nother h = case h of {}\n")
    , ("the content of a box", boxes <> "inner :: (m n :: Nat) -> Id (Box Nat) (Box m) (Box n) -> Id Nat m n\ninner m n h = case h of { Refl -> Refl Nat m }\n")
    , ("two constructors of which one has the name of the type", "data Way = Way | Back\n\nother :: Id Way Way Back -> Void\nother h = case h of {}\n")
    , ("a box as an index", boxes <> "data At :: Box Nat -> Type where\n    MkAt :: (n :: Nat) -> At (Box (Succ n))\n\nnone :: At (Box Zero) -> Void\nnone x = case x of {}\n")
    , ("two proofs of a proposition with a shared name", propositions <> "same :: (p :: P) -> Id P p P\nsame p = Refl\n")
    , ("equal propositions with shared names", propositions <> "same :: Id Prop P Q\nsame = propext (\\p -> Q) (\\q -> P)\n")
    ]

-- | equations between types, which must not be taken apart, and one between propositions that must end.
typePrograms :: [(String, Text, Text)]
typePrograms =
    [ ("two types with shared names", "bad :: Id Type Unit (Pair Nat Nat) -> Void\nbad h = case h of {}\n", "Non-exhaustive")
    , ("two propositions with shared names", propositions <> "bad :: Id Prop P Q -> Void\nbad h = case h of {}\n", "Non-exhaustive")
    , ("the empty type from two equal propositions", propositions <> "bad :: Id Prop P Q -> Void\nbad h = case h of {}\n\nboom :: Void\nboom = bad (propext (\\p -> Q) (\\q -> P))\n", "Non-exhaustive")
    , ("two propositions with shared names by computation", propositions <> "bad :: Id Prop P Q\nbad = Refl\n", "Type mismatch")
    , ("the argument of a type with a shared name", boxes <> "bad :: (a b :: Type) -> Id Type (Box a) (Box b) -> Id Type a b\nbad a b h = case h of { Refl -> Refl Type a }\n", "Dependent elimination failed")
    , ("the argument of a pair of types", "bad :: (a b c d :: Type) -> Id Type (Pair a b) (Pair c d) -> Id Type a c\nbad a b c d h = case h of { Refl -> Refl Type a }\n", "Dependent elimination failed")
    , ("a type inside itself", boxes <> "bad :: (a :: Type) -> Id Type a (Box a) -> Void\nbad a h = case h of {}\n", "Non-exhaustive")
    , ("types in a field", "data Wrap :: Type 1 where\n    MkWrap :: Type -> Wrap\n\nbad :: Id Wrap (MkWrap Unit) (MkWrap (Pair Nat Nat)) -> Void\nbad h = case h of {}\n", "Non-exhaustive")
    , ("a type and a value of it in two fields", "data Wrap :: Type 1 where\n    MkWrap :: (a :: Type) -> a -> Wrap\n\nbad :: Id Wrap (MkWrap Unit Unit) (MkWrap (Pair Nat Nat) (Pair Zero Zero)) -> Void\nbad h = case h of {}\n", "Non-exhaustive")
    , ("a constructor at another type", codes <> "bad :: Code Unit -> Nat\nbad c = case c of { CodeUnit -> Zero }\n", "Non-exhaustive")
    , ("no constructor at a type", "data Code :: Type -> Type 1 where\n    CodeUnit :: Code Unit\n\nbad :: Code (Pair Nat Nat) -> Void\nbad c = case c of {}\n", "Non-exhaustive")
    , ("a type as an index whose type is a parameter", "data Code (a :: Type 1) :: a -> Type 1 where\n    MkCode :: (x :: a) -> Code a x\n\ndata Sort :: Type 1 where\n    MkSort :: (x :: Type) -> Code Type x -> Sort\n\nbad :: Id Sort (MkSort Unit (MkCode {Type} Unit)) (MkSort (Pair Nat Nat) (MkCode {Type} (Pair Nat Nat))) -> Void\nbad h = case h of {}\n", "Non-exhaustive")
    , ("the paradox of an injective type", injectiveParadox, "Dependent elimination failed")
    , ("the argument of a type at any kind", "data I (k :: Type 1) (a :: k) :: Type where\n    I :: I k a\n\nbad :: (k :: Type 1) -> (a b :: k) -> Id Type (I k a) (I k b) -> (f :: k -> Type) -> f a -> f b\nbad k a b h f p = case h of { Refl -> p }\n", "Dependent elimination failed")
    , ("a clause at another type", codes <> "bad :: Code Unit -> Nat\nbad CodeUnit = Zero\n", "Non-exhaustive")
    ]
  where
    codes = "data Code :: Type -> Type 1 where\n    CodeUnit :: Code Unit\n    CodePair :: Code (Pair Nat Nat)\n\n"

-- | a closed proof of the empty type from a type that is taken for its constructor, which is injective.
injectiveParadox :: Text
injectiveParadox =
    Text.unlines
        [ "data Falsity :: Prop where {}"
        , ""
        , "data I (a :: Type -> Prop) :: Type where"
        , "    I :: I a"
        , ""
        , "inj :: (a :: Type -> Prop) -> (b :: Type -> Prop) -> Id Type (I a) (I b) -> (x :: Type) -> a x -> b x"
        , "inj a b h x p = case h of { Refl -> p }"
        , ""
        , "sym :: (s :: Type) -> (t :: Type) -> Id Type s t -> Id Type t s"
        , "sym s t h = case h of { Refl -> Refl Type s }"
        , ""
        , "data R (x :: Type) :: Prop where"
        , "    MkR :: (a :: Type -> Prop) -> Id Type (I a) x -> (a x -> Falsity) -> R x"
        , ""
        , "never :: R (I R) -> Falsity"
        , "never h = case h of { MkR a e n -> n (inj R a (sym (I a) (I R) e) (I R) h) }"
        , ""
        , "bad :: Void"
        , "bad = case never (MkR R (Refl Type (I R)) never) of {}"
        ]

-- | a box with the name of its constructor.
boxes :: Text
boxes = "data Box (a :: Type) = Box a\n\n"

-- | two propositions, each with the name of its proof.
propositions :: Text
propositions = "data P :: Prop where\n    P :: P\n\ndata Q :: Prop where\n    Q :: Q\n\n"
