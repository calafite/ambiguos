{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-24
-- modified: 2026-12-24

{- | two variables that are different never pass for one another.

variables are told apart by a number, and the numbers of two declarations, or of a source binder and
one the checker adds, can be the same. every refused program here gives a closed member of the empty
type when two such variables are mixed up. none of them mentions a proposition, so the elaborator is
alone against them: the core is never asked about a refused program. whether two numbers meet
depends on how many binders come before, so most programs are tried with a varying number of unused
parameters, and also on whether the declarations are checked in the same text or were imported, so
each one is tried in both ways.
-}
module BinderSeparationTests (testBinderSeparation) where

import Control.Monad (foldM)
import Data.Text (Text)
import qualified Data.Text as Text
import ProbeSupport (checkText, probeFailures)
import Support (assert)
import TypeChecker (Context)

-- | run every probe against a library that is checked on its own, as an imported module is, and again in one text with it.
testBinderSeparation :: Context -> IO ()
testBinderSeparation preludeContext = do
    base <- checkText "binder separation library" preludeContext library
    let apart = probeFailures base accepted refused
        together = probeFailures preludeContext [(inOneText label, library <> source) | (label, source) <- accepted] [(inOneText label, library <> source, expected) | (label, source, expected) <- refused]
    acrossTexts <- fieldsAcrossTexts base
    let failures = acrossTexts ++ apart ++ together
    assert (null failures) (unlines failures)
    mapM_ (\(label, source) -> checkText label base source) computedByTheElaborator
  where
    paddings = [0 .. 12]
    accepted = acceptedAlone ++ concatMap acceptedAfter paddings
    refused = refusedAlone ++ concatMap refusedAfter paddings
    inOneText label = label ++ ", in one text"

{- | definitions that read hidden fields, each checked in a text of its own, as the modules of a program are.
the numbers start again in every text. the unused parameters and types make the number of the hidden
field in a function the one it had in the definition that the type of the function mentions.
returns what went wrong.
-}
fieldsAcrossTexts :: Context -> IO [String]
fieldsAcrossTexts base = do
    values <- foldM (\context source -> checkText "a definition that reads a hidden field" context source) base texts
    pure (probeFailures values [] [falsehood])
  where
    (binders, names) = padding 8
    texts =
        [ "data Tag :: Nat -> Type where\n    MkTag :: (n :: Nat) -> Tag n\n\nindexOf :: {n :: Nat} -> Tag n -> Nat\nindexOf = \\{n} -> \\t -> n\n"
        , "data Good :: Type where\n    MkGood :: {z :: Nat} -> Tag z -> Nought z -> Good\n\n" <> unused "wasteGood" <> "extraGood :: Type\nextraGood = (q :: Nat) -> (r :: Nat) -> Nat\n\ngoodIndex :: Good -> Nat\ngoodIndex (MkGood t v) = indexOf t\n"
        , "data Bad :: Type where\n    MkBad :: {z :: Nat} -> Tag z -> (Nought z -> Void) -> Bad\n\n" <> unused "wasteBad" <> "extraBad :: Type\nextraBad = (q :: Nat) -> Nat\n\nbadIndex :: Bad -> Nat\nbadIndex (MkBad t v) = indexOf t\n"
        , "extraValue :: Type\nextraValue = (q :: Nat) -> Nat\n\ngoodValue :: " <> binders <> "(g :: Good) -> Nought (goodIndex g)\ngoodValue " <> names <> " (MkGood t v) = v\n"
        , "badValue :: " <> binders <> "(b :: Bad) -> Nought (badIndex b) -> Void\nbadValue " <> names <> " (MkBad t v) = v\n"
        ]
    unused name = name <> " :: " <> fst (padding 6) <> "Nat\n" <> name <> " " <> snd (padding 6) <> " = Zero\n\n"
    zeros = Text.unwords (replicate 8 "Zero")
    falsehood = ("hidden fields of two datatypes read in separate texts", "boom :: Void\nboom = badValue " <> zeros <> " (MkBad (MkTag (Succ Zero)) (\\v -> v)) (goodValue " <> zeros <> " (MkGood (MkTag Zero) unit))\n", "Type mismatch")

-- | a family with a member at zero only, and functions whose types bind many variables.
library :: Text
library =
    Text.unlines
        [ "Nought :: Nat -> Type"
        , "Nought n = case n of { Zero -> Unit; Succ k -> Void }"
        , ""
        , "useAtZero :: {q :: Type} -> ((x :: Nat) -> Nought x -> q) -> q"
        , "useAtZero h = h Zero unit"
        , ""
        , "same :: (x :: Nat) -> Nought x -> Nought x"
        , "same x p = p"
        , ""
        , "keep :: {q :: Type} -> q -> " <> parameters <> "q"
        , "keep v " <> names <> " = v"
        , ""
        , "Keeper :: Type -> Type"
        , "Keeper q = " <> parameters <> "q"
        , ""
        , "keepBy :: {q :: Type} -> q -> Keeper q"
        , "keepBy v " <> names <> " = v"
        , ""
        , "data Hidden :: Type where"
        , "    MkHidden :: {z :: Nat} -> Nought z -> Hidden"
        , ""
        , "data Refuted :: Type where"
        , "    MkRefuted :: (w :: Nat) -> (Nought w -> Void) -> Refuted"
        , ""
        , "data Shown :: Type where"
        , "    MkShown :: (s :: Nat) -> Nought s -> Shown"
        , ""
        , "atOne :: ({n :: Nat} -> Shown -> Nought n) -> Void"
        , "atOne h = h {Succ Zero} (MkShown Zero unit)"
        , ""
        ]
  where
    parameters = Text.concat ["(y" <> count <> " :: Nat) -> " | count <- wide]
    names = Text.unwords ["y" <> count | count <- wide]

-- | the numbers that name the parameters of a function with many of them.
wide :: [Text]
wide = map (Text.pack . show) [0 :: Int .. 23]

-- | the number one, given for every one of those parameters.
ones :: Text
ones = Text.unwords (map (const "(Succ Zero)") wide)

-- | the binders and the names of some unused parameters.
padding :: Int -> (Text, Text)
padding count = (Text.concat ["(u" <> name <> " :: Nat) -> " | name <- used], Text.unwords ["u" <> name | name <- used])
  where
    used = map (Text.pack . show) [1 .. count]

-- | programs that mix up two variables after some unused parameters. every one proves something false.
refusedAfter :: Int -> [(String, Text, Text)]
refusedAfter count =
    [ (label "an argument solved below two binders", "bad :: " <> binders <> "(k :: Nat) -> Nought k\nbad " <> names <> " k = useAtZero same\n", "Type mismatch")
    , (label "a solution below a binder of a signature", moved ("keep p " <> ones), "Type mismatch")
    , (label "a solution below a binder of an unfolded definition", moved ("keepBy p " <> ones), "Type mismatch")
    , (label "a solution in the type of a local definition", moved ("let f = keep p in f " <> ones), "Type mismatch")
    , (label "an inserted parameter and a pattern variable", "bad :: " <> binders <> "Void\nbad " <> names <> " = atOne (\\s -> case s of { MkShown z p -> p })\n", "Type mismatch")
    , (label "an inserted parameter and a pattern guard", "bad :: " <> binders <> "Void\nbad " <> names <> " = atOne (\\s -> case s of { t | MkShown z p <- t -> p })\n", "Type mismatch")
    , (label "an inserted parameter and a local definition", "bad :: " <> binders <> "Void\nbad " <> names <> " = atOne (\\s -> let z = Zero in keepAt z unit)\n  where\n    keepAt :: (m :: Nat) -> Nought m -> Nought m\n    keepAt m v = v\n", "Type mismatch")
    , (label "a hidden field and a later pattern variable", "bad :: " <> binders <> "Hidden -> Refuted -> Void\nbad " <> names <> " (MkHidden p) (MkRefuted w q) = q p\n", "Type mismatch")
    , (label "a hidden field and a variable in the same pattern", "bad :: " <> binders <> "Pair Hidden Refuted -> Void\nbad " <> names <> " (Pair (MkHidden p) (MkRefuted w q)) = q p\n", "Type mismatch")
    , (label "a hidden field and a pattern guard", "bad :: " <> binders <> "Hidden -> Refuted -> Void\nbad " <> names <> " h r = case h of { MkHidden p | MkRefuted w q <- r -> q p }\n", "Type mismatch")
    , (label "a hidden field and a local function", "bad :: " <> binders <> "Hidden -> ((w :: Nat) -> Nought w -> Void) -> Void\nbad " <> names <> " (MkHidden p) f = go p\n  where\n    one :: Nat\n    one = Succ Zero\n\n    go :: Nought one -> Void\n    go v = v\n", "Type mismatch")
    , (label "a hidden field and a bound type", "bad :: " <> binders <> "Hidden -> ((w :: Nat) -> Nought w)\nbad " <> names <> " (MkHidden p) = \\w -> p\n", "Type mismatch")
    ]
  where
    (binders, names) = padding count
    label text = text ++ " after " ++ show count
    moved body = "bad :: " <> binders <> "(k :: Nat) -> Nought k -> Nought (Succ Zero)\nbad " <> names <> " k p = " <> body <> "\n"

-- | the same shapes used truthfully, which must be accepted whatever the numbers are.
acceptedAfter :: Int -> [(String, Text)]
acceptedAfter count =
    [ (label "an argument solved below two binders", "good :: " <> binders <> "(k :: Nat) -> Nought k -> Nought k\ngood " <> names <> " k p = useAtZero (\\x q -> p)\n")
    , (label "a solution below a binder of a signature", "good :: " <> binders <> "(k :: Nat) -> Nought k -> Nought k\ngood " <> names <> " k p = keep p " <> ones <> "\n")
    , (label "a solution below a binder of an unfolded definition", "good :: " <> binders <> "(k :: Nat) -> Nought k -> Nought k\ngood " <> names <> " k p = keepBy p " <> ones <> "\n")
    , (label "a hidden field and later pattern variables", "good :: " <> binders <> "Hidden -> Shown -> Pair Hidden Shown\ngood " <> names <> " (MkHidden p) (MkShown w q) = Pair (MkHidden q) (MkShown w q)\n")
    , (label "a hidden field and a variable in the same pattern", "good :: " <> binders <> "Pair Hidden Refuted -> Pair Hidden Refuted\ngood " <> names <> " (Pair (MkHidden p) (MkRefuted w q)) = Pair (MkHidden p) (MkRefuted w q)\n")
    , (label "an inserted parameter", "atEvery :: ({n :: Nat} -> Nought n -> Nought n) -> Unit\natEvery h = h {Zero} unit\n\ngood :: " <> binders <> "Unit\ngood " <> names <> " = atEvery (\\p -> p)\n")
    , (label "two propositions that imply each other", evenPrelude <> "good :: " <> binders <> "(m :: Nat) -> Ev m -> Id Prop (Ev (Succ m)) (Ev m)\ngood " <> names <> " m y = propext (\\_ -> y) (\\_ -> EvNext m y)\n")
    ]
  where
    (binders, names) = padding count
    label text = text ++ " after " ++ show count

-- | a proposition about a number that every number satisfies.
evenPrelude :: Text
evenPrelude = "data Ev :: Nat -> Prop where\n    EvZero :: Ev Zero\n    EvNext :: (m :: Nat) -> Ev m -> Ev (Succ m)\n\n"

-- | programs without a varying part that must be refused.
refusedAlone :: [(String, Text, Text)]
refusedAlone =
    [ ("a closed member of the empty type from a hidden field", "clash :: Hidden -> Refuted -> Void\nclash (MkHidden p) (MkRefuted w q) = q p\n\nboom :: Void\nboom = clash (MkHidden {Zero} unit) (MkRefuted (Succ Zero) (\\v -> v))\n", "Type mismatch")
    , ("a parameter spelled like a definition", spelledLikeAGlobal "one", "Type mismatch")
    , ("a parameter spelled in another way", spelledLikeAGlobal "other", "Type mismatch")
    , ("hidden fields of two datatypes read by definitions", readFields "" "case g of { MkGood t v -> indexOf t }" "case b of { MkBad t v -> indexOf t }" <> readValues, "Type mismatch")
    , ("hidden fields read below a pattern of another constructor", readFields "" "case Pair g g of { Pair (MkGood t v) h -> indexOf t }" "case Pair b b of { Pair (MkBad t v) h -> indexOf t }" <> readValues, "Type mismatch")
    , ("hidden fields read behind a guard", readFields "" "case g of { h | MkGood t v <- h -> indexOf t }" "case b of { h | MkBad t v <- h -> indexOf t }" <> readValues, "Type mismatch")
    , ("fields matched by a wildcard and read by definitions", readFields "(w :: Nat) -> " "case g of { MkGood _ t v -> indexOf t }" "case b of { MkBad _ t v -> indexOf t }" <> readWildcards, "Type mismatch")
    , ("two nested matches on the same constructor", "bad :: Hidden -> Hidden -> ((z :: Nat) -> Nought z -> Nought z -> Void) -> Void\nbad (MkHidden {z} p) (MkHidden q) f = f z p q\n", "")
    ]

{- | programs that must compute in the elaborator. they match below another constructor or behind a guard,
which the core does not read, so it cannot follow the computation.
-}
computedByTheElaborator :: [(String, Text)]
computedByTheElaborator =
    [ ("a hidden field below a pattern of another constructor computes", readFields "" "case Pair g g of { Pair (MkGood t v) h -> indexOf t }" "Zero" <> computed "MkGood (MkTag Zero) unit")
    , ("a hidden field behind a guard computes", readFields "" "case g of { h | MkGood t v <- h -> indexOf t }" "Zero" <> computed "MkGood (MkTag Zero) unit")
    ]

{- | two datatypes with an index in a hidden field, or in a written one when a domain is given, and two definitions that read it.
the first holds a member of a family at that index and the second a refutation of it, so taking the
two indices for one gives a member of the empty type.
-}
readFields :: Text -> Text -> Text -> Text
readFields written goodBody badBody =
    Text.unlines
        [ "data Tag :: Nat -> Type where"
        , "    MkTag :: (n :: Nat) -> Tag n"
        , ""
        , "data Good :: Type where"
        , "    MkGood :: " <> binder <> "Tag w -> Nought w -> Good"
        , ""
        , "data Bad :: Type where"
        , "    MkBad :: " <> binder <> "Tag w -> (Nought w -> Void) -> Bad"
        , ""
        , "indexOf :: {n :: Nat} -> Tag n -> Nat"
        , "indexOf = \\{n} -> \\t -> n"
        , ""
        , "goodIndex :: Good -> Nat"
        , "goodIndex = \\g -> " <> goodBody
        , ""
        , "badIndex :: Bad -> Nat"
        , "badIndex = \\b -> " <> badBody
        , ""
        ]
  where
    binder = if Text.null written then "{w :: Nat} -> " else written

-- | the values at the indices that the two definitions read, and a member of the empty type from them.
readValues :: Text
readValues =
    Text.unlines
        [ "goodValue :: (g :: Good) -> Nought (goodIndex g)"
        , "goodValue g = case g of { MkGood t v -> v }"
        , ""
        , "badValue :: (b :: Bad) -> Nought (badIndex b) -> Void"
        , "badValue b = case b of { MkBad t v -> v }"
        , ""
        , "boom :: Void"
        , "boom = badValue (MkBad (MkTag (Succ Zero)) (\\v -> v)) (goodValue (MkGood (MkTag Zero) unit))"
        ]

-- | the same for datatypes whose index is a written field.
readWildcards :: Text
readWildcards =
    Text.unlines
        [ "goodValue :: (g :: Good) -> Nought (goodIndex g)"
        , "goodValue g = case g of { MkGood _ t v -> v }"
        , ""
        , "badValue :: (b :: Bad) -> Nought (badIndex b) -> Void"
        , "badValue b = case b of { MkBad _ t v -> v }"
        , ""
        , "boom :: Void"
        , "boom = badValue (MkBad (Succ Zero) (MkTag (Succ Zero)) (\\v -> v)) (goodValue (MkGood Zero (MkTag Zero) unit))"
        ]

-- | a statement that holds only when the index of a value computes.
computed :: Text -> Text
computed value = "good :: Id Nat (goodIndex (" <> value <> ")) Zero\ngood = Refl Nat Zero\n"

{- | a statement about every number, whose own parameter has the given spelling.
its instance mentions a definition with the name one. a parameter with that spelling must not catch
the mention, or a statement about one definition becomes a statement about every number.
-}
spelledLikeAGlobal :: Text -> Text
spelledLikeAGlobal parameter =
    Text.unlines
        [ "one :: Nat"
        , "one = Succ Zero"
        , ""
        , "Same :: Nat -> Nat -> Type 1"
        , "Same a b = (p :: Nat -> Type) -> p a -> p b"
        , ""
        , "Every :: (Nat -> Type 1) -> Type 1"
        , "Every p = (" <> parameter <> " :: Nat) -> p " <> parameter
        , ""
        , "everyIsOne :: Every (\\n -> Same one n)"
        , "everyIsOne = \\k -> \\p -> \\v -> v"
        , ""
        , "at :: {q :: Nat -> Type 1} -> Every q -> (m :: Nat) -> q m"
        , "at h m = h m"
        , ""
        , "NotZero :: Nat -> Type"
        , "NotZero n = case n of { Zero -> Void; Succ k -> Unit }"
        , ""
        , "boom :: Void"
        , "boom = at everyIsOne Zero NotZero unit"
        ]

-- | programs without a varying part that must be accepted.
acceptedAlone :: [(String, Text)]
acceptedAlone =
    [ ("a name used twice in nested lambdas", "good :: Nat -> Nat -> Nat\ngood = \\x -> \\x -> x\n")
    , ("a name used twice in nested matches", "good :: Nat -> Nat\ngood n = case n of { Zero -> Zero; Succ k -> case k of { Zero -> Zero; Succ k -> k } }\n")
    , ("a name used twice in nested local definitions", "good :: Nat -> Nat\ngood n = let m = Succ n in let m = Succ m in m\n")
    , ("a hidden field computes", readFields "" "case g of { MkGood t v -> indexOf t }" "Zero" <> computed "MkGood (MkTag Zero) unit")
    , ("a field matched by a wildcard computes", readFields "(w :: Nat) -> " "case g of { MkGood _ t v -> indexOf t }" "Zero" <> computed "MkGood Zero (MkTag Zero) unit")
    , ("the type of a result reads a hidden field", readFields "" "case g of { MkGood t v -> indexOf t }" "Zero" <> "good :: (g :: Good) -> Nought (goodIndex g)\ngood g = case g of { MkGood t v -> v }\n")
    , ("the type of a field mentions an earlier field", "record Agreement :: Type where { constructor MkAgreement; number :: Nat; agrees :: Id Nat number number }\n\ngood :: (s :: Agreement) -> Id Nat s.number s.number\ngood s = s.agrees\n")
    , ("a dependent function applied twice to itself", "twice :: {a :: Type} -> (a -> a) -> a -> a\ntwice f x = f (f x)\n\ngood :: Id Nat (twice twice Succ Zero) (Succ (Succ (Succ (Succ Zero))))\ngood = Refl Nat (Succ (Succ (Succ (Succ Zero))))\n")
    ]
