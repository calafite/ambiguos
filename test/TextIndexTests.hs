{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-25

{- | a text as an index of a family or as an end of an identity.

a text literal is a list of characters, so it can equal a cell with a head and a rest. the equation is
taken apart one character at a time, and the rest is shorter each time, so the check ends. every probe
has a time limit, because a check that writes the text back into a cell never does.
-}
module TextIndexTests (testTextIndices) where

import Data.Text (Text)
import qualified Data.Text as Text
import ProbeSupport (assertProbesWithin, checkText)
import TypeChecker (Context)

-- | run every probe, each for ten seconds at most.
testTextIndices :: Context -> IO ()
testTextIndices preludeContext = do
    assertProbesWithin 10000000 preludeContext [] refusedProbes
    mapM_ (\(label, source) -> checkText label preludeContext source) acceptedProbes

-- | a function that says that two lists of characters are never equal, for every character and every rest.
neverEqual :: Text -> Text -> Text
neverEqual left right =
    Text.unlines
        [ "never :: (c :: Char) -> (rest :: List Char) -> Id (List Char) (" <> left <> ") (" <> right <> ") -> Void"
        , "never c rest p = case p of {}"
        ]

-- | pairs that differ for every character and every rest.
different :: [(Text, Text)]
different =
    [ ("\"\"", "c : rest")
    , ("\"ab\"", "[]")
    , ("\"ab\"", "'c' : rest")
    , ("\"ab\"", "'a' : 'c' : rest")
    , ("\"ab\"", "'a' : 'b' : c : rest")
    , ("\"ab\"", "'a' : []")
    , ("primStringToList \"ab\"", "'c' : rest")
    ]

-- | pairs that are equal for some character and some rest.
possible :: [(Text, Text)]
possible =
    [ ("\"\"", "[]")
    , ("\"ab\"", "c : rest")
    , ("\"ab\"", "'a' : rest")
    , ("\"ab\"", "'a' : c : rest")
    , ("\"ab\"", "'a' : 'b' : rest")
    , ("\"ab\"", "c : 'b' : []")
    , ("primStringToList \"ab\"", "c : rest")
    ]

-- | a family over texts and a function on one text of it, with the given branches.
named :: Text -> Text -> Text
named index branches =
    Text.unlines
        [ "data Named :: List Char -> Type where"
        , "    Fixed :: Named \"ab\""
        , "    Cell :: (c :: Char) -> (rest :: List Char) -> Named (c : rest)"
        , "    Empty :: Named []"
        , ""
        , "pick :: Named (" <> index <> ") -> Nat"
        , "pick n = case n of { " <> branches <> " }"
        ]

-- | programs that the elaborator accepts: impossible equations on both sides, and matches with every possible branch.
acceptedProbes :: [(String, Text)]
acceptedProbes =
    concat [[(Text.unpack (left <> " and " <> right), neverEqual left right), (Text.unpack (right <> " and " <> left), neverEqual right left)] | (left, right) <- different]
        ++ [ ("the head of a text", "first :: (c :: Char) -> (rest :: List Char) -> Id (List Char) \"ab\" (c : rest) -> Id Char 'a' c\nfirst c rest p = case p of { Refl -> Refl }\n")
           , ("the rest of a text", "later :: (c :: Char) -> (rest :: List Char) -> Id (List Char) (c : rest) \"ab\" -> Id (List Char) \"b\" rest\nlater c rest p = case p of { Refl -> Refl }\n")
           , ("a text of a family", named "\"ab\"" "Fixed -> Zero; Cell c rest -> Succ Zero")
           , ("the empty text of a family", named "\"\"" "Empty -> Zero")
           ]

-- | programs that call an equation or a branch impossible that is not.
refusedProbes :: [(String, Text, Text)]
refusedProbes =
    concat [[(Text.unpack (left <> " or " <> right), neverEqual left right, "Non-exhaustive"), (Text.unpack (right <> " or " <> left), neverEqual right left, "Non-exhaustive")] | (left, right) <- possible]
        ++ [ ("a text of a family without the cell", named "\"ab\"" "Fixed -> Zero", "Non-exhaustive")
           , ("a text of a family without the constant", named "\"ab\"" "Cell c rest -> Zero", "Non-exhaustive")
           , ("the empty text of a family without its branch", named "\"\"" "Cell c rest -> Zero", "")
           ]
