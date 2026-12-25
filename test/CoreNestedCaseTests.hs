{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-25

{- | the core reads a match with nested patterns, named patterns and guards.

such a match is turned into matches on one constructor at a time before it is lowered, in the order in
which its branches are written. a definition that the core cannot read is checked by the elaborator
alone, so every program here also has to leave nothing unread, and the core has to find an error in the
body of such a match without the elaborator.
-}
module CoreNestedCaseTests (testCoreNestedCase) where

import AST (Identifier (..))
import Core.Gate (coreFailures, verifyCoreContext)
import Data.Either (isLeft)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text
import Parser (parseExpression)
import ProbeSupport (assertProbes, checkText)
import Support (assert, orFail)
import TypeChecker (Context (..))

-- | run the checks of both checkers, of what stays unread and of the core alone.
testCoreNestedCase :: Context -> IO ()
testCoreNestedCase preludeContext = do
    assertProbes preludeContext (map accepted matches ++ recursions) (map refused matches)
    mapM_ (testRead preludeContext) [(matchLabel match, program match (matchResult match)) | match <- matches]
    mapM_ (testRead preludeContext) recursions
    mapM_ (testCoreAlone preludeContext) matches
    testUnread preludeContext

-- | a function on one input with a match, a match on the same input with another result, and an input with its result.
data Match = Match
    { matchLabel :: String
    , matchInput :: Text
    , matchOutput :: Text
    , matchBody :: Text
    , matchWrong :: Text
    , matchArgument :: Text
    , matchResult :: Text
    }

-- | one match for each form of pattern and guard, and for the order of their branches.
matches :: [Match]
matches =
    [ Match "a nested constructor" "Maybe (Maybe Int)" "Int" "case input of { Just (Just n) -> n; _ -> 0 }" "case input of { Just (Just n) -> 7; _ -> 0 }" "(Just (Just 1))" "1"
    , Match "a wildcard after a nested constructor" "Maybe (Maybe Int)" "Int" "case input of { Just (Just n) -> n; _ -> 2 }" "case input of { Just (Just n) -> n; _ -> 0 }" "(Just Nothing)" "2"
    , Match "two nested constructors of one type" "Maybe Bool" "Int" "case input of { Just True -> 1; Just False -> 2; _ -> 3 }" "case input of { Just True -> 2; Just False -> 1; _ -> 3 }" "(Just False)" "2"
    , Match "two nested constructors that overlap" "Pair Bool Bool" "Int" "case input of { Pair True _ -> 1; Pair _ True -> 2; _ -> 3 }" "case input of { Pair _ True -> 2; Pair True _ -> 1; _ -> 3 }" "(Pair True True)" "1"
    , Match "a nested number" "Maybe Int" "Int" "case input of { Just 0 -> 5; Just n -> n; Nothing -> 6 }" "case input of { Just 1 -> 5; Just n -> n; Nothing -> 6 }" "(Just 1)" "1"
    , Match "a named constructor" "Nat" "Nat" "case input of { whole@(Succ n) -> whole; _ -> Zero }" "case input of { whole@(Succ n) -> n; _ -> Zero }" "(Succ Zero)" "(Succ Zero)"
    , Match "a named nested constructor" "Maybe Nat" "Nat" "case input of { Just (whole@(Succ n)) -> whole; _ -> Zero }" "case input of { Just (whole@(Succ n)) -> n; _ -> Zero }" "(Just (Succ Zero))" "(Succ Zero)"
    , Match "a list of two" "List Int" "Int" "case input of { [a, b] -> b; _ -> 0 }" "case input of { [a, b] -> a; _ -> 0 }" "(1 : 2 : [])" "2"
    , Match "a text in a pair" "Pair (List Char) Int" "Int" "case input of { Pair \"ab\" n -> n; _ -> 0 }" "case input of { Pair \"a\" n -> n; _ -> 0 }" "(Pair \"ab\" 3)" "3"
    , Match "a match in a function in place" "Maybe Int" "Int" "(\\(m :: Maybe Int) -> case m of { Just n -> n; _ -> 4 }) input" "(\\(m :: Maybe Int) -> case m of { Just n -> n; _ -> 5 }) input" "Nothing" "4"
    , Match "a match in a function in place with two arguments" "Maybe Int" "Int" "(\\(m :: Maybe Int) (k :: Int) -> case m of { Just n -> n; _ -> k }) input 9" "(\\(m :: Maybe Int) (k :: Int) -> case m of { Just n -> n; _ -> k }) input 8" "Nothing" "9"
    , Match "functions in place inside each other" "Maybe Int" "Int" "(\\(m :: Maybe Int) -> (\\(k :: Int) -> case m of { Just n -> primIntAdd n k; _ -> k }) 9) input" "(\\(m :: Maybe Int) -> (\\(k :: Int) -> case m of { Just n -> n; _ -> k }) 9) input" "(Just 1)" "10"
    , Match "a match over a match" "Nat" "Int" "case (case input of { Zero -> True; _ -> False }) of { True -> 1; False -> 2 }" "case (case input of { Zero -> False; _ -> True }) of { True -> 1; False -> 2 }" "Zero" "1"
    , Match "a match over a match on a number" "Int" "Int" "case (case input of { 0 -> 5; _ -> 6 }) of { 5 -> 1; _ -> 2 }" "case (case input of { 0 -> 6; _ -> 5 }) of { 5 -> 1; _ -> 2 }" "0" "1"
    , Match "three matches over each other" "Int" "Int" "case (case (case input of { 0 -> True; _ -> False }) of { True -> Zero; False -> Succ Zero }) of { Zero -> 1; Succ _ -> 2 }" "case (case (case input of { 0 -> False; _ -> True }) of { True -> Zero; False -> Succ Zero }) of { Zero -> 1; Succ _ -> 2 }" "0" "1"
    , Match "a guard" "Int" "Int" "case input of { n | primIntGt n 10 -> 1 | otherwise -> 2 }" "case input of { n | primIntGt n 10 -> 2 | otherwise -> 1 }" "11" "1"
    , Match "a guard that falls through" "Maybe Int" "Int" "case input of { Just n | primIntGt n 10 -> 1; Just n -> n; Nothing -> 0 }" "case input of { Just n | primIntGt n 10 -> 1; _ -> 0 }" "(Just 5)" "5"
    , Match "a guard before a wildcard" "Int" "Int" "case input of { _ | primIntEq input 3 -> 1; 3 -> 2; _ -> 4 }" "case input of { 3 -> 2; _ -> 4 }" "3" "1"
    , Match "two guards" "Int" "Int" "case input of { n | primIntGt n 0, primIntLt n 5 -> 1; _ -> 2 }" "case input of { n | primIntGt n 0 -> 1; _ -> 2 }" "7" "2"
    , Match "a pattern guard" "Maybe Nat" "Nat" "case input of { m | Just (Succ n) <- m -> n; _ -> Succ Zero }" "case input of { m | Just n <- m -> n; _ -> Succ Zero }" "(Just (Succ Zero))" "Zero"
    , Match "a local definition beside a guard" "Int" "Int" "case input of { n | primIntGt k 10 -> k where { k = primIntAdd n 1 }; _ -> 0 }" "case input of { n | primIntGt k 10 -> n where { k = primIntAdd n 1 }; _ -> 0 }" "10" "11"
    , Match "a match on a call" "Nat" "Nat" "case Just input of { Just (Succ n) -> n; _ -> Succ Zero }" "case Just input of { Just (Succ n) -> Succ n; _ -> Succ Zero }" "(Succ Zero)" "Zero"
    ]

-- | the function with a body.
definition :: Match -> Text -> Text
definition match body = Text.unlines ["pick :: " <> matchInput match <> " -> " <> matchOutput match, "pick input = " <> body, ""]

-- | the function of a match with an equation for its input.
program :: Match -> Text -> Text
program match result =
    definition match (matchBody match)
        <> Text.unlines
            [ "value :: Id (" <> matchOutput match <> ") (pick " <> matchArgument match <> ") " <> result
            , "value = Refl"
            ]

-- | the equation with the result, which both checkers have to compute.
accepted :: Match -> (String, Text)
accepted match = (matchLabel match, program match (matchResult match))

-- | an equation with another result.
refused :: Match -> (String, Text, Text)
refused match = (matchLabel match, program match (if matchOutput match == "Int" then "99" else "(Succ (Succ (Succ Zero)))"), "Type mismatch")

-- | what the core leaves unread in a program beside what it leaves unread in the prelude.
unread :: Context -> String -> Text -> IO [Text]
unread preludeContext label source = do
    updated <- checkText label preludeContext source
    pure [limit | limit <- coreFailures updated, limit `notElem` coreFailures preludeContext]

-- | the core reads the program.
testRead :: Context -> (String, Text) -> IO ()
testRead preludeContext (label, source) = do
    limits <- unread preludeContext label source
    assert (null limits) (label ++ ": " ++ show limits)

{- | recursion on a variable that nested patterns of an earlier branch take apart. the core puts the variable
together again from its parts, over one or more constructors, and has to see that it is still smaller.
-}
recursions :: [(String, Text)]
recursions =
    [ ("a list of two before the recursion", "total :: List Nat -> Int\ntotal (x : (y : [])) = 0\ntotal (x : xs) = primIntAdd 2 (total xs)\ntotal _ = 3\n")
    , ("a list of three before the recursion", "total :: List Nat -> Int\ntotal (x : (y : (z : []))) = 0\ntotal (x : xs) = primIntAdd 2 (total xs)\ntotal _ = 3\n")
    , ("a number in the list before the recursion", "total :: List Int -> Int\ntotal (x : (0 : [])) = 0\ntotal (x : xs) = primIntAdd 2 (total xs)\ntotal _ = 3\n")
    , ("a text before the recursion", "total :: List Char -> Int\ntotal \"ab\" = 0\ntotal (x : xs) = primIntAdd 2 (total xs)\ntotal _ = 3\n")
    , ("a constructor in the list before the recursion", "total :: List (Maybe Nat) -> Int\ntotal (x : (Just Zero : [])) = 0\ntotal (x : xs) = primIntAdd 2 (total xs)\ntotal _ = 3\n")
    , ("two lists before the recursion on one", "total :: List Nat -> List Nat -> Int\ntotal (x : (y : [])) (z : []) = 0\ntotal (x : xs) ys = primIntAdd 2 (total xs ys)\ntotal _ _ = 3\n")
    , ("a tree with two subtrees", "data Tree = Leaf | Node Tree Nat Tree\n\ntotal :: Tree -> Int\ntotal (Node (Node Leaf Zero b) n Leaf) = 0\ntotal (Node l n r) = primIntAdd (total l) (total r)\ntotal Leaf = 1\n")
    , ("a vector, whose hidden length is written anew", "data Vec (a :: Type) :: Nat -> Type where\n    VNil :: Vec a Zero\n    VCons :: {n :: Nat} -> a -> Vec a n -> Vec a (Succ n)\n\ntotal :: {n :: Nat} -> Vec Nat n -> Int\ntotal (VCons Zero (VCons x VNil)) = 0\ntotal (VCons x xs) = primIntAdd 2 (total xs)\ntotal _ = 3\n")
    , ("a list in a match", "total :: List Nat -> Int\ntotal xs = case xs of { (x : (y : [])) -> 0; (x : ys) -> primIntAdd 1 (total ys); [] -> 1 }\n")
    ]

{- | the core alone computes the match and finds its errors. the body of the checked function is replaced by
that of another function, whose match gives another value for the input, and by a match with a result of
another type, which is written by hand.
-}
testCoreAlone :: Context -> Match -> IO ()
testCoreAlone preludeContext match = do
    checked <- checkText (matchLabel match) preludeContext (program match (matchResult match))
    other <- checkText (matchLabel match) preludeContext (definition match (matchWrong match))
    illTyped <- orFail (matchLabel match) (parseExpression ("\\(input :: " <> matchInput match <> ") -> case input of { _ | primIntEq 1 2 -> True; _ -> True }"))
    let judged body = verifyCoreContext checked{contextValues = Map.insert name body (contextValues checked)}
        name = Identifier "pick"
    assert (judged (Map.findWithDefault illTyped name (contextValues checked)) == Right ()) (matchLabel match ++ ": the core refuses the match")
    assert (isLeft (judged (Map.findWithDefault illTyped name (contextValues other)))) (matchLabel match ++ ": the core accepts another value")
    assert (isLeft (judged illTyped)) (matchLabel match ++ ": the core accepts a result of another type")

{- | a match whose guards may all fail has no last branch for the core, so the definition stays unread and is
never reported as wrong. the elaborator refuses such a match, so the term is written by hand.
-}
testUnread :: Context -> IO ()
testUnread preludeContext = do
    checked <- checkText "a function" preludeContext "pick :: Int -> Int\npick input = input\n"
    written <- orFail "a match whose guards may fail" (parseExpression "\\(input :: Int) -> case input of { n | primIntGt n 0 -> n }")
    missing <- orFail "a match that misses a case" (parseExpression "\\(input :: Int) -> case Just {Int} input of { Just 0 -> 1; Just n | primIntGt n 0 -> n }")
    uncovered <- checkText "a function on optional values" preludeContext "pick :: Maybe (Maybe Int) -> Int\npick input = 0\n"
    partly <- orFail "a match that misses a constructor" (parseExpression "\\(input :: Maybe (Maybe Int)) -> case input of { Just (Just n) -> n }")
    let limits = limitsWith checked written
        limitsWith context body = coreFailures context{contextValues = Map.insert (Identifier "pick") body (contextValues context)}
    assert (any (Text.isInfixOf "pick") (limitsWith checked missing)) "a nested match whose guards may fail is not reported as unread"
    assert (isLeft (verifyCoreContext uncovered{contextValues = Map.insert (Identifier "pick") partly (contextValues uncovered)})) "a match that misses a constructor is accepted"
    assert (any (Text.isInfixOf "pick") limits) ("a match whose guards may fail is not reported as unread: " ++ show limits)
