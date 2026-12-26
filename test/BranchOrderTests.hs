{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-25

{- | the first branch of a match that fits is the one that counts.

a branch after a wildcard can never run, and neither can a second branch for the same constructor or
literal. the elaborator, the strict evaluator behind byRun and the core must all read a match so,
because a recorded run is a fact for the core: two readings of one match prove a false equation. the
lowering and the rules of the core are also tried on terms that the elaborator would have cut.
-}
module BranchOrderTests (testBranchOrder) where

import AST (Identifier (..), Literal (..), PrimType (..), Visibility (..))
import Core.Check (convertible, infer)
import Core.Error (CoreError (..))
import Core.Gate (verifyCoreContext)
import Core.Syntax (CaseAlt (..), Term (..), emptyGlobalEnv)
import qualified Data.List as List
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text
import Parser (parseExpression)
import ProbeSupport (assertProbes, checkText)
import Support (assert, orFail)
import TypeChecker (Context (..))

-- | run the probes of the elaborator, of the lowering and of the core rules.
testBranchOrder :: Context -> IO ()
testBranchOrder preludeContext = do
    assertProbes preludeContext acceptedProbes refusedProbes
    _ <- checkText "a guarded wildcard before the constructors" preludeContext guardedFirst
    mapM_ (testStored preludeContext) matches
    mapM_ (testLowering preludeContext) loweredMatches
    testDefaultPosition

-- | a match over a type, the value it is applied to, the result of the first fitting branch and that of a later one.
data Match = Match
    { matchLabel :: String
    , matchInput :: Text
    , matchBranches :: Text
    , matchArgument :: Text
    , matchResult :: Text
    , matchLater :: Text
    }

-- | matches where a branch stands before one that fits as well.
matches :: [Match]
matches =
    [ Match "a wildcard before the constructors" "Bool" "_ -> 10; True -> 20; False -> 30" "True" "10" "20"
    , Match "a variable before the constructors" "Bool" "x -> 10; True -> 20; False -> 30" "False" "10" "30"
    , Match "a wildcard between the constructors" "Bool" "True -> 10; _ -> 20; False -> 30" "False" "20" "30"
    , Match "a wildcard before the literals" "Int" "_ -> 10; 1 -> 20" "1" "10" "20"
    , Match "a wildcard between the literals" "Int" "0 -> 10; _ -> 20; 1 -> 30" "1" "20" "30"
    , Match "a variable between the literals" "Int" "0 -> 10; x -> 20; 1 -> 30" "1" "20" "30"
    , Match "two branches for one constructor" "Bool" "True -> 10; True -> 20; False -> 30" "True" "10" "20"
    , Match "two branches for one literal" "Int" "1 -> 10; 1 -> 20; _ -> 30" "1" "10" "20"
    , Match "two wildcards" "Int" "_ -> 10; _ -> 20" "1" "10" "20"
    , Match "two branches for one constructor with a field" "Maybe Int" "Nothing -> 10; Just x -> x; Just y -> 20" "(Just 1)" "1" "20"
    , Match "a wildcard before reflexivity" "Id Int 1 1" "_ -> 10; Refl -> 20" "(Refl Int 1)" "10" "20"
    ]

{- | matches where a name stands beside a literal or another name. the pattern below the name still has to
fit, and every branch can run.
-}
namedMatches :: [Match]
namedMatches =
    [ Match "a named literal" "Int" "whole@1 -> 10; _ -> 20" "5" "20" "10"
    , Match "a named literal at its own value" "Int" "whole@1 -> primIntAdd whole 9; _ -> 20" "1" "10" "20"
    , Match "a named literal after the same literal" "Int" "1 -> 10; whole@1 -> 20; _ -> 30" "5" "30" "20"
    , Match "a literal with two names" "Int" "whole@(same@1) -> primIntAdd whole same; _ -> 20" "1" "2" "20"
    , Match "a variable with another name" "Int" "0 -> 10; whole@same -> primIntAdd whole same" "4" "8" "10"
    ]

-- | the first fitting branch gives the value, for the type checkers and for a run.
acceptedProbes :: [(String, Text)]
acceptedProbes =
    [ (matchLabel match, definition match <> equation match (matchResult match) <> run match (matchResult match))
    | match <- matches ++ namedMatches
    ]

-- | a later branch never does, and a branch that cannot run is checked like any other.
refusedProbes :: [(String, Text, Text)]
refusedProbes =
    [(matchLabel match, definition match <> equation match (matchLater match), "Type mismatch") | match <- matches ++ namedMatches]
        ++ [(matchLabel match ++ " in a run", definition match <> run match (matchLater match), "did not evaluate to True") | match <- matches ++ namedMatches]
        ++ [ ("a wrong body after a wildcard", "pick :: Bool -> Int\npick b = case b of { _ -> 10; True -> Zero }\n", "Type mismatch")
           , ("a named literal of another type", "pick :: Int -> Int\npick n = case n of { whole@'a' -> 10; _ -> 20 }\n", "Type mismatch")
           , ("a named constructor on a number", "pick :: Int -> Int\npick n = case n of { whole@Zero -> 10; _ -> 20 }\n", "non-data type")
           , ("only a named literal", "pick :: Int -> Int\npick n = case n of { whole@1 -> 10 }\n", "Non-exhaustive")
           , ("a wrong body after the same literal", "pick :: Int -> Int\npick n = case n of { 1 -> 10; 1 -> Zero; _ -> 20 }\n", "Type mismatch")
           ]

-- | the function that makes a match.
definition :: Match -> Text
definition match = Text.unlines ["pick :: " <> matchInput match <> " -> Int", "pick input = case input of { " <> matchBranches match <> " }", ""]

-- | an equation between the value of the match and a number, which holds by computation or not at all.
equation :: Match -> Text -> Text
equation match value = Text.unlines ["value :: Id Int (pick " <> matchArgument match <> ") " <> value, "value = Refl Int " <> value, ""]

-- | the same equation through a run.
run :: Match -> Text -> Text
run match value = Text.unlines ["ran :: Id Bool (primIntEq (pick " <> matchArgument match <> ") " <> value <> ") True", "ran = byRun (primIntEq (pick " <> matchArgument match <> ") " <> value <> ")"]

-- | a wildcard with a guard fits only sometimes, so the branches after it are kept, and it is kept before them.
guardedFirst :: Text
guardedFirst =
    Text.unlines
        [ "pick :: Bool -> Bool -> Int"
        , "pick flag b = case b of { _ | flag -> 10; True -> 20; False -> 30; _ -> 40 }"
        , ""
        , "first :: Id Int (pick True True) 10"
        , "first = Refl Int 10"
        , ""
        , "second :: Id Int (pick False True) 20"
        , "second = Refl Int 20"
        ]

-- | the matches whose branches the lowering has to order by itself.
loweredMatches :: [Match]
loweredMatches = [match | match <- matches ++ namedMatches, matchInput match `elem` ["Bool", "Int"], matchLabel match `notElem` ["two branches for one constructor", "two branches for one literal", "a named literal after the same literal"]]

{- | the elaborator keeps no branch that can never run. the number of a hidden branch occurs nowhere else in
the match, so it is not found in the stored definition.
-}
testStored :: Context -> Match -> IO ()
testStored preludeContext match = do
    checked <- checkText (matchLabel match) preludeContext (definition match)
    let stored = maybe "" show (Map.lookup (Identifier "pick") (contextValues checked))
        number value = "LitInt " ++ Text.unpack value ++ ")"
    assert (number (matchResult match) `List.isInfixOf` stored || matchResult match == "1") (matchLabel match ++ ": the branch that runs is not stored")
    assert (not (number (matchLater match) `List.isInfixOf` stored)) (matchLabel match ++ ": a branch that never runs is stored")

{- | the core reads a stored match in the written order when the elaborator did not cut it. the body of a
checked definition is replaced by the text of the match, and the equation is judged by the core alone.
-}
testLowering :: Context -> Match -> IO ()
testLowering preludeContext match = do
    checked <- checkText (matchLabel match) preludeContext (definition match <> equation match (matchResult match))
    written <- orFail (matchLabel match) (parseExpression ("\\(input :: " <> matchInput match <> ") -> case input of { " <> matchBranches match <> " }"))
    let replaced = checked{contextValues = Map.insert (Identifier "pick") written (contextValues checked)}
    assert (verifyCoreContext replaced == Right ()) (matchLabel match ++ ": the core reads another branch: " ++ show (verifyCoreContext replaced))

-- | in a term of the core a default is the last alternative, so its place never matters.
testDefaultPosition :: IO ()
testDefaultPosition = do
    assert (infer emptyGlobalEnv [] (match [atOne, other]) == Right (Application Explicit motive (number 1))) "a default at the end is refused"
    assert (infer emptyGlobalEnv [] (match [other, atOne]) == Left MisplacedDefaultAlternative) "a default before a literal has a type"
    assert (convertible emptyGlobalEnv (match [atOne, other]) (number 30) == Right True) "a literal before the default does not compute"
    assert (convertible emptyGlobalEnv (match [other, atOne]) (number 30) /= Right True) "a literal after the default is read"
  where
    number = Literal . LitInt
    motive = Lambda Explicit (PrimitiveType PTInt) (PrimitiveType PTInt)
    match = Case (number 1) motive
    atOne = LiteralAlt (LitInt 1) (number 30)
    other = DefaultAlt (number 20)
