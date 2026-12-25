{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-25

{- | a match on a value that is not known yet does not choose a branch.

a pattern fails to match only when the value shows another constructor or another literal. a primitive
operation on a variable, a metavariable and a hole show nothing, so the match waits, and a wildcard
after the pattern is not taken. a term that computes to the wildcard would be equal to it for every
value of the variable, also for one where the pattern matches.
-}
module StuckMatchTests (testStuckMatches) where

import AST (CaseBranch (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), Literal (..), Pattern (..), PrimOp (..), PrimType (..), Visibility (..))
import Data.Either (isLeft)
import Data.Maybe (isNothing)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation (Environment, Value (..), emptyEnvironment, insertVar, normalize)
import Evaluation.Strict (StrictValue (..), evalStrictClosed)
import ProbeSupport (assertProbes, checkText)
import Support (assert)
import TypeChecker (Context)

-- | run the checks of the evaluators and of the elaborator.
testStuckMatches :: Context -> IO ()
testStuckMatches preludeContext = do
    mapM_ testUnknown [(value, pattern) | value <- unknownValues, pattern <- patterns]
    mapM_ testPartlyKnown partlyKnown
    mapM_ testKnown known
    testRun
    mapM_ (\program -> checkText (programLabel program) preludeContext (equationFor program "pick x")) programs
    assertProbes preludeContext acceptedProbes refusedProbes

-- | a match with one branch for a pattern and a wildcard after it.
matching :: Pattern -> Expression -> Expression
matching pattern value = Case value Nothing [plain pattern (Literal (LitInt 1)), plain PatWild (Literal (LitInt 2))]

-- | the same question asked by a guard.
guarding :: Pattern -> Expression -> Expression
guarding pattern value =
    Case (Literal (LitInt 0)) Nothing [CaseBranch PatWild [GuardedRhs [PatGuard pattern value] (Literal (LitInt 1)), GuardedRhs [] (Literal (LitInt 2))] []]

-- | a branch without guards and local definitions.
plain :: Pattern -> Expression -> CaseBranch
plain pattern body = CaseBranch pattern [GuardedRhs [] body] []

-- | the number of the branch that is taken, if one is.
taken :: Expression -> Maybe Integer
taken term = case normalize constructors term of
    Literal (LitInt number) -> Just number
    _ -> Nothing

-- | the constructors that the values below use.
constructors :: Environment
constructors = foldr (\name -> insertVar name (VCon name [])) emptyEnvironment [Identifier name | name <- ["True", "False", "Just", "Pair", "[]", ":", "Unit"]]

-- | a free variable.
variable :: Text -> Expression
variable = Variable . Identifier

-- | an application to explicit arguments.
apply :: Expression -> [Expression] -> Expression
apply = foldl (Application Explicit)

-- | values that show neither a constructor nor a literal.
unknownValues :: [(String, Expression)]
unknownValues =
    [ ("a variable", variable "x")
    , ("a call of a variable", apply (variable "f") [Literal (LitInt 0)])
    , ("a comparison", apply (PrimOp IntEq) [variable "x", Literal (LitInt 0)])
    , ("a sum", apply (PrimOp IntAdd) [variable "x", Literal (LitInt 1)])
    , ("a division by zero", apply (PrimOp IntDiv) [Literal (LitInt 1), Literal (LitInt 0)])
    , ("an appended text", apply (PrimOp StringAppend) [variable "x", Literal (LitString "a")])
    , ("a character from a number", apply (PrimOp IntToChar) [variable "x"])
    , ("a repeated step", apply (PrimOp IntFold) [PrimType PTInt, variable "x", Literal (LitInt 0), variable "f"])
    , ("an element of an array", apply (PrimOp ArrayGet) [PrimType PTInt, variable "x", Literal (LitInt 0)])
    , ("an element outside an array", apply (PrimOp ArrayGet) [PrimType PTInt, apply (PrimOp ArrayNew) [PrimType PTInt, Literal (LitInt 1), Literal (LitInt 5)], Literal (LitInt 3)])
    , ("a hole", Hole Nothing)
    , ("a metavariable", MetaVar 0)
    ]

-- | one pattern of every form that asks something.
patterns :: [(String, Pattern)]
patterns =
    [ ("a constructor", constant "True")
    , ("a constructor with a field", PatCon (Identifier "Just") [PatWild])
    , ("reflexivity", constant "Refl")
    , ("a number", PatLit (LitInt 0))
    , ("a character", PatLit (LitChar 'a'))
    , ("a text", PatLit (LitString "a"))
    , ("an empty text", PatLit (LitString ""))
    , ("the unit", PatTuple [])
    , ("a pair", PatTuple [PatWild, PatWild])
    , ("a triple", PatTuple [PatWild, PatWild, PatWild])
    , ("an empty list", PatList [])
    , ("a list", PatList [PatWild])
    , ("a named constructor", PatAs (Identifier "whole") (constant "True"))
    ]

-- | a constructor pattern without fields.
constant :: Text -> Pattern
constant name = PatCon (Identifier name) []

-- | an unknown value takes neither the branch nor the wildcard, in a match and in a guard.
testUnknown :: ((String, Expression), (String, Pattern)) -> IO ()
testUnknown ((valueLabel, value), (patternLabel, pattern)) = do
    assert (isNothing (taken (matching pattern value))) (valueLabel ++ " is matched against " ++ patternLabel)
    assert (isNothing (taken (guarding pattern value))) (valueLabel ++ " is matched against " ++ patternLabel ++ " in a guard")

-- | values that show a constructor above something unknown.
partlyKnown :: [(String, Pattern, Expression)]
partlyKnown =
    [ ("an unknown field", PatCon (Identifier "Just") [PatLit (LitInt 0)], apply (variable "Just") [unknown])
    , ("an unknown first component", PatTuple [PatLit (LitInt 0), PatWild], apply (variable "Pair") [unknown, unknown])
    , ("an unknown second component", PatTuple [PatWild, PatLit (LitInt 0)], apply (variable "Pair") [unknown, unknown])
    , ("an unknown first character", PatLit (LitString "a"), apply (variable ":") [apply (PrimOp IntToChar) [variable "x"], variable "[]"])
    , ("an unknown rest of a text", PatLit (LitString "ab"), apply (variable ":") [Literal (LitChar 'a'), apply (PrimOp StringAppend) [variable "x", Literal (LitString "b")]])
    ]
  where
    unknown = apply (PrimOp IntAdd) [variable "x", Literal (LitInt 1)]

-- | a match that reaches the unknown part takes no branch.
testPartlyKnown :: (String, Pattern, Expression) -> IO ()
testPartlyKnown (label, pattern, value) = assert (isNothing (taken (matching pattern value))) (label ++ " is read")

-- | a match on a known value takes a branch, and a wildcard after another constructor or literal is taken.
known :: [(String, Pattern, Expression, Integer)]
known =
    [ ("a number", PatLit (LitInt 0), Literal (LitInt 0), 1)
    , ("another number", PatLit (LitInt 0), Literal (LitInt 3), 2)
    , ("another character", PatLit (LitChar 'a'), Literal (LitChar 'b'), 2)
    , ("a text", PatLit (LitString "ab"), Literal (LitString "ab"), 1)
    , ("a longer text", PatLit (LitString "a"), Literal (LitString "ab"), 2)
    , ("a text with another first character and an unknown rest", PatLit (LitString "ab"), apply (variable ":") [Literal (LitChar 'c'), variable "x"], 2)
    , ("a text that is not empty", PatList [], Literal (LitString "a"), 2)
    , ("an empty text", PatList [PatWild], Literal (LitString ""), 2)
    , ("a comparison", constant "True", apply (PrimOp IntEq) [Literal (LitInt 1), Literal (LitInt 1)], 1)
    , ("a comparison that fails", constant "True", apply (PrimOp IntEq) [Literal (LitInt 1), Literal (LitInt 2)], 2)
    ]

-- | the branch of a known value.
testKnown :: (String, Pattern, Expression, Integer) -> IO ()
testKnown (label, pattern, value, branch) = assert (taken (matching pattern value) == Just branch) (label ++ " takes another branch: " ++ show (taken (matching pattern value)))

{- | a run stops at a value that a pattern cannot read, and never goes on to the next branch.
a text pattern reads its characters one by one, so it stops at a character that was erased.
-}
testRun :: IO ()
testRun = do
    assert (and [isLeft (run pattern unreadable) | (_, pattern) <- patterns]) "a run takes the wildcard for a value that it cannot read"
    assert (isLeft (run (PatLit (LitString "ab")) (cell (character 'a') (cell unreadable (variable "[]"))))) "a run skips a character that it cannot read"
    assert (either (const False) ((== SValLit (LitInt 2)) . fst) (run (PatLit (LitString "ab")) (cell (character 'c') (cell unreadable (variable "[]"))))) "a run reads further than the first character that differs"
    assert (either (const False) ((== SValLit (LitInt 1)) . fst) (run (PatLit (LitString "ab")) (cell (character 'a') (Literal (LitString "b"))))) "a run does not match a text built from characters"
  where
    run pattern value = evalStrictClosed 1000 Map.empty (Set.fromList [Identifier "Just"]) (matching pattern value)
    unreadable = Lambda Explicit (Identifier "x") Nothing (variable "x")
    character = Literal . LitChar
    cell first rest = apply (variable ":") [first, rest]

-- | a function with a match on something unknown, and the equation with the wildcard.
data Program = Program
    { programLabel :: String
    , programInput :: Text
    , programBody :: Text
    , programReadable :: Bool
    }

-- | programs whose match waits for the value of a variable, with those that the core can read.
programs :: [Program]
programs =
    [ Program "a comparison" "Int" "case primIntEq x 0 of { True -> Zero; _ -> Succ Zero }" True
    , Program "a sum" "Int" "case primIntAdd x 1 of { 0 -> Zero; _ -> Succ Zero }" True
    , Program "an appended text" "List Char" "case primStringAppend x \"b\" of { \"ab\" -> Zero; _ -> Succ Zero }" False
    , Program "an appended list" "List Char" "case primStringAppend x \"b\" of { c : d : rest -> Zero; _ -> Succ Zero }" False
    , Program "a character" "Int" "case primIntToChar x of { 'a' -> Zero; _ -> Succ Zero }" True
    , Program "a character in a text" "Int" "case primIntToChar x : [] of { \"a\" -> Zero; _ -> Succ Zero }" False
    , Program "a repeated step" "Int" "case primIntFold x True (\\i b -> False) of { True -> Zero; _ -> Succ Zero }" True
    , Program "a repeated step on pairs" "Int" "case primIntFold x (Pair Zero Zero) (\\i p -> Pair (Succ Zero) Zero) of { Pair (Zero) n -> Zero; _ -> Succ Zero }" False
    , Program "a guard" "Int" "case x of { _ | True <- primIntEq x 0 -> Zero; _ -> Succ Zero }" False
    , Program "a field" "Int" "case Just (primIntEq x 0) of { Just True -> Zero; _ -> Succ Zero }" False
    ]

-- | the text of a program with an equation between its value and a number for every input.
equationFor :: Program -> Text -> Text
equationFor program value =
    Text.unlines
        [ "pick :: " <> programInput program <> " -> Nat"
        , "pick x = " <> programBody program
        , ""
        , "same :: (x :: " <> programInput program <> ") -> Id Nat (pick x) (" <> value <> ")"
        , "same x = Refl"
        ]

-- | such a function is equal to itself, so the match is compared and not refused.
acceptedProbes :: [(String, Text)]
acceptedProbes = [(programLabel program, equationFor program "pick x") | program <- programs, programReadable program]

-- | it is equal neither to the branch nor to the wildcard.
refusedProbes :: [(String, Text, Text)]
refusedProbes =
    ("a quotient that rounds down", "same :: (x :: Int) -> Id Int (quot x 3) (primIntDiv x 3)\nsame x = Refl\n", "Type mismatch")
        : [(programLabel program ++ " and " ++ Text.unpack value, equationFor program value, "Type mismatch") | program <- programs, value <- ["Zero", "Succ Zero"]]
