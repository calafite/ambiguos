{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-25

{- | equality up to the names of binders, and the renaming that a substitution does.

a pattern binds several variables at once. a comparison or a substitution that renames them one by one
can give the first one the number of the second, and then two different fields are one variable. the
numbers of stored binders are consecutive, so that is the ordinary case. every place that binds two
variables is tried here with every choice of small numbers for them.
-}
module AlphaEquivalenceTests (testAlphaEquivalence) where

import AST (CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), LocalId (..), Pattern (..), Statement (..), Visibility (..), localIdentifier)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text
import PatternMatch (compileClauses, noKnownGuard)
import ProbeSupport (assertProbes)
import Substitution (alphaEquivalent, substitute, substituteAll)
import Support (assert)
import TypeChecker (Context)

-- | run the checks of the comparison, of the substitution and of the elaborator.
testAlphaEquivalence :: Context -> IO ()
testAlphaEquivalence preludeContext = do
    mapM_ testPlace places
    mapM_ testSubstitution places
    mapM_ testHiding places
    testFreeAgainstBound
    testSeveralAtOnce
    testCompiledRows
    assertProbes preludeContext acceptedProbes refusedProbes

-- | a term that binds two variables at once around a body, given the two variables and the body.
type Place = (Identifier, Identifier) -> Expression -> Expression

-- | every form of the syntax that binds two variables, with its name.
places :: [(String, Place)]
places =
    [ ("two functions", \(first, second) body -> Lambda Explicit first Nothing (Lambda Explicit second Nothing body))
    , ("two function types", \(first, second) body -> Pi Explicit first subject (Pi Explicit second subject body))
    , ("two local values", \(first, second) body -> Let first Nothing subject (Let second Nothing subject body))
    , ("a pattern", \names body -> match (pair names) [GuardedRhs [] body] [])
    , ("a pattern with a hidden field", \(first, second) body -> match (PatCon (Identifier "Pair") [PatHidden first, PatVar second]) [GuardedRhs [] body] [])
    , ("a named pattern", \(first, second) body -> match (PatAs first (PatCon (Identifier "Just") [PatVar second])) [GuardedRhs [] body] [])
    , ("a pattern above a local definition", \names body -> match (pair names) [GuardedRhs [] (Variable local)] [Definition False local Nothing body])
    , ("a pattern guard", \names body -> match PatWild [GuardedRhs [PatGuard (pair names) subject] body] [])
    , ("a pattern guard before a guard", \names body -> match PatWild [GuardedRhs [PatGuard (pair names) subject, BoolGuard body] subject] [])
    , ("two pattern guards", \(first, second) body -> match PatWild [GuardedRhs [PatGuard (just first) subject, PatGuard (just second) subject] body] [])
    , ("two local definitions", \(first, second) body -> match PatWild [GuardedRhs [] body] [Definition False first Nothing subject, Definition False second Nothing subject])
    , ("a local clause", \names body -> match PatWild [GuardedRhs [] (Variable local)] [FunctionDefinition False local Nothing [Clause local [pair names] [GuardedRhs [] body] []]])
    , ("a pattern above a clause that binds a variable too", \(first, second) body -> match (just first) [GuardedRhs [] (Variable local)] [FunctionDefinition False local Nothing [Clause local [PatVar second] [GuardedRhs [] body] []]])
    , ("a local definition above a clause that binds a variable too", \(first, second) body -> match PatWild [GuardedRhs [] (Variable local)] [Definition False first Nothing subject, FunctionDefinition False local Nothing [Clause local [PatVar second] [GuardedRhs [] body] []]])
    , ("two arguments of a local clause", \(first, second) body -> match PatWild [GuardedRhs [] (Variable local)] [FunctionDefinition False local Nothing [Clause local [PatVar first, PatVar second] [GuardedRhs [] body] []]])
    ]
  where
    match pattern bodies locals = Case subject Nothing [CaseBranch pattern bodies locals]
    pair (first, second) = PatCon (Identifier "Pair") [PatVar first, PatVar second]
    just name = PatCon (Identifier "Just") [PatVar name]
    local = localIdentifier (LocalId 50) (Identifier "local")

-- | a term without variables of its own.
subject :: Expression
subject = Variable (Identifier "subject")

-- | a variable with a number.
numbered :: Integer -> Identifier
numbered number = localIdentifier (LocalId number) (Identifier "v")

-- | every pair of different variables with small numbers, the ones that stored binders have.
pairs :: [(Identifier, Identifier)]
pairs = [(numbered first, numbered second) | first <- [-5 .. -1], second <- [-5 .. -1], first /= second]

-- | the first and the second variable of a place stay apart for every choice of names on the two sides.
testPlace :: (String, Place) -> IO ()
testPlace (label, place) = do
    assert (and [alphaEquivalent (firstOf left) (firstOf right) && alphaEquivalent (secondOf left) (secondOf right) | left <- pairs, right <- pairs]) (label ++ ": the names of the binders matter")
    assert (not (or [alphaEquivalent (firstOf left) (secondOf right) || alphaEquivalent (secondOf left) (firstOf right) | left <- pairs, right <- pairs])) (label ++ ": two variables are taken for one")
  where
    firstOf names = place names (Variable (fst names))
    secondOf names = place names (Variable (snd names))

{- | a substitution means the same whatever the binders are called. the replacement mentions the names of the
binders as free variables, so the binders have to be renamed, and far numbers need no renaming.
-}
testSubstitution :: (String, Place) -> IO ()
testSubstitution (label, place) =
    assert (and [alphaEquivalent (substituted names chosen used) (substituted far chosen used) | names <- pairs, chosen <- [fst, snd], used <- replacements names]) (label ++ ": a substitution mixes two variables")
  where
    target = numbered 60
    far = (numbered 70, numbered 71)
    replacements (first, second) = [Variable first, Variable second, Application Explicit (Variable first) (Variable second)]
    substituted names chosen replacement = substitute target replacement (place names (Application Explicit (Variable (chosen names)) (Variable target)))

-- | a binder hides an outer variable of its name, so nothing is put in for its own uses.
testHiding :: (String, Place) -> IO ()
testHiding (label, place) =
    assert (and [substitute (chosen names) (Variable (numbered 9)) (bound names chosen) == bound names chosen | names <- pairs, chosen <- [fst, snd]]) (label ++ ": a bound variable is replaced")
  where
    bound names chosen = place names (Variable (chosen names))

-- | a free variable is never the bound one of the other side, also when they have one name.
testFreeAgainstBound :: IO ()
testFreeAgainstBound = do
    assert (not (alphaEquivalent (function 1 2) (function 2 2)) && not (alphaEquivalent (function 2 2) (function 1 2))) "a free variable is taken for a bound one"
    assert (not (alphaEquivalent (function 1 2) (function 2 1))) "two free variables are taken for one"
    assert (alphaEquivalent (function 1 3) (function 2 3)) "one free variable below two binders is taken for two"
  where
    function binder used = Lambda Explicit (numbered binder) Nothing (Variable (numbered used))

-- | several variables are replaced in one pass, so what is put in for one is not searched for another.
testSeveralAtOnce :: IO ()
testSeveralAtOnce = do
    assert (substituteAll swap (applied 1 2) == applied 2 1) "two variables are not exchanged"
    assert (alphaEquivalent (substituteAll swap (below 1 (applied 1 2))) (below 8 (applied 8 1))) "a binder does not hide one of the variables"
    assert (alphaEquivalent (substituteAll swap (below 9 (applied 1 2))) (below 8 (applied 2 1))) "two variables are not exchanged below a binder"
    assert (alphaEquivalent (substituteAll (Map.fromList [(numbered 1, Variable (numbered 9)), (numbered 2, subject)]) (below 9 (applied 1 9))) (below 8 (applied 9 8))) "a binder captures one of the expressions"
  where
    swap = Map.fromList [(numbered 1, Variable (numbered 2)), (numbered 2, Variable (numbered 1))]
    applied function argument = Application Explicit (Variable (numbered function)) (Variable (numbered argument))
    below binder = Lambda Explicit (numbered binder) Nothing

{- | the compiler of clauses gives the field of a constructor a new variable, which no binder of the row may
capture, and none that a guard or a local clause binds below it.
-}
testCompiledRows :: IO ()
testCompiledRows = mapM_ compiled rows
  where
    field = numbered (-5)
    function = Identifier "function"
    local = localIdentifier (LocalId 50) (Identifier "local")
    row inner = Clause function [PatCon (Identifier "Just") [PatVar field]] inner
    rows =
        [ ("a local clause", \name -> row [GuardedRhs [] (Variable local)] [FunctionDefinition False local Nothing [Clause local [PatVar name] [GuardedRhs [] (Variable field)] []]])
        , ("a pattern guard", \name -> row [GuardedRhs [PatGuard (PatCon (Identifier "Just") [PatVar name]) subject] (Variable field)] [])
        , ("a local definition", \name -> row [GuardedRhs [] (Variable field)] [Definition False name Nothing subject])
        , ("a function", \name -> row [GuardedRhs [] (Lambda Explicit name Nothing (Variable field))] [])
        , ("a local definition above a later row", \name -> row [GuardedRhs [BoolGuard subject] subject] [Definition False name Nothing subject])
        , ("a pattern guard above a later row", \name -> row [GuardedRhs [PatGuard (PatCon (Identifier "Just") [PatVar name]) subject, BoolGuard subject] subject] [])
        ]
    later = row [GuardedRhs [] (Variable field)] []
    compiled (label, clause) =
        assert (and [alphaEquivalent (compileClauses noKnownGuard Nothing [clause (numbered number), later]) (compileClauses noKnownGuard Nothing [clause (numbered (-60)), later]) | number <- [-9 .. -6]]) (label ++ ": a compiled row depends on the names of its binders")

-- | functions that take one field of a pair, after some arguments that they do not use.
taking :: Text -> Text -> Int -> Text
taking name field unused =
    Text.unlines
        [ name <> " :: " <> Text.replicate unused "Nat -> " <> "Pair Nat Nat -> Nat"
        , name <> " " <> Text.replicate unused "_ " <> "p = case p of { Pair a b -> " <> field <> " }"
        , ""
        ]

-- | an equation between two of these functions on every pair.
sameField :: Int -> Int -> Text
sameField left right =
    Text.unlines
        [ "same :: (p :: Pair Nat Nat) -> Id Nat (left " <> Text.replicate left "Zero " <> "p) (right " <> Text.replicate right "Zero " <> "p)"
        , "same p = Refl"
        ]

-- | the same field is equal to itself, whatever numbers its variable has in the two definitions.
acceptedProbes :: [(String, Text)]
acceptedProbes = [("the first field with " ++ show left ++ " and " ++ show right ++ " unused arguments", taking "left" "a" left <> taking "right" "a" right <> sameField left right) | (left, right) <- unusedCounts]

-- | the first field of a pair is not the second one.
refusedProbes :: [(String, Text, Text)]
refusedProbes = [("two fields with " ++ show left ++ " and " ++ show right ++ " unused arguments", taking "left" "a" left <> taking "right" "b" right <> sameField left right, "Type mismatch") | (left, right) <- unusedCounts]

-- | the numbers of unused arguments on the two sides.
unusedCounts :: [(Int, Int)]
unusedCounts = [(left, right) | left <- [0 .. 4], right <- [0 .. 4]]
