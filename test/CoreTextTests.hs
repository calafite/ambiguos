{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-26

{- | a text literal is the list of its characters for the core, also in a match on the constructors of lists.

the elaborator packs a list of known characters into a text, so the core meets a text wherever a program
builds such a list. a match on it takes the branch of the constructor that the text stands for, and a text
is equal to a cell when its first character and its rest are.
-}
module CoreTextTests (testCoreText) where

import AST (Literal (..), PrimType (..), Visibility (..))
import Core.Check (convertible, infer)
import Core.Syntax (CaseAlt (..), GlobalEnv (..), GlobalRef (..), Term (..), emptyGlobalEnv)
import Core.Term (applyMany)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import ProbeSupport (assertProbes)
import StandardData (ident, standardData, standardDataOrder)
import Support (assert)
import TypeChecker (Context)

-- | run the checks of the core alone and of both checkers.
testCoreText :: Context -> IO ()
testCoreText preludeContext = do
    mapM_ testMatch matches
    mapM_ (\(label, left, right) -> assert (same left right && same right left) (label ++ ": two forms of one list differ")) equal
    mapM_ (\(label, left, right) -> assert (not (same left right) && not (same right left)) (label ++ ": two lists are taken for one")) different
    assertProbes preludeContext acceptedProbes refusedProbes
  where
    same left right = convertible environment left right == Right True

-- | an environment with the standard datatypes and a definition that a comparison has to unfold and run.
environment :: GlobalEnv
environment =
    emptyGlobalEnv
        { globalDataDeclarations = standardData
        , globalDataConstructorOrder = standardDataOrder
        , globalDefinitions = Map.singleton (ident "later") (matching (text "x") (text "b") (text ""))
        , globalTypes = Map.singleton (ident "later") characters
        }

-- | the type of lists of characters.
characters :: Term
characters = Application Explicit (Global (DataRef (ident "List"))) (PrimitiveType PTChar)

-- | a text literal.
text :: Text -> Term
text = Literal . LitString

-- | the empty list of characters.
nil :: Term
nil = constructor "[]" []

-- | a cell of a list of characters.
cell :: Term -> Term -> Term
cell first rest = constructor ":" [first, rest]

-- | a constructor of lists at the type of characters.
constructor :: String -> [Term] -> Term
constructor name fields = applyMany (Global (ConstructorRef (ident "List") (ident name))) ((Implicit, PrimitiveType PTChar) : [(Explicit, field) | field <- fields])

-- | a match on a list of characters with one branch for each constructor. the second branch has the fields as its two innermost variables.
matching :: Term -> Term -> Term -> Term
matching list cellBody emptyBody =
    Case list (Lambda Explicit characters characters) [ConstructorAlt (ConstructorRef (ident "List") (ident "[]")) 0 emptyBody, ConstructorAlt (ConstructorRef (ident "List") (ident ":")) 2 cellBody]

-- | a label, a match on a text and what it computes to.
matches :: [(String, Term, Term)]
matches =
    [ ("an empty text", matching (text "") (text "cell") (text "empty"), text "empty")
    , ("a text", matching (text "ab") (text "cell") (text "empty"), text "cell")
    , ("the first character of a text", matching (text "ab") (cell (Bound 1) nil) (text "empty"), text "a")
    , ("the rest of a text", matching (text "ab") (Bound 0) (text "empty"), text "b")
    , ("the rest of one character", matching (text "a") (Bound 0) (text "empty"), text "")
    ]

-- | a match on a text has a type and computes to the branch of its constructor, and to nothing else.
testMatch :: (String, Term, Term) -> IO ()
testMatch (label, term, result) = do
    assert (either (const False) (\ty -> convertible environment ty characters == Right True) (infer environment [] term)) (label ++ ": the match has no type")
    assert (convertible environment term result == Right True) (label ++ ": the match does not compute")
    assert (convertible environment term (text "other") == Right False) (label ++ ": the match computes to anything")

-- | two forms of one list.
equal :: [(String, Term, Term)]
equal =
    [ ("the empty list", text "", nil)
    , ("a cell of literals", text "ab", cell (Literal (LitChar 'a')) (text "b"))
    , ("a cell whose rest has to run", text "ab", cell (Literal (LitChar 'a')) (Global (DefinitionRef (ident "later"))))
    , ("a cell whose first character has to run", text "ab", cell (Case (text "x") (Lambda Explicit characters (PrimitiveType PTChar)) [LiteralAlt (LitString "x") (Literal (LitChar 'a')), DefaultAlt (Literal (LitChar 'c'))]) (text "b"))
    ]

-- | lists that differ, or that may differ.
different :: [(String, Term, Term)]
different =
    [ ("a text and the empty list", text "ab", nil)
    , ("another first character", text "ab", cell (Literal (LitChar 'c')) (text "b"))
    , ("another rest", text "ab", cell (Literal (LitChar 'a')) (text "c"))
    , ("a longer list", text "a", cell (Literal (LitChar 'a')) (text "a"))
    , ("an unknown first character", text "ab", cell (Bound 0) (text "b"))
    , ("an unknown rest", text "ab", cell (Literal (LitChar 'a')) (Bound 0))
    , ("the empty text and a cell", text "", cell (Bound 0) (Bound 1))
    ]

-- | a function that tells the empty list from a cell, and the first characters of lists.
functions :: Text
functions = "size :: List Char -> Nat\nsize [] = Zero\nsize (c : rest) = Succ Zero\n\nfirst :: List Char -> Char\nfirst [] = 'z'\nfirst (c : rest) = c\n\n"

-- | equations that hold by computation on a text.
acceptedProbes :: [(String, Text)]
acceptedProbes =
    [ ("a match on a text", functions <> "ok :: Id Nat (size \"a\") (Succ Zero)\nok = Refl\n")
    , ("a match on a list of characters", functions <> "ok :: Id Nat (size ('a' : [])) (Succ Zero)\nok = Refl\n")
    , ("a match on the empty text", functions <> "ok :: Id Nat (size \"\") Zero\nok = Refl\n")
    , ("the first character", functions <> "ok :: Id Char (first \"ab\") 'a'\nok = Refl\n")
    , ("the length of a text", "ok :: Id Int (length \"ab\") 2\nok = Refl\n")
    ]

-- | equations that do not.
refusedProbes :: [(String, Text, Text)]
refusedProbes =
    [ ("a match on a text with the other branch", functions <> "bad :: Id Nat (size \"a\") Zero\nbad = Refl\n", "Type mismatch")
    , ("another first character", functions <> "bad :: Id Char (first \"ab\") 'b'\nbad = Refl\n", "Type mismatch")
    ]
