{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-25

{- | the core reads a match without branches on the empty type.

such a match is the eliminator of the empty type at the type of the match. it has a value of any type,
so the core has to refuse the same match on every other type.
-}
module CoreVoidCaseTests (testCoreVoidCase) where

import AST (Identifier (..))
import Core.Gate (coreFailures, verifyCoreContext)
import Data.Either (isLeft)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import Parser (parseExpression)
import ProbeSupport (assertProbes, checkText)
import Support (assert, orFail)
import TypeChecker (Context (..))

-- | run the checks of both checkers, of what stays unread and of the core alone.
testCoreVoidCase :: Context -> IO ()
testCoreVoidCase preludeContext = do
    assertProbes preludeContext acceptedProbes refusedProbes
    mapM_ testRead acceptedProbes
    mapM_ testCoreAlone [("Void", True), ("Nat", False), ("Unit", False), ("Int", False), ("(Id Nat Zero Zero)", False), ("(Void -> Void)", False)]
  where
    testRead (label, source) = do
        updated <- checkText label preludeContext source
        let limits = filter (`notElem` coreFailures preludeContext) (coreFailures updated)
        assert (null limits) (label ++ ": " ++ show limits)
    testCoreAlone (input, valid) = do
        checked <- checkText "a function" preludeContext ("pick :: " <> input <> " -> Nat\npick input = Zero\n")
        written <- orFail "a match without branches" (parseExpression ("\\(input :: " <> input <> ") -> case input of {}"))
        let answer = verifyCoreContext checked{contextValues = Map.insert (Identifier "pick") written (contextValues checked)}
        assert (isLeft answer /= valid) ("a match without branches on " ++ show input ++ ": " ++ show answer)

-- | matches on the empty type with results of several kinds, on a variable and on a call.
acceptedProbes :: [(String, Text)]
acceptedProbes =
    [ ("a match on a variable", "never :: Void -> Nat\nnever v = case v of {}\n")
    , ("a match on a call", "never :: (Nat -> Void) -> Nat\nnever f = case f Zero of {}\n")
    , ("a result that mentions the value", "never :: (v :: Void) -> Id Void v v\nnever v = case v of {}\n")
    , ("a proposition", "never :: Void -> (n :: Nat) -> Id Nat n Zero\nnever v n = case v of {}\n")
    , ("an empty datatype of the program", "data Empty :: Type where {}\n\nnever :: Empty -> Nat\nnever v = case v of {}\n")
    , ("a type", "Never :: Void -> Type\nNever v = case v of {}\n")
    , ("a branch of another match", "never :: Maybe Void -> Nat\nnever m = case m of { Just v -> case v of {}; Nothing -> Zero }\n")
    , ("a refutation that is used", "never :: Id Bool True False -> Void\nnever p = J Bool True (\\b q -> case b of { True -> Unit; False -> Void }) unit False p\n\nuse :: Id Bool True False -> Nat\nuse p = case never p of {}\n")
    ]

-- | a match without branches on a type with values.
refusedProbes :: [(String, Text, Text)]
refusedProbes = [("a match on numbers", "never :: Nat -> Void\nnever n = case n of {}\n", "Non-exhaustive")]
