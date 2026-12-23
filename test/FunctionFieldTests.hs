{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-23
module FunctionFieldTests (testFunctionFields) where

import AST (Expression (..), Identifier (..))
import Compiler.LIR (LModule (..))
import Compiler.LIR.Erase (eraseSelectedDefinitions, reachableDefinitions)
import Compiler.LIR.Eval (LValue (..), evalModule)
import Compiler.LIR.Lint (lintModule)
import Core.Gate (verifyCoreContext)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation.Strict (evalStrictClosedErased)
import ProbeSupport (assertAccepted, assertRejected, checkText, constructorNames, strictNat)
import Support (assert)
import TypeChecker (Context (..))
import TypeChecker.ProofErasure (strictErasure)

{- | the declarations the probes build on: trees whose children come from a
function, a tree with a label before its function field, and functions that
recurse through the function field of such a tree.
-}
preamble :: Text
preamble =
    Text.unlines
        [ "data Tree :: Type where"
        , "    Leaf :: Tree"
        , "    Branch :: (Nat -> Tree) -> Tree"
        , ""
        , "depthOf :: Tree -> Nat"
        , "depthOf Leaf = Zero"
        , "depthOf (Branch children) = Succ (depthOf (children Zero))"
        , ""
        , "chain :: Nat -> Tree"
        , "chain Zero = Leaf"
        , "chain (Succ n) = Branch (\\k -> chain n)"
        , ""
        , "three :: Nat"
        , "three = Succ (Succ (Succ Zero))"
        , ""
        , "chainDepth :: Nat"
        , "chainDepth = depthOf (chain three)"
        , ""
        , "data Labelled :: Type where"
        , "    Stop :: Labelled"
        , "    Node :: Nat -> (Nat -> Labelled) -> Labelled"
        , ""
        , "labelDepth :: Labelled -> Nat"
        , "labelDepth Stop = Zero"
        , "labelDepth (Node label children) = Succ (labelDepth (children label))"
        ]

-- | programs that must check in the elaborator and in the core.
acceptedProbes :: [(String, Text)]
acceptedProbes =
    [ ("recursion on a function field computes", "depthThree :: Id Nat chainDepth three\ndepthThree = Refl Nat three\n")
    , ("a smaller call inside the argument of a smaller call", "nestedGood :: Tree -> Nat\nnestedGood Leaf = Zero\nnestedGood (Branch children) = nestedGood (children (nestedGood (children Zero)))\n")
    , ("recursion through a field whose type is a definition that unfolds to a function", overPrelude <> "depthOver :: Over1 -> Nat\ndepthOver Stop1 = Zero\ndepthOver (Go1 children) = Succ (depthOver (children Zero))\n")
    , ("recursion through a field whose type unfolds in two steps", overPrelude <> "depthDeep :: Deep1 -> Nat\ndepthDeep Stop2 = Zero\ndepthDeep (Go2 children) = Succ (depthDeep (children Zero Zero))\n")
    , ("a call through a function field that follows a field of data", "labelTwo :: Id Nat (labelDepth (Node Zero (\\n -> Node n (\\m -> Stop)))) (Succ (Succ Zero))\nlabelTwo = Refl Nat (Succ (Succ Zero))\n")
    ]

-- | programs that must be refused, with text the diagnostic must contain.
rejectedProbes :: [(String, Text, Text)]
rejectedProbes =
    [ ("rebuilding a tree is not a decrease", "badTree :: Tree -> Nat\nbadTree Leaf = Zero\nbadTree (Branch children) = badTree (Branch children)\n", "Non-terminating")
    , ("rebuilding a tree from its children is not a decrease", "swapped :: Tree -> Nat\nswapped Leaf = Zero\nswapped (Branch children) = swapped (Branch (\\n -> children n))\n", "Non-terminating")
    , ("a call that also rebuilds the tree is not a decrease", "nestedBad :: Tree -> Nat\nnestedBad Leaf = Zero\nnestedBad (Branch children) = nestedBad (children (nestedBad (Branch children)))\n", "Non-terminating")
    , ("a parameter that shadows a function field gives no decrease", "shadowed :: Tree -> Nat\nshadowed Leaf = Zero\nshadowed (Branch children) = (\\children -> shadowed (children Zero)) (\\n -> Branch children)\n", "Non-terminating")
    , ("a function field that returns data of another type gives no decrease", "data Fn :: Type where\n    MkFn :: (Nat -> Nat) -> Fn\n\nloopFn :: Fn -> Nat -> Nat\nloopFn (MkFn g) n = loopFn (MkFn g) (g n)\n", "Non-terminating")
    , ("a function field that returns another datatype gives no decrease", "data Alpha :: Type where\n    MkAlpha :: (Nat -> Beta) -> Alpha\n\ndata Beta :: Type where\n    MkBeta :: Alpha -> Beta\n\nalphaDepth :: Alpha -> Nat\nalphaDepth (MkAlpha g) = betaDepth (g Zero)\n\nbetaDepth :: Beta -> Nat\nbetaDepth (MkBeta a) = alphaDepth a\n", "Non-terminating")
    , ("a field that unfolds to a function returning another type gives no decrease", overPrelude <> "data Fn2 :: Type where\n    MkFn2 :: Over Nat -> Fn2\n\nloopOver :: Fn2 -> Nat -> Nat\nloopOver (MkFn2 g) n = loopOver (MkFn2 g) (g n)\n", "Non-terminating")
    , ("a field that unfolds to a function returning another datatype gives no decrease", overPrelude <> "data Alpha2 :: Type where\n    MkAlpha2 :: Over Beta2 -> Alpha2\n\ndata Beta2 :: Type where\n    MkBeta2 :: Alpha2 -> Beta2\n\nalphaOver :: Alpha2 -> Nat\nalphaOver (MkAlpha2 g) = betaOver (g Zero)\n\nbetaOver :: Beta2 -> Nat\nbetaOver (MkBeta2 a) = alphaOver a\n", "Non-terminating")
    , ("rebuilding a tree whose field unfolds to a function is not a decrease", overPrelude <> "badOver :: Over1 -> Nat\nbadOver Stop1 = Zero\nbadOver (Go1 children) = badOver (Go1 children)\n", "Non-terminating")
    , ("a datatype cannot take itself as the argument of a function field", "data Bad :: Type where\n    MkBad :: ((Bad -> Nat) -> Bad) -> Bad\n", "positive")
    ]

-- | trees whose children come from a definition that unfolds to a function, in one and in two steps.
overPrelude :: Text
overPrelude =
    Text.unlines
        [ "Over :: Type -> Type"
        , "Over x = Nat -> x"
        , ""
        , "Twice :: Type -> Type"
        , "Twice x = Nat -> Over x"
        , ""
        , "data Over1 :: Type where"
        , "    Stop1 :: Over1"
        , "    Go1 :: Over Over1 -> Over1"
        , ""
        , "data Deep1 :: Type where"
        , "    Stop2 :: Deep1"
        , "    Go2 :: Twice Deep1 -> Deep1"
        , ""
        ]

-- | run every probe against a context that already has the prelude.
testFunctionFields :: Context -> IO ()
testFunctionFields preludeContext = do
    base <- checkText "function field preamble" preludeContext preamble
    assert (verifyCoreContext base == Right ()) "the core rejected the function field preamble"
    mapM_ (assertAccepted base) acceptedProbes
    mapM_ (assertRejected base) rejectedProbes
    testStrictRun base
    testCompiledRun base

-- | the strict evaluator runs a recursion through a function field.
testStrictRun :: Context -> IO ()
testStrictRun base = do
    let evaluates name = fmap fst (evalStrictClosedErased (strictErasure base) 5000 (contextValues base) (constructorNames base) (Variable (Identifier name)))
    assert (evaluates "chainDepth" == Right (strictNat 3)) "a strict run recurses through the function field of a tree"

-- | the compiler runs a recursion through a function field.
testCompiledRun :: Context -> IO ()
testCompiledRun base =
    case eraseSelectedDefinitions base (reachableDefinitions base [Identifier "chainDepth"]) of
        Left errors -> assert False ("the function field probes failed to erase: " ++ show errors)
        Right lmodule -> do
            let constructed name arguments = case Map.lookup (Identifier name) (lmoduleConstructors lmodule) of
                    Just tag -> LValCon tag arguments
                    Nothing -> LValErased
                value count = foldr (\_ inner -> constructed "Succ" [inner]) (constructed "Zero" []) [1 .. count :: Int]
            assert (lintModule lmodule == Right ()) ("the erased function field probes lint: " ++ show (lintModule lmodule))
            assert (evalModule lmodule (Identifier "chainDepth") == Right (value 3)) "compiled code recurses through the function field of a tree"
