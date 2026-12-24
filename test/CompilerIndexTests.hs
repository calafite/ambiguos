{-# LANGUAGE OverloadedStrings #-}

{-
author: Walter Linhares
created: 2026-12-07
modified: 2026-12-23
-}

module CompilerIndexTests (testCompilerIndex) where

import AST (Expression (..), Identifier (..), Literal (..), PrimType (..), Visibility (..), identifierLocalId, unIdentifier)
import Compiler.LIR (LConTag (..), LDecl (..), LExpr (..), LModule (..))
import Compiler.LIR.Erase (
    EraseError (..),
    GhostOrigin (..),
    eraseContext,
    eraseExpression,
    eraseSelectedDefinitions,
 )
import Compiler.LIR.Eval (LValue (..), evalExpression)
import Compiler.LIR.Lint (lintModule)
import Data.List (isInfixOf)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import Parser (parseExpressionWith)
import Support (assert, defineOrDie)
import TypeChecker (Context (..))

indexedSource :: Text.Text
indexedSource =
    Text.unlines
        [ "data Vec (n :: Nat) (a :: Type) :: Type where"
        , "  VNil :: Vec Zero a"
        , "  VCons :: {k :: Nat} -> a -> Vec k a -> Vec (Succ k) a"
        , "vhead :: Vec (Succ n) a -> a"
        , "vhead (VCons x _) = x"
        , "vappend :: Vec n a -> Vec m a -> Vec (addition n m) a"
        , "vappend VNil ys = ys"
        , "vappend (VCons x xs) ys = VCons x (vappend xs ys)"
        , "vmap :: (a -> b) -> Vec n a -> Vec n b"
        , "vmap _ VNil = VNil"
        , "vmap f (VCons x xs) = VCons (f x) (vmap f xs)"
        , "data Fin :: Nat -> Type where"
        , "  FZ :: {n :: Nat} -> Fin (Succ n)"
        , "  FS :: {n :: Nat} -> Fin n -> Fin (Succ n)"
        , "finToNat :: Fin n -> Nat"
        , "finToNat FZ = Zero"
        , "finToNat (FS k) = Succ (finToNat k)"
        , "indexValue :: {n :: Nat} -> Nat"
        , "indexValue = \\{n} -> n"
        , "idxOf :: {a :: Type} -> {n :: Nat} -> Vec n a -> Nat"
        , "idxOf = \\{a} {n} _ -> n"
        , "tailIdx :: {a :: Type} -> {n :: Nat} -> Vec (Succ n) a -> Nat"
        , "tailIdx (VCons _ xs) = idxOf xs"
        , "lenRec :: {a :: Type} -> {n :: Nat} -> Vec n a -> Nat"
        , "lenRec VNil = Zero"
        , "lenRec (VCons _ xs) = Succ (lenRec xs)"
        , "passIdx :: {a :: Type} -> {n :: Nat} -> Vec n a -> Nat"
        , "passIdx v = idxOf v"
        , "callsObserver :: Vec (Succ (Succ Zero)) Int -> Nat"
        , "callsObserver v = idxOf v"
        ]

lenIdxSource :: Text.Text
lenIdxSource =
    Text.unlines
        [ "lenIdx :: {a :: Type} -> {n :: Nat} -> Vec n a -> Nat"
        , "lenIdx VNil = Zero"
        , "lenIdx (VCons _ xs) = Succ (idxOf xs)"
        , "badPass :: {a :: Type} -> {n :: Nat} -> Vec n a -> Nat"
        , "badPass VNil = Zero"
        , "badPass (VCons _ xs) = Succ (passIdx xs)"
        ]

{- | checks indexed-family erasure and preserves constructor ghost identity.
the rejected call must name the constructor index using its typed local id.
-}
testCompilerIndex :: Context -> IO ()
testCompilerIndex prelude = do
    context <- defineOrDie prelude indexedSource
    withRejected <- defineOrDie context lenIdxSource
    let wholeContext = eraseContext context
        global = LGlobal . Identifier
        int n = LLit (LitInt n)
        parsed source c = case parseExpressionWith (contextFixities c) source of
            Right expression -> eraseExpression c expression
            Left _ -> Left (UnsupportedErasureExpression (Variable (Identifier source)))
        constructor m name arguments = case Map.lookup (Identifier name) (lmoduleConstructors m) of
            Just tag -> LCon tag arguments
            Nothing -> LUnreachable
        value m name arguments = case Map.lookup (Identifier name) (lmoduleConstructors m) of
            Just tag -> LValCon tag arguments
            Nothing -> LValErased
        evaluates m source = case parsed source context of
            Right expression -> evalExpression m expression
            Left _ -> Right LValErased
        nat m n = iterate (value m "Succ" . pure) (value m "Zero" []) !! n

    assert (either (const False) (\m -> lintModule m == Right ()) wholeContext) "the indexed context erases and lints"
    assert
        ( case wholeContext of
            Right m ->
                let rendered = show (Map.elems (lmoduleDeclarations m))
                 in not ("LGlobal (Identifier {unIdentifier = \"k\"})" `isInfixOf` rendered)
                        && not ("LGlobal (Identifier {unIdentifier = \"n1\"})" `isInfixOf` rendered)
            Left _ -> False
        )
        "no constructor ghost name survives as a global"
    assert
        ( case wholeContext of
            Right m ->
                evaluates m "vmap (\\x -> x + 1) (VCons 1 (VCons 2 VNil))"
                    == Right (value m "VCons" [LValLit (LitInt 2), value m "VCons" [LValLit (LitInt 3), value m "VNil" []]])
                    && evaluates m "vappend (VCons 1 VNil) (VCons 2 VNil)"
                        == Right (value m "VCons" [LValLit (LitInt 1), value m "VCons" [LValLit (LitInt 2), value m "VNil" []]])
                    && evaluates m "finToNat (FS (FZ {Zero}))" == Right (nat m 1)
                    && evaluates m "finToNat (FZ {Zero})" == Right (nat m 0)
            Left _ -> False
        )
        "indexed-family functions evaluate"
    assert
        ( case wholeContext of
            Right m -> fmap conArity (Map.lookup (Identifier "VCons") (lmoduleConstructors m)) == Just 2
            Left _ -> False
        )
        "VCons keeps only its explicit fields"
    assert
        ( case wholeContext of
            Right m -> case fmap ldeclBody (Map.lookup (Identifier "vmap") (lmoduleDeclarations m)) of
                Just body@(LLam _ (LLam _ (LLam _ _))) -> "LUnitErased" `isInfixOf` show body
                _ -> False
            Left _ -> False
        )
        "an irrelevant index keeps its slot and recursive calls pass the erased token"
    assert
        ( case wholeContext of
            Right m ->
                evaluates m "indexValue {Succ Zero}" == Right (nat m 1)
                    && evaluates m "idxOf (VCons 1 (VCons 2 VNil))" == Right (nat m 2)
                    && evaluates m "tailIdx (VCons 1 (VCons 2 VNil))" == Right (nat m 1)
                    && evaluates m "callsObserver (VCons 1 (VCons 2 VNil))" == Right (nat m 2)
                    && evaluates m "lenRec (VCons 1 (VCons 2 VNil))" == Right (nat m 2)
                    && evaluates m "passIdx (VCons 1 (VCons 2 VNil))" == Right (nat m 2)
            Left _ -> False
        )
        "observed and propagated indices come from the call site"
    let rejectedIndex = eraseSelectedDefinitions withRejected [Identifier "lenIdx"]
    assert
        ( case rejectedIndex of
            Left [UnavailableRuntimeArgument (Identifier "idxOf") (GhostConstructor binder)] ->
                identifierLocalId binder /= Nothing && unIdentifier binder == "k"
            _ -> False
        )
        ("a constructor index passed to a reading parameter is rejected: " ++ show rejectedIndex)
    assert
        ( case eraseSelectedDefinitions withRejected [Identifier "badPass"] of
            Left [UnavailableRuntimeArgument (Identifier "passIdx") (GhostConstructor _)] -> True
            _ -> False
        )
        "relevance propagates through a forwarding definition"

    let metaRelevant = Identifier "metaRelevant"
        metaIrrelevant = Identifier "metaIrrelevant"
        nilOf = Application Implicit (Variable (Identifier "VNil")) (PrimType PTInt)
        metaContext =
            context
                { contextTypes = Map.union (Map.fromList [(metaRelevant, Variable (Identifier "Nat")), (metaIrrelevant, Variable (Identifier "Nat"))]) (contextTypes context)
                , contextValues =
                    Map.union
                        ( Map.fromList
                            [ (metaRelevant, Application Explicit (Application Implicit (Application Implicit (Variable (Identifier "idxOf")) (PrimType PTInt)) (MetaVar 9001)) nilOf)
                            , (metaIrrelevant, Application Explicit (Application Implicit (Application Implicit (Variable (Identifier "lenRec")) (PrimType PTInt)) (MetaVar 9002)) nilOf)
                            ]
                        )
                        (contextValues context)
                }
    assert
        (eraseSelectedDefinitions metaContext [metaRelevant] == Left [UnavailableRuntimeMeta (Identifier "idxOf") 9001])
        "an unsolved meta reaching a reading parameter is rejected"
    assert
        ( case eraseSelectedDefinitions metaContext [Identifier "lenRec", metaIrrelevant] of
            Right m -> evalExpression m (global "metaIrrelevant") == Right (nat m 0)
            Left _ -> False
        )
        "an unsolved meta reaching an irrelevant parameter is erased"
    assert (int 0 == LLit (LitInt 0) && constructor (LModule Map.empty Map.empty) "x" [] == LUnreachable) "helpers behave"
