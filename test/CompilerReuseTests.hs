{-# LANGUAGE OverloadedStrings #-}

module CompilerReuseTests (testCompilerReuse) where

import AST (Identifier (..), Literal (..), PrimOp (..))
import Compiler.LCNF
import Compiler.LCNF.Eval (CValue (..), evalLCNF)
import Compiler.LCNF.Heap (HeapOptions (..), HeapResult (..), HeapStats (..), defaultHeapOptions, simulateHeap)
import Compiler.LCNF.Ownership (insertReferenceCounts)
import Compiler.LCNF.RC (lintRC)
import Compiler.LCNF.Reuse (reuseConstructors)
import Compiler.LIR (LPrimOp (..))
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import Support (assert)

var :: Int -> VarId
var = VarId

param :: Int -> Param
param n = Param (var n) RBoxed False

local :: Int -> Arg
local = AVar . var

lit :: Integer -> Arg
lit = ALit . LitInt

ident :: String -> Identifier
ident = Identifier . Text.pack

nilTag, consTag, falseTag, trueTag, leafTag, nodeTag :: CtorTag
nilTag = CtorTag 0 (Identifier "[]") 0 False
consTag = CtorTag 1 (Identifier ":") 2 False
falseTag = CtorTag 0 (Identifier "False") 0 True
trueTag = CtorTag 1 (Identifier "True") 0 True
leafTag = CtorTag 0 (Identifier "Leaf") 0 False
nodeTag = CtorTag 1 (Identifier "Node") 3 False

declaration :: String -> [Param] -> Code -> FunDecl
declaration name params body = FunDecl (ident name) params RBoxed body False Small 0

moduleOf :: [FunDecl] -> CModule
moduleOf declarations =
    CModule
        { cmoduleConstructors = Map.fromList [(ctorName t, t) | t <- [nilTag, consTag, falseTag, trueTag, leafTag, nodeTag]]
        , cmoduleDeclarations = Map.fromList [(funName d, d) | d <- declarations]
        }

list :: [Integer] -> CValue
list = foldr (\n rest -> CValCon consTag [CValLit (LitInt n), rest]) (CValCon nilTag [])

leaf :: CValue
leaf = CValCon leafTag []

node :: Integer -> CValue -> CValue -> CValue
node key left right = CValCon nodeTag [CValLit (LitInt key), left, right]

filterNonZero :: FunDecl
filterNonZero =
    declaration "filterNonZero" [param 0]
        ( CCase (var 0)
            [ AltCtor nilTag [] (CReturn (local 0))
            , AltCtor consTag [var 2, var 3]
                ( CLet (param 4) (LValPrim (LPrimPure IntEq) [local 2, lit 0])
                    ( CCase (var 4)
                        [ AltCtor trueTag [] (CLet (param 5) (LValDirect (ident "filterNonZero") [local 3]) (CReturn (local 5)))
                        , AltDefault
                            ( CLet (param 6) (LValDirect (ident "filterNonZero") [local 3])
                                (CLet (param 7) (LValCtor consTag [local 2, local 6]) (CReturn (local 7)))
                            )
                        ]
                    )
                )
            ]
        )

updateTree :: FunDecl
updateTree =
    declaration "updateTree" [param 0, param 1, param 2]
        ( CCase (var 2)
            [ AltCtor leafTag [] (CReturn (local 2))
            , AltCtor nodeTag [var 4, var 5, var 6]
                ( CLet (param 7) (LValPrim (LPrimPure IntEq) [local 0, local 4])
                    ( CCase (var 7)
                        [ AltCtor trueTag [] (CLet (param 8) (LValCtor nodeTag [local 1, local 5, local 6]) (CReturn (local 8)))
                        , AltDefault
                            ( CLet (param 9) (LValDirect (ident "updateTree") [local 0, local 1, local 5])
                                (CLet (param 10) (LValCtor nodeTag [local 4, local 9, local 6]) (CReturn (local 10)))
                            )
                        ]
                    )
                )
            ]
        )

resetTokens :: Code -> [VarId]
resetTokens code = case code of
    CLet binder (LValReset _ _) rest -> paramId binder : resetTokens rest
    CLet _ _ rest -> resetTokens rest
    CJoin _ _ rhs body -> resetTokens rhs ++ resetTokens body
    CCase _ alternatives -> concat [resetTokens (altBody alternative) | alternative <- alternatives]
    CInc _ rest -> resetTokens rest
    CDec _ rest -> resetTokens rest
    _ -> []
  where
    altBody alternative = case alternative of
        AltCtor _ _ body -> body
        AltLit _ body -> body
        AltDefault body -> body

valuesOf :: CModule -> [LetVal]
valuesOf cmodule = concatMap (codeValues . funBody) (Map.elems (cmoduleDeclarations cmodule))
  where
    codeValues code = case code of
        CLet _ value rest -> value : codeValues rest
        CLetRec bindings rest -> map snd bindings ++ codeValues rest
        CJoin _ _ rhs body -> codeValues rhs ++ codeValues body
        CCase _ alternatives -> concat [codeValues (altBody alternative) | alternative <- alternatives]
        CInc _ rest -> codeValues rest
        CDec _ rest -> codeValues rest
        _ -> []
    altBody alternative = case alternative of
        AltCtor _ _ body -> body
        AltLit _ body -> body
        AltDefault body -> body

decrements :: Code -> [VarId]
decrements code = case code of
    CLet _ _ rest -> decrements rest
    CJoin _ _ rhs body -> decrements rhs ++ decrements body
    CCase _ alternatives -> concat [decrements (altBody alternative) | alternative <- alternatives]
    CInc _ rest -> decrements rest
    CDec v rest -> v : decrements rest
    _ -> []
  where
    altBody alternative = case alternative of
        AltCtor _ _ body -> body
        AltLit _ body -> body
        AltDefault body -> body

summary :: Either failure HeapResult -> Maybe (CValue, Int, Int, Int, Int)
summary result = case result of
    Right outcome -> Just (heapValue outcome, heapAllocations (heapStats outcome), heapFrees (heapStats outcome), heapReuseHits (heapStats outcome), heapReuseMisses (heapStats outcome))
    Left _ -> Nothing

testCompilerReuse :: IO ()
testCompilerReuse = do
    let isReset value = case value of LValReset _ _ -> True; _ -> False
        isReuse value = case value of LValReuse {} -> True; _ -> False
        howMany predicate cmodule = length (filter predicate (valuesOf cmodule))
        check name function entry arguments resets reuses normal forced = do
            let original = moduleOf [function]
            case insertReferenceCounts original of
                Left failure -> assert False (name ++ " counts: " ++ show failure) >> pure original
                Right counted -> do
                    assert (lintRC counted == Right ()) (name ++ " verifies")
                    assert (howMany isReset counted == resets && howMany isReuse counted == reuses) (name ++ " has its resets and reuses")
                    assert (insertReferenceCounts original == Right counted && reuseConstructors (reuseConstructors original) == reuseConstructors original) (name ++ " is deterministic and idempotent")
                    assert (evalLCNF original (ident entry) arguments == evalLCNF counted (ident entry) arguments) (name ++ " keeps its meaning")
                    assert (summary (simulateHeap defaultHeapOptions counted (ident entry) arguments) == Just normal) (name ++ " has its exact heap counts")
                    assert (summary (simulateHeap defaultHeapOptions{heapForceShared = True} counted (ident entry) arguments) == Just forced) (name ++ " has its exact forced-sharing counts")
                    pure counted

    filtered <- check "filterNonZero" filterNonZero "filterNonZero" [list [0, 1, 0, 2]] 1 1 (list [1, 2], 4, 4, 4, 0) (list [1, 2], 6, 6, 0, 4)
    assert
        ( or [token `elem` decrements (funBody function) | function <- Map.elems (cmoduleDeclarations filtered), token <- resetTokens (funBody function)])
        "the branch that drops the cell releases the unused token"

    _ <-
        check
            "updateTree"
            updateTree
            "updateTree"
            [CValLit (LitInt 2), CValLit (LitInt 9), node 0 (node 2 leaf leaf) leaf]
            1
            2
            (node 0 (node 9 leaf leaf) leaf, 2, 2, 2, 0)
            (node 0 (node 9 leaf leaf) leaf, 4, 4, 0, 2)

    -- enclosing CJoin (wrapNext) preserves outer owned scrutinees while allowing inner local reuse
    let wrapNextOuter =
            declaration "wrapNextOuter" [param 0]
                ( CJoin (JoinId 0) [param 1] (CReturn (local 1))
                    ( CCase (var 0)
                        [ AltCtor nilTag [] (CJump (JoinId 0) [local 0])
                        , AltCtor consTag [var 2, var 3]
                            ( CLet (param 4) (LValPrim (LPrimPure IntAdd) [local 2, lit 1])
                                (CLet (param 5) (LValCtor consTag [local 4, local 3]) (CJump (JoinId 0) [local 5]))
                            )
                        ]
                    )
                )
        wrapNextInner =
            declaration "wrapNextInner" [param 0]
                ( CJoin (JoinId 0) [param 1] (CReturn (local 1))
                    ( CLet (param 2) (LValCtor consTag [local 0, local 0])
                        ( CCase (var 2)
                            [ AltCtor consTag [var 3, var 4]
                                (CLet (param 5) (LValCtor consTag [local 3, local 4]) (CJump (JoinId 0) [local 5]))
                            ]
                        )
                    )
                )
    case insertReferenceCounts (moduleOf [wrapNextOuter]) of
        Right countedOuter -> do
            assert (lintRC countedOuter == Right ()) "Reuse under an enclosing CJoin passes lintRC"
            assert (howMany isReset countedOuter == 0 && howMany isReuse countedOuter == 0) "outer owned scrutinee under CJoin is not reset"
            assert (evalLCNF (moduleOf [wrapNextOuter]) (ident "wrapNextOuter") [list [1, 2]] == evalLCNF countedOuter (ident "wrapNextOuter") [list [1, 2]]) "wrapNextOuter keeps its meaning"
        Left err -> assert False ("wrapNextOuter failed: " ++ show err)
    case insertReferenceCounts (moduleOf [wrapNextInner]) of
        Right countedInner -> do
            assert (lintRC countedInner == Right ()) "inner local reuse under CJoin passes lintRC"
            assert (howMany isReset countedInner == 1 && howMany isReuse countedInner == 1) "inner local allocated inside CJoin body is still reused"
            assert (evalLCNF (moduleOf [wrapNextInner]) (ident "wrapNextInner") [CValLit (LitInt 5)] == evalLCNF countedInner (ident "wrapNextInner") [CValLit (LitInt 5)]) "wrapNextInner keeps its meaning"
        Left err -> assert False ("wrapNextInner failed: " ++ show err)
    pure ()
