{-# LANGUAGE OverloadedStrings #-}

module CompilerHeapTests (testCompilerHeap) where

import AST (Identifier (..), Literal (..), PrimOp (..))
import Compiler.LCNF
import Compiler.LCNF.Eval (CValue (..))
import Compiler.LCNF.Heap (HeapError (..), HeapFeature (..), HeapOptions (..), HeapResult (..), HeapStats (..), defaultHeapOptions, simulateHeap)
import Compiler.LCNF.RC (RCLintError (..))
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

returning :: Int -> Code
returning = CReturn . local

lit :: Integer -> Arg
lit = ALit . LitInt

ident :: String -> Identifier
ident = Identifier . Text.pack

nilTag, consTag, tripleTag :: CtorTag
nilTag = CtorTag 0 (Identifier "[]") 0 False
consTag = CtorTag 1 (Identifier ":") 2 False
tripleTag = CtorTag 2 (Identifier "Triple") 3 False

declaration :: String -> [Param] -> Code -> FunDecl
declaration name params body = FunDecl (ident name) params RBoxed body False Small 0

moduleOf :: [FunDecl] -> CModule
moduleOf declarations =
    CModule
        { cmoduleConstructors = Map.fromList [(ctorName t, t) | t <- [nilTag, consTag, tripleTag]]
        , cmoduleDeclarations = Map.fromList [(funName d, d) | d <- declarations]
        }

nil :: CValue
nil = CValCon nilTag []

list :: [Integer] -> CValue
list = foldr (\n rest -> CValCon consTag [CValLit (LitInt n), rest]) nil

-- | Cells are reset and rebuilt in place while each element is incremented.
mapInc :: FunDecl
mapInc =
    declaration "mapInc" [param 0]
        ( CCase (var 0)
            [ AltCtor nilTag [] (CReturn (local 0))
            , AltCtor consTag [var 1, var 2]
                ( CLet (param 3) (LValReset (var 0) 2)
                    ( CLet (param 4) (LValPrim (LPrimPure IntAdd) [local 1, lit 1])
                        ( CDec (var 1)
                            ( CLet (param 5) (LValDirect (ident "mapInc") [local 2])
                                (CLet (param 6) (LValReuse (var 3) consTag [local 4, local 5]) (CReturn (local 6)))
                            )
                        )
                    )
                )
            ]
        )

simulate :: HeapOptions -> [FunDecl] -> String -> [CValue] -> Either HeapError HeapResult
simulate options declarations name = simulateHeap options (moduleOf declarations) (ident name)

balanced :: Either HeapError HeapResult -> Bool
balanced result = case result of
    Right outcome -> heapAllocations (heapStats outcome) == heapFrees (heapStats outcome)
    Left _ -> False

testCompilerHeap :: IO ()
testCompilerHeap = do
    let normal = simulate defaultHeapOptions [mapInc] "mapInc" [list [1, 2, 3, 4]]
        forced = simulate defaultHeapOptions{heapForceShared = True} [mapInc] "mapInc" [list [1, 2, 3, 4]]
    assert (fmap heapValue normal == Right (list [2, 3, 4, 5]) && balanced normal) "mapInc increments every element"
    assert
        ( fmap (\r -> (heapAllocations (heapStats r), heapFrees (heapStats r), heapReuseHits (heapStats r), heapReuseMisses (heapStats r))) normal
            == Right (4, 4, 4, 0)
        )
        "normal mode reuses all four cells"
    assert (fmap heapValue forced == Right (list [2, 3, 4, 5]) && balanced forced) "forced sharing computes the same list"
    assert
        ( fmap (\r -> (heapAllocations (heapStats r), heapFrees (heapStats r), heapReuseHits (heapStats r), heapReuseMisses (heapStats r))) forced
            == Right (8, 8, 0, 4)
        )
        "forced mode misses every reset and allocates fresh cells"
    assert (normal == simulate defaultHeapOptions [mapInc] "mapInc" [list [1, 2, 3, 4]]) "the simulation is deterministic"
    assert (fmap (heapPeakLiveObjects . heapStats) normal == Right 4) "reuse never grows the heap beyond the input"

    -- a second reference makes the reset miss
    let sharedReset =
            declaration "shared" [param 0]
                ( CCase (var 0)
                    [ AltCtor nilTag [] (CReturn (local 0))
                    , AltCtor consTag [var 1, var 2]
                        ( CInc (var 0)
                            ( CLet (param 3) (LValReset (var 0) 2)
                                (CLet (param 4) (LValReuse (var 3) consTag [local 1, local 2]) (CDec (var 0) (CReturn (local 4))))
                            )
                        )
                    ]
                )
        sharedResult = simulate defaultHeapOptions [sharedReset] "shared" [list [5]]
    assert (fmap heapValue sharedResult == Right (list [5]) && balanced sharedResult) "a shared reset keeps the value"
    assert
        ( fmap (\r -> (heapAllocations (heapStats r), heapFrees (heapStats r), heapReuseHits (heapStats r), heapReuseMisses (heapStats r))) sharedResult
            == Right (2, 2, 0, 1)
        )
        "a shared reset misses and the reuse allocates"

    -- a projection retains its field, so freeing the parent leaves it alive
    let child =
            declaration "child" [param 0]
                (CLet (param 1) (LValProj 0 (var 0)) (CDec (var 0) (CReturn (local 1))))
        childResult = simulate defaultHeapOptions [child] "child" [CValCon consTag [list [7], CValLit (LitInt 9)]]
    assert (fmap heapValue childResult == Right (list [7]) && balanced childResult) "a projected child outlives its freed parent"
    assert (fmap (heapAllocations . heapStats) childResult == Right 2) "both cells were allocated"

    -- reusing as a nullary constructor frees the token
    let dropCell =
            declaration "dropCell" [param 0]
                ( CCase (var 0)
                    [ AltCtor nilTag [] (CReturn (local 0))
                    , AltCtor consTag [var 1, var 2]
                        ( CLet (param 3) (LValReset (var 0) 2)
                            (CLet (param 4) (LValReuse (var 3) nilTag []) (CDec (var 1) (CDec (var 2) (CReturn (local 4)))))
                        )
                    ]
                )
        dropResult = simulate defaultHeapOptions [dropCell] "dropCell" [list [3]]
    assert (fmap heapValue dropResult == Right nil && balanced dropResult) "a nullary reuse yields the immediate constructor"
    assert (fmap (\r -> (heapAllocations (heapStats r), heapFrees (heapStats r), heapReuseHits (heapStats r))) dropResult == Right (1, 1, 1)) "the token is freed and nothing is allocated"

    -- a token that no branch reuses is released like any other reference
    let dropToken =
            declaration "dropToken" [param 0]
                ( CCase (var 0)
                    [ AltCtor nilTag [] (CReturn (local 0))
                    , AltCtor consTag [var 1, var 2]
                        (CLet (param 3) (LValReset (var 0) 2) (CDec (var 3) (CDec (var 1) (CDec (var 2) (CReturn (lit 0))))))
                    ]
                )
        tokenResult = simulate defaultHeapOptions [dropToken] "dropToken" [list [3]]
    assert (fmap heapValue tokenResult == Right (CValLit (LitInt 0)) && fmap (\r -> (heapAllocations (heapStats r), heapFrees (heapStats r), heapReuseHits (heapStats r))) tokenResult == Right (1, 1, 1)) "an unused reuse token is freed by dec"

    -- a borrowed entry parameter keeps the caller's root and the result owns its own reference
    let borrowedEntry = declaration "borrowedEntry" [Param (var 0) RBoxed True] (CInc (var 0) (CReturn (local 0)))
        borrowedResult = simulate defaultHeapOptions [borrowedEntry] "borrowedEntry" [list [1]]
    assert (fmap heapValue borrowedResult == Right (list [1]) && fmap (\r -> (heapAllocations (heapStats r), heapFrees (heapStats r))) borrowedResult == Right (1, 1)) "a borrowed entry argument is drained exactly once"

    -- partial applications
    let summary result = fmap (\r -> (heapValue r, heapAllocations (heapStats r), heapFrees (heapStats r))) result
        pair2 = declaration "pair2" [param 0, param 1] (CLet (param 2) (LValCtor consTag [local 0, local 1]) (returning 2))
        triple3 = declaration "triple3" [param 0, param 1, param 2] (CLet (param 3) (LValCtor tripleTag [local 0, local 1, local 2]) (returning 3))
        keepFirst = declaration "keepFirst" [param 0, Param (var 1) RBoxed True] (returning 0)
        saturate = declaration "saturate" [param 0, param 1] (CLet (param 2) (LValPap (ident "pair2") [local 0]) (CLet (param 3) (LValApp (var 2) [local 1]) (CDec (var 2) (returning 3))))
        extend = declaration "extend" [param 0, param 1, param 2] (CLet (param 3) (LValPap (ident "triple3") [local 0]) (CLet (param 4) (LValApp (var 3) [local 1, local 2]) (CDec (var 3) (returning 4))))
        borrowedFinal = declaration "borrowedFinal" [param 0, param 1] (CLet (param 2) (LValPap (ident "keepFirst") [local 0]) (CLet (param 3) (LValApp (var 2) [local 1]) (CDec (var 2) (returning 3))))
        badApply = declaration "badApply" [] (CLet (param 0) (LValCtor nilTag []) (CLet (param 1) (LValApp (var 0) [lit 1]) (CDec (var 0) (returning 1))))
    assert
        ( summary (simulate defaultHeapOptions [pair2, saturate] "saturate" [list [1], list [2]])
            == Right (CValCon consTag [list [1], list [2]], 4, 4)
        )
        "saturating a partial application consumes its argument and keeps the capture alive"
    assert
        ( summary (simulate defaultHeapOptions [triple3, extend] "extend" [list [1], list [2], list [3]])
            == Right (CValCon tripleTag [list [1], list [2], list [3]], 6, 6)
        )
        "extending then saturating allocates two partial applications and releases both"
    assert
        ( summary (simulate defaultHeapOptions [keepFirst, borrowedFinal] "borrowedFinal" [list [1], list [2]])
            == Right (list [1], 3, 3)
        )
        "a borrowed final parameter's argument is released after the call"
    assert (case simulate defaultHeapOptions [badApply] "badApply" [] of Left (HeapExpectedApplication _) -> True; _ -> False) "applying a non-function is a structured error"
    assert (simulate defaultHeapOptions [pair2, saturate] "saturate" [list [1], list [2]] == simulate defaultHeapOptions [pair2, saturate] "saturate" [list [1], list [2]]) "applications are deterministic"

    -- rejections
    let leak = declaration "leak" [param 0] (CReturn (lit 1))
    assert (simulate defaultHeapOptions [leak] "leak" [list [1]] == Left (HeapInvalidModule [RCLeakedReferences (ident "leak") [(var 0, 1)]])) "an unbalanced module is rejected before execution"
    let spin = declaration "spin" [] (CTailCall (ident "spin") [])
    assert (simulate defaultHeapOptions{heapStepLimit = 50} [spin] "spin" [] == Left (HeapStepLimitExceeded 50)) "a runaway loop hits the step limit"
    assert (simulate defaultHeapOptions{heapStepLimit = 0} [spin] "spin" [] == Left (HeapInvalidStepLimit 0)) "a non-positive step limit is rejected"
    let target = declaration "target" [param 0, param 1] (CDec (var 1) (CReturn (local 0)))
        papper = declaration "papper" [] (CLet (param 0) (LValPap (ident "target") [lit 1]) (CReturn (local 0)))
        floater = declaration "floater" [] (CLet (param 0) (LValArg (ALit (LitFloat 1.5))) (CReturn (local 0)))
    assert (simulate defaultHeapOptions [target, papper] "papper" [] == Left (HeapUnsupported FeatureInput)) "a partial application has no public value representation"
    assert (simulate defaultHeapOptions [floater] "floater" [] == Left (HeapUnsupported (FeatureLiteral (LitFloat 1.5)))) "boxed literals are unsupported"
    assert (simulate defaultHeapOptions [mapInc] "mapInc" [] == Left (HeapArityMismatch (ident "mapInc") 1 0)) "the entry arity is checked"
