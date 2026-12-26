{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-08
-- modified: 2026-12-25

module CompilerHeapTests (testCompilerHeap) where

import AST (Identifier (..), Literal (..), PrimOp (..))
import Compiler.LCNF
import Compiler.LCNF.Eval (CValue (..))
import Compiler.LCNF.Heap (HeapError (..), HeapFeature (..), HeapOptions (..), HeapResult (..), HeapStats (..), defaultHeapOptions, simulateHeap)
import Compiler.LCNF.RC (RCLintError (..))
import Compiler.LIR (LPrimOp (..))
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import GHC.Float (castWord64ToDouble)
import Support (assert, floatLiteral)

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

nilTag, consTag, tripleTag, nothingTag, justTag :: CtorTag
nilTag = CtorTag 0 (Identifier "[]") 0 False
consTag = CtorTag 1 (Identifier ":") 2 False
tripleTag = CtorTag 2 (Identifier "Triple") 3 False
nothingTag = CtorTag 0 (Identifier "Nothing") 0 False
justTag = CtorTag 1 (Identifier "Just") 1 False

declaration :: String -> [Param] -> Code -> FunDecl
declaration name params body = FunDecl (ident name) params RBoxed body False Small 0

moduleOf :: [FunDecl] -> CModule
moduleOf declarations =
    CModule
        { cmoduleConstructors = Map.fromList [(ctorName t, t) | t <- [nilTag, consTag, tripleTag, nothingTag, justTag]]
        , cmoduleDeclarations = Map.fromList [(funName d, d) | d <- declarations]
        }

nil :: CValue
nil = CValCon nilTag []

list :: [Integer] -> CValue
list = foldr (\n rest -> CValCon consTag [CValLit (LitInt n), rest]) nil

-- | cells are reset and rebuilt in place while each element is incremented.
mapInc :: FunDecl
mapInc =
    declaration
        "mapInc"
        [param 0]
        ( CCase
            (var 0)
            [ AltCtor nilTag [] (CReturn (local 0))
            , AltCtor
                consTag
                [var 1, var 2]
                ( CLet
                    (param 3)
                    (LValReset (var 0) 2)
                    ( CLet
                        (param 4)
                        (LValPrim (LPrimPure IntAdd) [local 1, lit 1])
                        ( CDec
                            (var 1)
                            ( CLet
                                (param 5)
                                (LValDirect (ident "mapInc") [local 2])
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
            declaration
                "shared"
                [param 0]
                ( CCase
                    (var 0)
                    [ AltCtor nilTag [] (CReturn (local 0))
                    , AltCtor
                        consTag
                        [var 1, var 2]
                        ( CInc
                            (var 0)
                            ( CLet
                                (param 3)
                                (LValReset (var 0) 2)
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
            declaration
                "child"
                [param 0]
                (CLet (param 1) (LValProj 0 (var 0)) (CDec (var 0) (CReturn (local 1))))
        childResult = simulate defaultHeapOptions [child] "child" [CValCon consTag [list [7], CValLit (LitInt 9)]]
    assert (fmap heapValue childResult == Right (list [7]) && balanced childResult) "a projected child outlives its freed parent"
    assert (fmap (heapAllocations . heapStats) childResult == Right 2) "both cells were allocated"

    -- reusing as a nullary constructor frees the token
    let dropCell =
            declaration
                "dropCell"
                [param 0]
                ( CCase
                    (var 0)
                    [ AltCtor nilTag [] (CReturn (local 0))
                    , AltCtor
                        consTag
                        [var 1, var 2]
                        ( CLet
                            (param 3)
                            (LValReset (var 0) 2)
                            (CLet (param 4) (LValReuse (var 3) nilTag []) (CDec (var 1) (CDec (var 2) (CReturn (local 4)))))
                        )
                    ]
                )
        dropResult = simulate defaultHeapOptions [dropCell] "dropCell" [list [3]]
    assert (fmap heapValue dropResult == Right nil && balanced dropResult) "a nullary reuse yields the immediate constructor"
    assert (fmap (\r -> (heapAllocations (heapStats r), heapFrees (heapStats r), heapReuseHits (heapStats r))) dropResult == Right (1, 1, 1)) "the token is freed and nothing is allocated"

    -- a token that no branch reuses is released like any other reference
    let dropToken =
            declaration
                "dropToken"
                [param 0]
                ( CCase
                    (var 0)
                    [ AltCtor nilTag [] (CReturn (local 0))
                    , AltCtor
                        consTag
                        [var 1, var 2]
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

    -- boxed values and heap-producing primitives
    let boxed result = fmap (\r -> (heapValue r, heapAllocations (heapStats r), heapFrees (heapStats r))) result
        literalOf = CValLit
        staticFloat = declaration "staticFloat" [] (CLet (param 0) (LValArg (ALit (floatLiteral 1.5))) (returning 0))
        staticFloatWrapped = declaration "staticFloatWrapped" [] (CLet (param 0) (LValDirect (ident "staticFloat") []) (returning 0))
        staticString = declaration "staticString" [] (CLet (param 0) (LValArg (ALit (LitString "hello"))) (returning 0))
        bigLiteral = declaration "bigLiteral" [] (CLet (param 0) (LValArg (ALit (LitInt (2 ^ (62 :: Int))))) (returning 0))
        identity1 = declaration "identity1" [param 0] (returning 0)
        floatAdd = declaration "floatAdd" [] (CLet (param 0) (LValArg (ALit (floatLiteral 1.5))) (CLet (param 1) (LValArg (ALit (floatLiteral 2.5))) (CLet (param 2) (LValPrim (LPrimPure FloatAdd) [local 0, local 1]) (CDec (var 0) (CDec (var 1) (returning 2))))))
        stringAppend = declaration "stringAppend" [] (CLet (param 0) (LValArg (ALit (LitString "ab"))) (CLet (param 1) (LValArg (ALit (LitString "cd"))) (CLet (param 2) (LValPrim (LPrimPure StringAppend) [local 0, local 1]) (CDec (var 0) (CDec (var 1) (returning 2))))))
        bigAdd = declaration "bigAdd" [] (CLet (param 0) (LValArg (ALit (LitInt (2 ^ (62 :: Int))))) (CLet (param 1) (LValArg (ALit (LitInt (2 ^ (62 :: Int))))) (CLet (param 2) (LValPrim (LPrimPure IntAdd) [local 0, local 1]) (CDec (var 0) (CDec (var 1) (returning 2))))))
        toList = declaration "toList" [] (CLet (param 0) (LValArg (ALit (LitString "ab"))) (CLet (param 1) (LValPrim (LPrimPure StringToList) [local 0]) (CDec (var 0) (returning 1))))
        indexed = declaration "indexed" [] (CLet (param 0) (LValArg (ALit (LitString "ab"))) (CLet (param 1) (LValPrim (LPrimPure StringIndex) [local 0, lit 1]) (CDec (var 0) (returning 1))))
        fromList = declaration "fromList" [param 0] (CLet (param 1) (LValPrim (LPrimPure ListToString) [local 0]) (CDec (var 0) (returning 1)))
        floatCase name literal =
            declaration
                name
                []
                ( CLet
                    (param 0)
                    (LValArg (ALit literal))
                    ( CLet
                        (param 1)
                        (LValPrim (LPrimPure FloatAdd) [local 0, local 0])
                        (CDec (var 0) (CCase (var 1) [AltLit (floatLiteral 0.0) (CDec (var 1) (CReturn (lit 1))), AltDefault (CDec (var 1) (CReturn (lit 2)))]))
                    )
                )
        negativeZero = declaration "negativeZero" [] (CLet (param 0) (LValArg (ALit (floatLiteral 0.0))) (CLet (param 1) (LValPrim (LPrimPure FloatNeg) [local 0]) (CDec (var 0) (CCase (var 1) [AltLit (floatLiteral 0.0) (CDec (var 1) (CReturn (lit 1))), AltDefault (CDec (var 1) (CReturn (lit 2)))]))))
        notANumber = floatCase "notANumber" (floatLiteral (castWord64ToDouble 0x7FF8000000000000))
        run declarations name arguments = simulate defaultHeapOptions declarations name arguments
        chars :: String -> CValue
        chars = foldr (\c rest -> CValCon consTag [CValLit (LitChar c), rest]) nil
    assert (boxed (run [staticFloat] "staticFloat" []) == Right (literalOf (floatLiteral 1.5), 0, 0)) "a source float literal is a static object"
    assert (boxed (run [staticFloat, staticFloatWrapped] "staticFloatWrapped" []) == Right (literalOf (floatLiteral 1.5), 0, 0)) "a static float returned through a call allocates nothing"
    assert (boxed (run [staticString] "staticString" []) == Right (literalOf (LitString "hello"), 0, 0)) "a source string literal is a static object"
    assert (boxed (run [bigLiteral] "bigLiteral" []) == Right (literalOf (LitInt (2 ^ (62 :: Int))), 1, 1)) "a source big integer allocates once"
    assert (boxed (run [identity1] "identity1" [literalOf (floatLiteral 2.5)]) == Right (literalOf (floatLiteral 2.5), 1, 1)) "an external float argument is one object"
    assert (boxed (run [identity1] "identity1" [literalOf (LitString "ab")]) == Right (literalOf (LitString "ab"), 1, 1)) "an external string argument is one object"
    assert (boxed (run [identity1] "identity1" [literalOf (LitString "")]) == Right (literalOf (LitString ""), 0, 0)) "an external empty string is immediate"
    assert (boxed (run [floatAdd] "floatAdd" []) == Right (literalOf (floatLiteral 4.0), 1, 1)) "a float sum allocates one object"
    assert (boxed (run [stringAppend] "stringAppend" []) == Right (literalOf (LitString "abcd"), 1, 1)) "a string append allocates one object"
    assert (boxed (run [bigAdd] "bigAdd" []) == Right (literalOf (LitInt (2 ^ (63 :: Int))), 3, 3) && fmap (heapPeakLiveObjects . heapStats) (run [bigAdd] "bigAdd" []) == Right 3) "a boxed integer sum allocates two operands and a result"
    assert (boxed (run [toList] "toList" []) == Right (chars "ab", 2, 2)) "a string becomes freshly allocated cells"
    assert (boxed (run [indexed] "indexed" []) == Right (CValCon justTag [CValLit (LitChar 'b')], 1, 1)) "an index result allocates its constructor"
    assert (boxed (run [fromList] "fromList" [chars "hi"]) == Right (literalOf (LitString "hi"), 3, 3)) "a primitive reads an imported list recursively"
    assert (boxed (run [negativeZero] "negativeZero" []) == Right (literalOf (LitInt 2), 1, 1)) "negative zero reaches the default pattern"
    assert (boxed (run [notANumber] "notANumber" []) == Right (literalOf (LitInt 2), 1, 1)) "a NaN never matches a literal pattern"
    assert (run [floatAdd] "floatAdd" [] == run [floatAdd] "floatAdd" []) "boxed results are deterministic"

    -- arrays
    let newOf count initial = LValPrim (LPrimPure ArrayNew) [count, initial]
        setOf array index replacement = LValPrim (LPrimPure ArraySet) [array, index, replacement]
        arrayNewed = declaration "arrayNewed" [] (CLet (param 0) (newOf (lit 3) (lit 7)) (returning 0))
        arrayEmpty = declaration "arrayEmpty" [] (CLet (param 0) (newOf (lit 0) (lit 7)) (returning 0))
        arrayUnique = declaration "arrayUnique" [] (CLet (param 0) (newOf (lit 2) (lit 0)) (CLet (param 1) (setOf (local 0) (lit 1) (lit 9)) (returning 1)))
        arrayShared =
            declaration
                "arrayShared"
                []
                ( CLet
                    (param 0)
                    (newOf (lit 2) (lit 0))
                    ( CInc
                        (var 0)
                        ( CLet
                            (param 1)
                            (setOf (local 0) (lit 0) (lit 5))
                            ( CLet
                                (param 2)
                                (LValPrim (LPrimPure ArrayGet) [local 0, lit 0])
                                (CDec (var 0) (CLet (param 3) (LValCtor consTag [local 2, local 1]) (returning 3)))
                            )
                        )
                    )
                )
        arrayOfLists =
            declaration
                "arrayOfLists"
                []
                ( CLet
                    (param 0)
                    (LValCtor nilTag [])
                    ( CLet
                        (param 1)
                        (LValCtor consTag [lit 1, local 0])
                        (CLet (param 2) (newOf (lit 2) (local 1)) (CDec (var 1) (returning 2)))
                    )
                )
        arrayInput = declaration "arrayInput" [param 0] (CLet (param 1) (LValPrim (LPrimPure ArrayGet) [local 0, lit 1]) (CDec (var 0) (returning 1)))
        listOne = CValCon consTag [CValLit (LitInt 1), nil]
        ints = map (CValLit . LitInt)
    assert (boxed (run [arrayNewed] "arrayNewed" []) == Right (CValArray (ints [7, 7, 7]), 1, 1)) "a new array is one object"
    assert (boxed (run [arrayEmpty] "arrayEmpty" []) == Right (CValArray [], 1, 1)) "a zero-length array is still an object"
    assert (boxed (run [arrayUnique] "arrayUnique" []) == Right (CValArray (ints [0, 9]), 1, 1)) "a unique update allocates nothing more"
    assert
        ( boxed (run [arrayShared] "arrayShared" [])
            == Right (CValCon consTag [CValLit (LitInt 0), CValArray (ints [5, 0])], 3, 3)
        )
        "a shared update copies and leaves the original readable"
    assert (boxed (run [arrayOfLists] "arrayOfLists" []) == Right (CValArray [listOne, listOne], 2, 2)) "an array holds one reference per slot to a heap element"
    assert (boxed (run [arrayInput] "arrayInput" [CValArray [listOne, nil]]) == Right (nil, 2, 2)) "an imported array drains with its elements"
    assert (run [arrayUnique] "arrayUnique" [] == run [arrayUnique] "arrayUnique" []) "array runs are deterministic"

    -- rejections
    let leak = declaration "leak" [param 0] (CReturn (lit 1))
    assert (simulate defaultHeapOptions [leak] "leak" [list [1]] == Left (HeapInvalidModule [RCLeakedReferences (ident "leak") [(var 0, 1)]])) "an unbalanced module is rejected before execution"
    let spin = declaration "spin" [] (CTailCall (ident "spin") [])
    assert (simulate defaultHeapOptions{heapStepLimit = 50} [spin] "spin" [] == Left (HeapStepLimitExceeded 50)) "a runaway loop hits the step limit"
    assert (simulate defaultHeapOptions{heapStepLimit = 0} [spin] "spin" [] == Left (HeapInvalidStepLimit 0)) "a non-positive step limit is rejected"
    let target = declaration "target" [param 0, param 1] (CDec (var 1) (CReturn (local 0)))
        papper = declaration "papper" [] (CLet (param 0) (LValPap (ident "target") [lit 1]) (CReturn (local 0)))
    assert (simulate defaultHeapOptions [target, papper] "papper" [] == Left (HeapUnsupported FeatureInput)) "a partial application has no public value representation"
    assert (simulate defaultHeapOptions [mapInc] "mapInc" [] == Left (HeapArityMismatch (ident "mapInc") 1 0)) "the entry arity is checked"
