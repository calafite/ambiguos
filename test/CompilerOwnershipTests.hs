{-# LANGUAGE OverloadedStrings #-}

module CompilerOwnershipTests (testCompilerOwnership) where

import AST (Identifier (..), Literal (..), PrimOp (..))
import Compiler.LCNF
import Compiler.LCNF.Eval (CValue (..), evalLCNF)
import Compiler.LCNF.Lint (lintClosedLCNF)
import Compiler.LCNF.Ownership (OwnershipError (..), inferBorrowing, insertReferenceCounts)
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

succTag :: CtorTag
succTag = CtorTag 1 (Identifier "Succ") 1 False

declaration :: String -> [Param] -> Code -> FunDecl
declaration name params body = FunDecl (ident name) params RBoxed body False Small 0

moduleOf :: [FunDecl] -> CModule
moduleOf declarations =
    CModule
        { cmoduleConstructors = Map.fromList [(ctorName succTag, succTag)]
        , cmoduleDeclarations = Map.fromList [(funName d, d) | d <- declarations]
        }

returning :: Int -> Code
returning = CReturn . local

-- | The inferred borrowed flags of each declaration's parameters.
borrowedFlags :: [FunDecl] -> String -> Maybe [Bool]
borrowedFlags declarations name = do
    inferred <- either (const Nothing) Just (inferBorrowing (moduleOf declarations))
    map paramBorrowed . funParams <$> Map.lookup (ident name) (cmoduleDeclarations inferred)

joinFlags :: [FunDecl] -> String -> Maybe [Bool]
joinFlags declarations name = do
    inferred <- either (const Nothing) Just (inferBorrowing (moduleOf declarations))
    body <- funBody <$> Map.lookup (ident name) (cmoduleDeclarations inferred)
    case body of
        CJoin _ params _ _ -> Just (map paramBorrowed params)
        _ -> Nothing

testCompilerOwnership :: IO ()
testCompilerOwnership = do
    let readOnly =
            declaration "readOnly" [param 0]
                ( CCase (var 0)
                    [AltLit (LitInt 0) (CReturn (lit 1)), AltDefault (CLet (param 1) (LValPrim (LPrimPure IntAdd) [local 0, lit 1]) (returning 1))]
                )
    assert (borrowedFlags [readOnly] "readOnly" == Just [True]) "a scrutinized, primitive-only parameter stays borrowed"

    let returned = declaration "returned" [param 0] (returning 0)
        aliased = declaration "aliased" [param 0] (CLet (param 1) (LValArg (local 0)) (CLet (param 2) (LValArg (local 1)) (returning 2)))
    assert (borrowedFlags [returned] "returned" == Just [False]) "a returned parameter is owned"
    assert (borrowedFlags [aliased] "aliased" == Just [False]) "a parameter returned through aliases is owned"

    let stored = declaration "stored" [param 0] (CLet (param 1) (LValCtor succTag [local 0]) (returning 1))
        captured = declaration "captured" [param 0] (CLet (param 1) (LValPap (ident "pair") [local 0]) (returning 1))
        pair = declaration "pair" [param 0, param 1] (CLet (param 2) (LValPrim (LPrimPure IntAdd) [local 0, local 1]) (returning 2))
    assert (borrowedFlags [stored] "stored" == Just [False]) "a constructor field is owned"
    assert (borrowedFlags [captured, pair] "captured" == Just [False]) "a partial-application capture is owned"

    let applied = declaration "applied" [param 0, param 1] (CLet (param 2) (LValApp (var 0) [local 1]) (returning 2))
    assert (borrowedFlags [applied] "applied" == Just [True, False]) "an unknown call owns its argument but only borrows the function"

    let chainA = declaration "chainA" [param 0] (CLet (param 1) (LValDirect (ident "chainB") [local 0]) (returning 1))
        chainB = declaration "chainB" [param 0] (CLet (param 1) (LValDirect (ident "chainC") [local 0]) (returning 1))
        chainC = declaration "chainC" [param 0] (returning 0)
    assert
        (all (\name -> borrowedFlags [chainA, chainB, chainC] name == Just [False]) ["chainA", "chainB", "chainC"])
        "ownership propagates up a direct-call chain"
    let ping =
            declaration "ping" [param 0, param 1]
                (CCase (var 0) [AltLit (LitInt 0) (returning 1), AltDefault (CLet (param 2) (LValDirect (ident "pong") [local 0, local 1]) (returning 2))])
        pong = declaration "pong" [param 0, param 1] (CLet (param 2) (LValDirect (ident "ping") [local 0, local 1]) (returning 2))
    assert (all (\name -> borrowedFlags [ping, pong] name == Just [True, False]) ["ping", "pong"]) "mutual recursion reaches the fixed point"

    let readsOnly = declaration "readsOnly" [param 0] (CLet (param 1) (LValPrim (LPrimPure IntAdd) [local 0, lit 1]) (returning 1))
        forwards = declaration "forwards" [param 0] (CLet (param 1) (LValDirect (ident "readsOnly") [local 0]) (returning 1))
    assert (borrowedFlags [readsOnly, forwards] "forwards" == Just [True]) "a borrowed callee parameter does not force the caller's argument owned"

    let looping =
            declaration "looping" [param 0, param 1]
                ( CJoin (JoinId 0) [param 2, param 3]
                    ( CCase (var 2)
                        [ AltLit (LitInt 0) (returning 3)
                        , AltDefault (CLet (param 4) (LValPrim (LPrimPure IntSub) [local 2, lit 1]) (CJump (JoinId 0) [local 4, local 3]))
                        ]
                    )
                    (CJump (JoinId 0) [local 0, local 1])
                )
    assert (joinFlags [looping] "looping" == Just [False, False]) "a jump transfers control for good, so both boxed join parameters are owned"
    assert (borrowedFlags [looping] "looping" == Just [False, False]) "the initial jump passes ownership from the function's parameters"
    let erasedJoin = declaration "erasedJoin" [param 0] (CJoin (JoinId 0) [Param (var 1) RErased False] (returning 1) (CJump (JoinId 0) [AErased]))
    assert (joinFlags [erasedJoin] "erasedJoin" == Just [True]) "an erased join parameter stays borrowed"

    let tailA = declaration "tailA" [param 0] (CTailCall (ident "tailB") [local 0])
        tailB = declaration "tailB" [param 0] (CTailCall (ident "readsOnly") [local 0])
        tailChain = [readsOnly, tailA, tailB]
    assert (borrowedFlags [readsOnly, forwards] "readsOnly" == Just [True]) "a read-only function stays borrowed under an ordinary call"
    assert (all (\name -> borrowedFlags tailChain name == Just [False]) ["readsOnly", "tailA", "tailB"]) "a tail call owns its target's boxed parameters and the demand reaches the chain's callers"
    let erasedSink = declaration "erasedSink" [Param (var 0) RErased False] (CReturn (lit 1))
        erasedTailer = declaration "erasedTailer" [param 0] (CTailCall (ident "erasedSink") [local 0])
    assert (borrowedFlags [erasedSink, erasedTailer] "erasedSink" == Just [True]) "an erased tail-call target parameter stays borrowed"
    assert (borrowedFlags [erasedSink, erasedTailer] "erasedTailer" == Just [True]) "an erased tail-call target does not force the caller's argument owned"

    let erased = declaration "erased" [Param (var 0) RErased False] (returning 0)
    assert (borrowedFlags [erased] "erased" == Just [True]) "an erased parameter is always borrowed"

    let erasedForward = declaration "erasedForward" [param 0] (CLet (param 1) (LValDirect (ident "erased") [local 0]) (returning 1))
        erasedChain = declaration "erasedChain" [Param (var 0) RErased False] (CLet (param 1) (LValDirect (ident "erased") [local 0]) (returning 1))
        erasedProgram = [erased, erasedForward, erasedChain]
    assert (borrowedFlags erasedProgram "erasedForward" == Just [True]) "passing a boxed value to an erased parameter does not own it"
    assert (borrowedFlags erasedProgram "erasedChain" == Just [True]) "an erased parameter forwarded to an erased parameter stays borrowed"
    assert
        ( case inferBorrowing (moduleOf erasedProgram) of
            Right inferred -> inferBorrowing inferred == Right inferred
            Left _ -> False
        )
        "erased-only inference is idempotent"

    let broken = moduleOf [declaration "broken" [param 0] (returning 9)]
    assert (inferBorrowing broken == Left (either id (const []) (lintClosedLCNF broken))) "malformed input returns the lint errors"

    let representative = moduleOf [applied, looping, chainA, chainB, chainC, readOnly]
    assert
        ( case inferBorrowing representative of
            Right inferred -> inferBorrowing inferred == Right inferred
            Left _ -> False
        )
        "inference is idempotent"
    testReferenceCountInsertion

countedBody :: [FunDecl] -> String -> Maybe Code
countedBody declarations name = do
    after <- either (const Nothing) Just (insertReferenceCounts (moduleOf declarations))
    funBody <$> Map.lookup (ident name) (cmoduleDeclarations after)

testReferenceCountInsertion :: IO ()
testReferenceCountInsertion = do
    let v = var
        inc = CInc . v
        dec = CDec . v
        ownsArg = declaration "ownsArg" [param 0] (returning 0)
        readsOnly = declaration "readsOnly" [param 0] (CLet (param 1) (LValPrim (LPrimPure IntAdd) [local 0, lit 1]) (returning 1))

    assert (countedBody [ownsArg] "ownsArg" == Just (inc 0 (dec 0 (returning 0)))) "an owned parameter is retained for the result and released at the return"
    assert
        (countedBody [readsOnly] "readsOnly" == Just (CLet (param 1) (LValPrim (LPrimPure IntAdd) [local 0, lit 1]) (inc 1 (dec 1 (returning 1)))))
        "a borrowed parameter is never released and its fresh result is balanced"

    let aliasFn = declaration "aliasFn" [param 0] (CLet (param 1) (LValArg (local 0)) (returning 1))
        ctorFn = declaration "ctorFn" [param 0] (CLet (param 1) (LValCtor succTag [local 0]) (returning 1))
    assert (countedBody [aliasFn] "aliasFn" == Just (inc 0 (CLet (param 1) (LValArg (local 0)) (inc 1 (dec 0 (dec 1 (returning 1))))))) "an alias takes its own reference"
    assert (countedBody [ctorFn] "ctorFn" == Just (inc 0 (CLet (param 1) (LValCtor succTag [local 0]) (inc 1 (dec 0 (dec 1 (returning 1))))))) "a constructor field takes a reference"
    assert
        ( case countedBody [declaration "papFn" [param 0] (CLet (param 1) (LValPap (ident "pair") [local 0]) (returning 1)), declaration "pair" [param 0, param 1] (CLet (param 2) (LValPrim (LPrimPure IntAdd) [local 0, local 1]) (returning 2))] "papFn" of
            Just (CInc captured (CLet _ (LValPap _ _) _)) -> captured == v 0
            _ -> False
        )
        "a partial-application capture takes a reference"

    let callers =
            [ ownsArg
            , readsOnly
            , declaration "caller" [param 0, param 1]
                ( CLet (param 2) (LValDirect (ident "ownsArg") [local 0])
                    (CLet (param 3) (LValDirect (ident "readsOnly") [local 1]) (returning 3))
                )
            ]
    assert
        ( countedBody callers "caller"
            == Just
                ( inc 0
                    ( CLet (param 2) (LValDirect (ident "ownsArg") [local 0])
                        (CLet (param 3) (LValDirect (ident "readsOnly") [local 1]) (inc 3 (dec 0 (dec 2 (dec 3 (returning 3))))))
                    )
                )
        )
        "only owned direct-call positions take references"
    assert
        ( countedBody [declaration "applied" [param 0, param 1] (CLet (param 2) (LValApp (var 0) [local 1]) (returning 2))] "applied"
            == Just (inc 1 (CLet (param 2) (LValApp (var 0) [local 1]) (inc 2 (dec 1 (dec 2 (returning 2))))))
        )
        "an unknown call hands over its argument but only borrows the function"

    let branching =
            declaration "branching" [param 0, param 1]
                (CCase (var 0) [AltCtor succTag [var 2] (returning 2), AltDefault (returning 1)])
    assert
        ( countedBody [branching] "branching"
            == Just (CCase (var 0) [AltCtor succTag [var 2] (inc 2 (dec 1 (dec 2 (returning 2)))), AltDefault (inc 1 (dec 1 (returning 1)))])
        )
        "every branch releases the outer and projected owners"

    let looping =
            declaration "looping" [param 0, param 1]
                ( CJoin (JoinId 0) [param 2, param 3]
                    ( CCase (var 2)
                        [ AltLit (LitInt 0) (returning 3)
                        , AltDefault (CLet (param 4) (LValPrim (LPrimPure IntSub) [local 2, lit 1]) (CJump (JoinId 0) [local 4, local 3]))
                        ]
                    )
                    (CJump (JoinId 0) [local 0, local 1])
                )
    assert
        ( countedBody [looping] "looping"
            == Just
                ( CJoin (JoinId 0) [param 2, param 3]
                    ( CCase (var 2)
                        [ AltLit (LitInt 0) (inc 3 (dec 0 (dec 1 (dec 2 (dec 3 (returning 3))))))
                        , AltDefault
                            ( CLet (param 4) (LValPrim (LPrimPure IntSub) [local 2, lit 1])
                                (inc 4 (inc 3 (dec 2 (dec 3 (dec 4 (CJump (JoinId 0) [local 4, local 3]))))))
                            )
                        ]
                    )
                    (inc 0 (inc 1 (CJump (JoinId 0) [local 0, local 1])))
                )
        )
        "a jump transfers its arguments, releases old join values and keeps the outer owners"

    let floatFn = declaration "floatFn" [param 0] (CLet (param 1) (LValPrim (LPrimPure FloatAdd) [local 0, ALit (LitFloat 1.5)]) (returning 1))
        stringFn = declaration "stringFn" [param 0] (CLet (param 1) (LValCtor succTag [ALit (LitString "s")]) (returning 1))
    assert
        ( countedBody [floatFn] "floatFn"
            == Just (CLet (param 2) (LValArg (ALit (LitFloat 1.5))) (CLet (param 1) (LValPrim (LPrimPure FloatAdd) [local 0, local 2]) (inc 1 (dec 1 (dec 2 (returning 1))))))
        )
        "a float borrowed by a primitive is materialized and released"
    assert
        ( countedBody [stringFn] "stringFn"
            == Just (CLet (param 2) (LValArg (ALit (LitString "s"))) (inc 2 (CLet (param 1) (LValCtor succTag [local 2]) (inc 1 (dec 1 (dec 2 (returning 1)))))))
        )
        "a string stored in a constructor is retained and transferred"

    let annotated name = declaration name [param 0] (inc 0 (returning 0))
    assert (insertReferenceCounts (moduleOf [annotated "b", annotated "a"]) == Left (OwnershipAlreadyAnnotated (ident "a"))) "annotated input is rejected by declaration order"
    let broken = moduleOf [declaration "broken" [param 0] (returning 9)]
    assert (insertReferenceCounts broken == Left (OwnershipInvalid (either id (const []) (lintClosedLCNF broken)))) "malformed input maps the lint errors"

    let representative = moduleOf [looping, readsOnly, ownsArg, branching]
        counted = insertReferenceCounts representative
        ground = CValLit . LitInt
    assert (counted == insertReferenceCounts representative) "insertion is deterministic"
    assert
        ( case counted of
            Right after ->
                lintClosedLCNF after == Right ()
                    && evalLCNF representative (ident "looping") [ground 3, ground 77] == evalLCNF after (ident "looping") [ground 3, ground 77]
                    && evalLCNF after (ident "looping") [ground 3, ground 77] == Right (ground 77)
                    && evalLCNF after (ident "readsOnly") [ground 5] == Right (ground 6)
            Left _ -> False
        )
        "counted modules lint and evaluate like the originals"
