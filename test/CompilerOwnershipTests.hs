{-# LANGUAGE OverloadedStrings #-}

module CompilerOwnershipTests (testCompilerOwnership) where

import AST (Identifier (..), Literal (..), PrimOp (..))
import Compiler.LCNF
import Compiler.LCNF.Lint (lintClosedLCNF)
import Compiler.LCNF.Ownership (inferBorrowing)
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
