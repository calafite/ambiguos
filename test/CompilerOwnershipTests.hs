{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-08
-- modified: 2026-12-25

module CompilerOwnershipTests (testCompilerOwnership) where

import AST (Identifier (..), Literal (..), PrimOp (..))
import Compiler.LCNF
import Compiler.LCNF.Eval (CValue (..), LCNFEvalError (..), evalLCNF)
import Compiler.LCNF.Heap (HeapResult (..), HeapStats (..), defaultHeapOptions, simulateHeap)
import Compiler.LCNF.Lint (lintClosedLCNF)
import Compiler.LCNF.Ownership (OwnershipError (..), inferBorrowing, insertReferenceCounts)
import Compiler.LCNF.Pretty (renderCModule)
import Compiler.LCNF.RC (lintRC)
import Compiler.LCNF.Reuse (reuseConstructors)
import Compiler.LIR (LPrimOp (..))
import Compiler.LIR.Eval (EvalError (..))
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import Support (assert, floatLiteral)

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
    testConstructorReuse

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

    assert (countedBody [ownsArg] "ownsArg" == Just (returning 0)) "an owned parameter is moved into the result"
    assert
        (countedBody [readsOnly] "readsOnly" == Just (CLet (param 1) (LValPrim (LPrimPure IntAdd) [local 0, lit 1]) (returning 1)))
        "a borrowed parameter is never released and its fresh result is moved out"

    let aliasFn = declaration "aliasFn" [param 0] (CLet (param 1) (LValArg (local 0)) (returning 1))
        ctorFn = declaration "ctorFn" [param 0] (CLet (param 1) (LValCtor succTag [local 0]) (returning 1))
    assert (countedBody [aliasFn] "aliasFn" == Just (CLet (param 1) (LValArg (local 0)) (returning 1))) "a last-use alias takes over the reference"
    assert (countedBody [ctorFn] "ctorFn" == Just (CLet (param 1) (LValCtor succTag [local 0]) (returning 1))) "a last-use constructor field moves the reference"
    assert
        ( case countedBody [declaration "papFn" [param 0] (CLet (param 1) (LValPap (ident "pair") [local 0]) (returning 1)), declaration "pair" [param 0, param 1] (CLet (param 2) (LValPrim (LPrimPure IntAdd) [local 0, local 1]) (returning 2))] "papFn" of
            Just (CLet _ (LValPap _ [AVar captured]) (CReturn _)) -> captured == v 0
            _ -> False
        )
        "a last-use partial-application capture moves the reference"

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
                ( CLet (param 2) (LValDirect (ident "ownsArg") [local 0])
                    (CLet (param 3) (LValDirect (ident "readsOnly") [local 1]) (dec 2 (returning 3)))
                )
        )
        "only owned direct-call positions give up references"
    assert
        ( countedBody [declaration "applied" [param 0, param 1] (CLet (param 2) (LValApp (var 0) [local 1]) (returning 2))] "applied"
            == Just (CLet (param 2) (LValApp (var 0) [local 1]) (returning 2))
        )
        "an unknown call hands over its argument but only borrows the function"

    let branching =
            declaration "branching" [param 0, param 1]
                (CCase (var 0) [AltCtor succTag [var 2] (returning 2), AltDefault (returning 1)])
    assert
        ( countedBody [branching] "branching"
            == Just (CCase (var 0) [AltCtor succTag [var 2] (dec 1 (returning 2)), AltDefault (returning 1)])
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
                        [ AltLit (LitInt 0) (dec 0 (dec 1 (dec 2 (returning 3))))
                        , AltDefault
                            ( CLet (param 4) (LValPrim (LPrimPure IntSub) [local 2, lit 1])
                                (dec 2 (CJump (JoinId 0) [local 4, local 3]))
                            )
                        ]
                    )
                    (inc 0 (inc 1 (CJump (JoinId 0) [local 0, local 1])))
                )
        )
        "a jump transfers its arguments, releases old join values and keeps the outer owners"

    let floatFn = declaration "floatFn" [param 0] (CLet (param 1) (LValPrim (LPrimPure FloatAdd) [local 0, ALit (floatLiteral 1.5)]) (returning 1))
        stringFn = declaration "stringFn" [param 0] (CLet (param 1) (LValCtor succTag [ALit (LitString "s")]) (returning 1))
    assert
        ( countedBody [floatFn] "floatFn"
            == Just (CLet (param 2) (LValArg (ALit (floatLiteral 1.5))) (CLet (param 1) (LValPrim (LPrimPure FloatAdd) [local 0, local 2]) (dec 2 (returning 1))))
        )
        "a float borrowed by a primitive is materialized and released"
    assert
        ( countedBody [stringFn] "stringFn"
            == Just (CLet (param 2) (LValArg (ALit (LitString "s"))) (CLet (param 1) (LValCtor succTag [local 2]) (returning 1)))
        )
        "a string stored in a constructor is moved"

    -- multiplicity: the original reference goes to the rightmost occurrence
    let twice = declaration "twice" [param 0] (CLet (param 1) (LValCtor consTag [local 0, local 0]) (returning 1))
        twiceLive =
            declaration "twiceLive" [param 0]
                (CLet (param 1) (LValCtor consTag [local 0, local 0]) (CLet (param 2) (LValPrim (LPrimPure IntAdd) [local 0, lit 1]) (returning 1)))
        countedIn declarations name = do
            after <- either (const Nothing) Just (insertReferenceCounts (reuseModule declarations))
            funBody <$> Map.lookup (ident name) (cmoduleDeclarations after)
    assert (countedIn [twice] "twice" == Just (inc 0 (CLet (param 1) (LValCtor consTag [local 0, local 0]) (returning 1)))) "a duplicated last use takes one reference and moves the original"
    assert
        ( countedIn [twiceLive] "twiceLive"
            == Just (inc 0 (inc 0 (CLet (param 1) (LValCtor consTag [local 0, local 0]) (CLet (param 2) (LValPrim (LPrimPure IntAdd) [local 0, lit 1]) (dec 0 (dec 2 (returning 1)))))))
        )
        "a duplicated use of a live value takes two references and keeps the original"

    let annotated name = declaration name [param 0] (inc 0 (returning 0))
    testArrayOwnership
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

consTag, nilTag :: CtorTag
consTag = CtorTag 1 (Identifier ":") 2 False
nilTag = CtorTag 0 (Identifier "[]") 0 False

reuseModule :: [FunDecl] -> CModule
reuseModule declarations =
    CModule
        { cmoduleConstructors = Map.fromList [(ctorName t, t) | t <- [consTag, nilTag, succTag]]
        , cmoduleDeclarations = Map.fromList [(funName d, d) | d <- declarations]
        }

codeValues :: Code -> [LetVal]
codeValues code = case code of
    CLet _ value rest -> value : codeValues rest
    CLetRec bindings rest -> map snd bindings ++ codeValues rest
    CJoin _ _ rhs body -> codeValues rhs ++ codeValues body
    CCase _ alternatives -> concatMap alternativeValues alternatives
    CInc _ rest -> codeValues rest
    CDec _ rest -> codeValues rest
    _ -> []
  where
    alternativeValues alternative = case alternative of
        AltCtor _ _ body -> codeValues body
        AltLit _ body -> codeValues body
        AltDefault body -> codeValues body

testConstructorReuse :: IO ()
testConstructorReuse = do
    let owned n = Param (var n) RBoxed False
        borrowed n = Param (var n) RBoxed True
        rebuild params =
            declaration "rebuild" params
                ( CCase (var 0)
                    [ AltCtor consTag [var 1, var 2] (CLet (param 3) (LValCtor consTag [local 1, local 2]) (returning 3))
                    , AltDefault (CReturn (lit 0))
                    ]
                )
        isReset value = case value of LValReset _ _ -> True; _ -> False
        isReuse value = case value of LValReuse {} -> True; _ -> False
        count predicate cmodule = length [() | d <- Map.elems (cmoduleDeclarations cmodule), value <- codeValues (funBody d), predicate value]
        ownedModule = reuseModule [rebuild [owned 0]]
        reused = reuseConstructors ownedModule

    assert (fmap funBody (Map.lookup (ident "rebuild") (cmoduleDeclarations reused)) == Just (CCase (var 0) [AltCtor consTag [var 1, var 2] (CLet (param 4) (LValReset (var 0) 2) (CLet (param 3) (LValReuse (var 4) consTag [local 1, local 2]) (returning 3))), AltDefault (CReturn (lit 0))])) "an owned scrutinee is reset and its rebuild becomes a reuse"
    assert (reuseConstructors reused == reused && reuseConstructors ownedModule == reused) "reuse is deterministic and idempotent"
    assert (reuseConstructors (reuseModule [rebuild [borrowed 0]]) == reuseModule [rebuild [borrowed 0]]) "a borrowed scrutinee is left alone"

    let stillUsed =
            declaration "stillUsed" [owned 0]
                (CCase (var 0) [AltCtor consTag [var 1, var 2] (CLet (param 3) (LValCtor consTag [local 1, local 2]) (CLet (param 4) (LValPrim (LPrimPure IntAdd) [local 0, lit 1]) (returning 3))), AltDefault (CReturn (lit 0))])
        tooSmall =
            declaration "tooSmall" [owned 0]
                (CCase (var 0) [AltCtor succTag [var 1] (CLet (param 2) (LValCtor consTag [local 1, local 1]) (returning 2)), AltDefault (CReturn (lit 0))])
        nested =
            declaration "nested" [owned 0, owned 5]
                ( CCase (var 0)
                    [ AltCtor consTag [var 1, var 2]
                        (CCase (var 5) [AltDefault (CLet (param 3) (LValCtor consTag [local 1, local 2]) (returning 3))])
                    , AltDefault (CReturn (lit 0))
                    ]
                )
        joined =
            declaration "joined" [owned 0]
                ( CCase (var 0)
                    [ AltCtor consTag [var 1, var 2]
                        (CJoin (JoinId 0) [param 4] (returning 4) (CLet (param 3) (LValCtor consTag [local 1, local 2]) (CJump (JoinId 0) [local 3])))
                    , AltDefault (CReturn (lit 0))
                    ]
                )
    mapM_
        (\(name, d) -> assert (reuseConstructors (reuseModule [d]) == reuseModule [d]) (name ++ " is not transformed"))
        [("a branch that still uses the scrutinee", stillUsed), ("a constructor too large for the block", tooSmall), ("an allocation beneath a join", joined)]
    let nestedReused = reuseConstructors (reuseModule [nested])
    assert (count isReset nestedReused == 1 && count isReuse nestedReused == 1 && reuseConstructors nestedReused == nestedReused) "an allocation under a nested case is reused once, idempotently"

    let twoAllocations =
            declaration "two" [owned 0]
                ( CCase (var 0)
                    [ AltCtor consTag [var 1, var 2]
                        (CLet (param 3) (LValCtor succTag [local 1]) (CLet (param 4) (LValCtor consTag [local 1, local 2]) (CLet (param 5) (LValPrim (LPrimPure IntAdd) [lit 1, lit 2]) (returning 4))))
                    , AltDefault (CReturn (lit 0))
                    ]
                )
        twoReused = reuseConstructors (reuseModule [twoAllocations])
    assert (count isReset twoReused == 1 && count isReuse twoReused == 1 && count (\v -> case v of LValCtor {} -> True; _ -> False) twoReused == 1) "only the first eligible allocation is reused"
    assert (fmap funBody (Map.lookup (ident "two") (cmoduleDeclarations twoReused)) == Just (CCase (var 0) [AltCtor consTag [var 1, var 2] (CLet (param 6) (LValReset (var 0) 1) (CLet (param 3) (LValReuse (var 6) succTag [local 1]) (CLet (param 4) (LValCtor consTag [local 1, local 2]) (CLet (param 5) (LValPrim (LPrimPure IntAdd) [lit 1, lit 2]) (returning 4))))), AltDefault (CReturn (lit 0))])) "the reuse takes the first allocation with a fresh token"

    let nullary = declaration "nullary" [owned 0] (CCase (var 0) [AltCtor consTag [var 1, var 2] (CLet (param 3) (LValCtor nilTag []) (returning 3)), AltDefault (CReturn (lit 0))])
        nullaryReused = reuseConstructors (reuseModule [nullary])
    assert (count isReset nullaryReused == 1 && any (\v -> case v of LValReset _ 0 -> True; _ -> False) (concatMap (codeValues . funBody) (Map.elems (cmoduleDeclarations nullaryReused)))) "a nullary target resets with capacity zero"

    -- through the full pass: counts verify and evaluation is unchanged
    let listOf values = foldr (\n rest -> CValCon consTag [CValLit (LitInt n), rest]) (CValCon nilTag []) values
        pass = insertReferenceCounts ownedModule
    assert
        ( case pass of
            Right counted ->
                count isReset counted == 1 && count isReuse counted == 1
                    && evalLCNF counted (ident "rebuild") [listOf [1, 2]] == evalLCNF ownedModule (ident "rebuild") [listOf [1, 2]]
                    && "reset %0 min=2" `Text.isInfixOf` renderCModule counted
                    && "reuse %" `Text.isInfixOf` renderCModule counted
            Left _ -> False
        )
        "counted reuse verifies, renders and evaluates like the original"
    assert
        ( case insertReferenceCounts (reuseModule [declaration "scrutinize" [borrowed 0] (CCase (var 0) [AltCtor consTag [var 1, var 2] (CLet (param 3) (LValCtor consTag [local 1, local 2]) (returning 3)), AltDefault (CReturn (lit 0))])]) of
            Right counted -> count isReset counted == 1
            Left _ -> False
        )
        "a scrutinee that could be reused becomes an owned parameter"

-- | Array updates consume the array and the replacement and borrow the index.
testArrayOwnership :: IO ()
testArrayOwnership = do
    let setOf array index replacement = LValPrim (LPrimPure ArraySet) [array, index, replacement]
        number n = CValLit (LitInt n)
        input = CValArray [number 1, number 2]
        incrementCount code = case code of
            CInc _ rest -> 1 + incrementCount rest
            CDec _ rest -> incrementCount rest
            CLet _ _ rest -> incrementCount rest
            _ -> 0 :: Int
        decrementCount code = case code of
            CDec _ rest -> 1 + decrementCount rest
            CInc _ rest -> decrementCount rest
            CLet _ _ rest -> decrementCount rest
            _ -> 0 :: Int
        counted declarations = either (const Nothing) Just (insertReferenceCounts (moduleOf declarations))
        bodyOfCounted declarations name = counted declarations >>= \m -> funBody <$> Map.lookup (ident name) (cmoduleDeclarations m)
        unique = declaration "unique" [param 0] (CLet (param 1) (setOf (local 0) (lit 0) (lit 5)) (returning 1))
        shared = declaration "shared" [param 0] (CLet (param 1) (setOf (local 0) (lit 0) (lit 5)) (CLet (param 2) (LValPrim (LPrimPure ArrayLength) [local 0]) (CLet (param 3) (LValPrim (LPrimPure ArrayGet) [local 1, lit 0]) (returning 3))))
        moved = declaration "moved" [param 0, param 1] (CLet (param 2) (setOf (local 0) (lit 0) (local 1)) (returning 2))
        indexed = declaration "indexed" [param 0, param 1] (CLet (param 2) (setOf (local 0) (local 1) (lit 7)) (returning 2))
    assert (borrowedFlags [unique] "unique" == Just [False]) "an updated array parameter is owned"
    assert (borrowedFlags [moved] "moved" == Just [False, False]) "an array and its replacement are both owned"
    assert (borrowedFlags [indexed] "indexed" == Just [False, True]) "the index stays borrowed"
    assert (bodyOfCounted [unique] "unique" == Just (funBody unique)) "a unique update moves the array with no counts"
    assert (bodyOfCounted [moved] "moved" == Just (funBody moved)) "a replacement is moved into the array"
    assert (fmap incrementCount (bodyOfCounted [shared] "shared") == Just 1) "an array used after its update is retained first"
    assert
        ( case bodyOfCounted [shared] "shared" of
            Just (CInc _ (CLet _ (LValPrim (LPrimPure ArraySet) _) _)) -> True
            _ -> False
        )
        "the retain precedes the consuming update"
    assert (fmap decrementCount (bodyOfCounted [shared] "shared") == Just 3) "the retained array, the updated array and the unused length are released"
    assert
        ( case counted [unique] of
            Just m -> evalLCNF m (ident "unique") [input] == Right (CValArray [number 5, number 2])
            Nothing -> False
        )
        "the update evaluates"
    assert
        ( case counted [shared] of
            Just m -> evalLCNF m (ident "shared") [input] == Right (number 5)
            Nothing -> False
        )
        "a shared update leaves the original readable"
    let outOfBounds = declaration "outOfBounds" [param 0] (CLet (param 1) (LValPrim (LPrimPure ArrayGet) [local 0, lit 5]) (returning 1))
        tooLong = declaration "tooLong" [] (CLet (param 0) (LValPrim (LPrimPure ArrayNew) [lit 2000000, lit 0]) (returning 0))
    assert (evalLCNF (moduleOf [outOfBounds]) (ident "outOfBounds") [input] == Left (LCNFPrimitiveFailure (ArrayIndexOutOfBounds 5 2))) "an out-of-range read is a structured error"
    assert (evalLCNF (moduleOf [tooLong]) (ident "tooLong") [] == Left (LCNFPrimitiveFailure (ArrayLengthOutOfRange 2000000))) "an oversized array is a structured error"
    let callable = CValConstructor succTag []
        keepsCallable = declaration "keepsCallable" [param 0] (CLet (param 1) (LValPrim (LPrimPure ArrayNew) [lit 2, local 0]) (CLet (param 2) (LValPrim (LPrimPure ArrayGet) [local 1, lit 1]) (returning 2)))
        storesCallable = declaration "storesCallable" [param 0, param 1] (CLet (param 2) (LValPrim (LPrimPure ArraySet) [local 0, lit 0, local 1]) (CLet (param 3) (LValPrim (LPrimPure ArrayGet) [local 2, lit 0]) (returning 3)))
    assert (evalLCNF (moduleOf [keepsCallable]) (ident "keepsCallable") [callable] == Right callable) "an array keeps an opaque callable element"
    assert (evalLCNF (moduleOf [storesCallable]) (ident "storesCallable") [input, callable] == Right callable) "an update stores an opaque callable element"

    -- borrow+own aliasing on the same variable retains before the call and drops after
    let borrowAndOwn =
            declaration "borrowAndOwn" [param 0, param 1]
                ( CCase (var 0)
                    [ AltCtor succTag [var 2]
                        ( CLet (param 3) (LValProj 0 (var 0))
                            ( CLet (param 4) (LValCtor succTag [local 1])
                                (CCase (var 3) [AltLit (LitInt 4) (returning 4), AltDefault (returning 4)])
                            )
                        )
                    , AltDefault (returning 1)
                    ]
                )
        aliasCaller =
            declaration "aliasCaller" [param 0]
                (CLet (param 1) (LValDirect (ident "borrowAndOwn") [local 0, local 0]) (returning 1))
    assert (borrowedFlags [borrowAndOwn, aliasCaller] "borrowAndOwn" == Just [True, False]) "first parameter is borrowed and second is owned"
    case insertReferenceCounts (moduleOf [borrowAndOwn, aliasCaller]) of
        Right countedModule -> do
            assert (lintRC countedModule == Right ()) "borrow+own aliasing passes lintRC"
            assert
                ( fmap funBody (Map.lookup (ident "aliasCaller") (cmoduleDeclarations countedModule))
                    == Just (CInc (var 0) (CLet (param 1) (LValDirect (ident "borrowAndOwn") [local 0, local 0]) (CDec (var 0) (returning 1))))
                )
                "borrow+own aliasing retains before the call and releases the borrowed reference afterwards"
            let sample = CValCon succTag [CValLit (LitInt 4)]
            assert
                ( case simulateHeap defaultHeapOptions countedModule (ident "aliasCaller") [sample] of
                    Right res -> heapAllocations (heapStats res) == heapFrees (heapStats res)
                    Left _ -> False
                )
                "borrow+own aliasing runs cleanly with no leaks or use-after-free"
        Left err -> assert False ("borrow+own aliasing failed: " ++ show err)

    -- ArraySet aliasing (self-insertion COW and borrowed index aliasing)
    let selfInsert = declaration "selfInsert" [param 0] (CLet (param 1) (setOf (local 0) (lit 0) (local 0)) (returning 1))
        aliasIndex = declaration "aliasIndex" [param 0] (CLet (param 1) (setOf (local 0) (local 0) (lit 7)) (returning 1))
    case insertReferenceCounts (moduleOf [selfInsert, aliasIndex]) of
        Right countedArr -> do
            assert (lintRC countedArr == Right ()) "ArraySet aliasing passes lintRC"
            assert
                ( case fmap funBody (Map.lookup (ident "selfInsert") (cmoduleDeclarations countedArr)) of
                    Just (CInc v0 (CLet _ (LValPrim (LPrimPure ArraySet) _) (CReturn _))) -> v0 == var 0
                    _ -> False
                )
                "ArraySet self-insertion retains once for COW"
            assert
                ( case fmap funBody (Map.lookup (ident "aliasIndex") (cmoduleDeclarations countedArr)) of
                    Just (CInc v0 (CLet _ (LValPrim (LPrimPure ArraySet) _) (CDec v0' (CReturn _)))) -> v0 == var 0 && v0' == var 0
                    _ -> False
                )
                "ArraySet aliasing its borrowed index retains before and decrements after"
            assert
                ( case simulateHeap defaultHeapOptions countedArr (ident "selfInsert") [input] of
                    Right res -> heapAllocations (heapStats res) == heapFrees (heapStats res) && heapValue res == CValArray [input, number 2]
                    Left _ -> False
                )
                "ArraySet self-insertion takes the COW path cleanly"
        Left err -> assert False ("ArraySet aliasing failed: " ++ show err)
