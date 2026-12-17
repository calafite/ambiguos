{-# LANGUAGE OverloadedStrings #-}

module CompilerInlineTests (testCompilerInline) where

import AST (Identifier (..), Literal (..), PrimOp (..))
import Compiler.LCNF
import Compiler.LCNF.Calls (prepareCalls)
import Compiler.LCNF.Eval (CValue (..), evalLCNF)
import Compiler.LCNF.Inline (InlineError (..), InlineStats (..), inlineLCNF)
import Compiler.LCNF.Lint (lintClosedLCNF)
import Compiler.LCNF.Simplify (simplifyLCNF)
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

pairTag :: CtorTag
pairTag = CtorTag 0 (Identifier "Pair") 2 False

declarationWith :: InlineHint -> String -> [Param] -> Code -> FunDecl
declarationWith hint name params body = FunDecl (ident name) params RBoxed body False hint 0

declaration :: String -> [Param] -> Code -> FunDecl
declaration = declarationWith Small

moduleOf :: [FunDecl] -> CModule
moduleOf declarations =
    CModule
        { cmoduleConstructors = Map.fromList [(ctorName pairTag, pairTag)]
        , cmoduleDeclarations = Map.fromList [(funName d, d) | d <- declarations]
        }

prim :: PrimOp -> [Arg] -> LetVal
prim op = LValPrim (LPrimPure op)

returning :: Int -> Code
returning = CReturn . local

bodyOf :: CModule -> String -> Maybe Code
bodyOf cmodule name = funBody <$> Map.lookup (ident name) (cmoduleDeclarations cmodule)

inlined :: [FunDecl] -> Maybe (CModule, InlineStats)
inlined = either (const Nothing) Just . inlineLCNF . moduleOf

-- | A straight-line callee of the given total code size (lets plus the return).
chainOfSize :: Int -> Code
chainOfSize size = foldr (\n inner -> CLet (param n) (prim IntAdd [local (n - 1), lit 1]) inner) (returning (size - 1)) [1 .. size - 1]

branching :: FunDecl
branching = declaration "inc" [param 0] (CCase (var 0) [AltLit (LitInt 0) (CReturn (lit 1)), AltDefault (returning 0)])

testCompilerInline :: IO ()
testCompilerInline = do
    let j n = JoinId n

    -- a branching callee becomes one continuation join
    let direct = declaration "f" [param 0] (CLet (param 1) (LValDirect (ident "inc") [local 0]) (returning 1))
    case inlined [branching, direct] of
        Just (after, counts) -> do
            assert
                ( bodyOf after "f"
                    == Just
                        ( CJoin (j 0) [param 1] (returning 1)
                            (CLet (param 2) (LValArg (local 0)) (CCase (var 2) [AltLit (LitInt 0) (CJump (j 0) [lit 1]), AltDefault (CJump (j 0) [local 2])]))
                        )
                )
                "a direct call becomes one continuation join"
            assert (counts == InlineStats 1 0 6) "the direct call is counted with its inserted nodes"
        Nothing -> assert False "the direct call inlines"

    -- straight-line callees need no join, tail calls keep their returns
    let square = declaration "sq" [param 0] (CLet (param 1) (prim IntMul [local 0, local 0]) (returning 1))
        tailer = declaration "g" [param 0] (CTailCall (ident "sq") [local 0])
    case inlined [square, tailer] of
        Just (after, counts) -> do
            assert (bodyOf after "g" == Just (CLet (param 1) (LValArg (local 0)) (CLet (param 2) (prim IntMul [local 1, local 1]) (returning 2)))) "a tail call becomes aliases and the body"
            assert (counts == InlineStats 0 1 3) "the tail call is counted"
        Nothing -> assert False "the tail call inlines"

    -- capture-free freshening
    let swap = declaration "swap" [param 0, param 1] (CLet (param 2) (prim IntSub [local 1, local 0]) (returning 2))
        overlapping = declaration "f" [param 0, param 1] (CLet (param 2) (LValDirect (ident "swap") [local 1, lit 5]) (returning 2))
    case inlined [swap, overlapping] of
        Just (after, _) ->
            assert
                ( bodyOf after "f"
                    == Just
                        ( CLet (param 3) (LValArg (local 1))
                            (CLet (param 4) (LValArg (lit 5)) (CLet (param 5) (prim IntSub [local 4, local 3]) (CLet (param 2) (LValArg (local 5)) (returning 2))))
                        )
                )
                "overlapping identifiers are freshened"
        Nothing -> assert False "the overlapping call inlines"
    let deep =
            declaration "deep" [param 0]
                ( CJoin (j 0) [param 1] (returning 1)
                    (CCase (var 0) [AltCtor pairTag [var 2, var 3] (CJump (j 0) [local 3]), AltDefault (CJump (j 0) [lit 0])])
                )
        deepCaller = declaration "f" [param 0] (CLet (param 1) (LValDirect (ident "deep") [local 0]) (CJoin (j 0) [param 2] (returning 2) (CJump (j 0) [local 1])))
        pairValue = CValCon pairTag [CValLit (LitInt 1), CValLit (LitInt 2)]
    case inlined [deep, deepCaller] of
        Just (after, _) ->
            assert (evalLCNF after (ident "f") [pairValue] == evalLCNF (moduleOf [deep, deepCaller]) (ident "f") [pairValue] && lintClosedLCNF after == Right ()) "case binders and joins clone without capture"
        Nothing -> assert False "the nested callee inlines"

    -- two sites get disjoint identifiers
    let twice = declaration "f" [param 0] (CLet (param 1) (LValDirect (ident "inc") [local 0]) (CLet (param 2) (LValDirect (ident "inc") [local 1]) (returning 2)))
    case inlined [branching, twice] of
        Just (after, counts) -> do
            assert
                ( bodyOf after "f"
                    == Just
                        ( CJoin (j 0) [param 1]
                            ( CJoin (j 1) [param 2] (returning 2)
                                (CLet (param 4) (LValArg (local 1)) (CCase (var 4) [AltLit (LitInt 0) (CJump (j 1) [lit 1]), AltDefault (CJump (j 1) [local 4])]))
                            )
                            (CLet (param 3) (LValArg (local 0)) (CCase (var 3) [AltLit (LitInt 0) (CJump (j 0) [lit 1]), AltDefault (CJump (j 0) [local 3])]))
                        )
                )
                "two sites use increasing fresh identifiers and joins"
            assert (counts == InlineStats 2 0 12) "both sites are counted"
        Nothing -> assert False "both sites inline"

    -- recursion and hints
    let selfRec = declaration "selfRec" [param 0] (CTailCall (ident "selfRec") [local 0])
        ma = declaration "ma" [param 0] (CTailCall (ident "mb") [local 0])
        mb = declaration "mb" [param 0] (CTailCall (ident "ma") [local 0])
        never = declarationWith Never "never" [param 0] (returning 0)
        breaker = declarationWith LoopBreaker "breaker" [param 0] (returning 0)
        callsAll =
            declaration "f" [param 0]
                ( CLet (param 1) (LValDirect (ident "selfRec") [local 0])
                    ( CLet (param 2) (LValDirect (ident "ma") [local 0])
                        (CLet (param 3) (LValDirect (ident "never") [local 0]) (CLet (param 4) (LValDirect (ident "breaker") [local 0]) (returning 4)))
                    )
                )
        retained = [selfRec, ma, mb, never, breaker, callsAll]
    assert (fmap snd (inlined retained) == Just mempty && fmap (body' "f" . fst) (inlined retained) == Just (Just (funBody callsAll))) "recursive, Never and LoopBreaker targets stay"
    let selfLoopJoin = declaration "selfLoopJoin" [param 0] (CJoin (j 0) [param 1] (CJump (j 0) [local 1]) (CJump (j 0) [local 0]))
        selfLoopCaller = declaration "f" [param 0] (CLet (param 1) (LValDirect (ident "selfLoopJoin") [local 0]) (returning 1))
    assert
        (fmap snd (inlined [selfLoopJoin, selfLoopCaller]) == Just mempty && fmap (body' "f" . fst) (inlined [selfLoopJoin, selfLoopCaller]) == Just (Just (funBody selfLoopCaller)))
        "a declaration with a self-looping join is not inlined"

    -- size convention: 24 accepted, 25 rejected, Always may exceed it
    let sized hint size = declarationWith hint "sized" [param 0] (chainOfSize size)
        sizedCaller = declaration "f" [param 0] (CLet (param 1) (LValDirect (ident "sized") [local 0]) (returning 1))
        count' hint size = fmap (inlinedDirectCalls . snd) (inlined [sized hint size, sizedCaller])
    assert (count' Small 24 == Just 1 && count' Small 25 == Just 0 && count' Always 25 == Just 1) "the Small limit is 24 nodes"

    -- budgets
    let manyCalls n = declaration "f" [param 0] (foldr (\k inner -> CLet (param k) (LValDirect (ident "tiny") [local 0]) inner) (returning 1) [1 .. n])
        tiny = declaration "tiny" [param 0] (returning 0)
    assert (fmap (inlinedDirectCalls . snd) (inlined [tiny, manyCalls 9]) == Just 8) "at most eight sites per caller"
    let bulky = declarationWith Always "bulky" [param 0] (chainOfSize 100)
        bulkyCaller = declaration "f" [param 0] (foldr (\k inner -> CLet (param k) (LValDirect (ident "bulky") [local 0]) inner) (returning 1) [1 .. 3])
    assert (fmap snd (inlined [bulky, bulkyCaller]) == Just (InlineStats 2 0 202)) "the inserted-node budget stops the third site"

    -- validation, determinism, repeated passes
    let broken = moduleOf [declaration "f" [param 0] (returning 9)]
    assert (inlineLCNF broken == Left (InlineInvalid (either id (const []) (lintClosedLCNF broken)))) "malformed input maps the lint errors"
    assert (inlined [branching, twice] == inlined [branching, twice]) "inlining is deterministic"
    case inlined [tiny, manyCalls 9] of
        Just (once, _) -> assert (maybe False (\(_, again) -> inlinedDirectCalls again + inlinedTailCalls again <= 8) (either (const Nothing) Just (inlineLCNF once))) "a second pass keeps to the budget"
        Nothing -> assert False "the budget module inlines"

    -- meaning is preserved
    let representative = [branching, square, tailer, swap, deep, direct]
        original = moduleOf representative
        checks = [("f", [CValLit (LitInt 0)]), ("f", [CValLit (LitInt 7)]), ("g", [CValLit (LitInt 6)])]
    case inlined representative of
        Just (after, _) ->
            assert (and [evalLCNF original (ident name) arguments == evalLCNF after (ident name) arguments | (name, arguments) <- checks]) "inlining keeps the meaning"
        Nothing -> assert False "the representative module inlines"

    -- tail calls inside an inlined callee return through the continuation
    let step = declaration "step" [param 0] (CLet (param 1) (prim IntAdd [local 0, lit 1]) (returning 1))
        viaTail = declaration "viaTail" [param 0] (CTailCall (ident "step") [local 0])
        continued = declaration "h" [param 0] (CLet (param 1) (LValDirect (ident "viaTail") [local 0]) (CLet (param 2) (prim IntMul [local 1, lit 2]) (returning 2)))
    case inlined [step, viaTail, continued] of
        Just (after, _) -> do
            assert
                ( bodyOf after "h"
                    == Just
                        ( CJoin (j 0) [param 1] (CLet (param 2) (prim IntMul [local 1, lit 2]) (returning 2))
                            (CLet (param 3) (LValArg (local 0)) (CLet (param 4) (LValDirect (ident "step") [local 3]) (CJump (j 0) [local 4])))
                        )
                )
                "an inlined tail call feeds the continuation"
            assert (evalLCNF after (ident "h") [CValLit (LitInt 4)] == Right (CValLit (LitInt 10)) && evalLCNF after (ident "h") [CValLit (LitInt 4)] == evalLCNF (moduleOf [step, viaTail, continued]) (ident "h") [CValLit (LitInt 4)]) "the continuation keeps the meaning"
        Nothing -> assert False "the tail-calling callee inlines"
    let branchy = declaration "branchy" [param 0] (CCase (var 0) [AltLit (LitInt 0) (CTailCall (ident "step") [lit 5]), AltDefault (returning 0)])
        branchCaller = declaration "h" [param 0] (CLet (param 1) (LValDirect (ident "branchy") [local 0]) (returning 1))
        joined = declaration "joined" [param 0] (CJoin (j 0) [param 1] (CTailCall (ident "step") [local 1]) (CJump (j 0) [local 0]))
        joinedCaller = declaration "h" [param 0] (CLet (param 1) (LValDirect (ident "joined") [local 0]) (CLet (param 2) (prim IntMul [local 1, lit 2]) (returning 2)))
        tailCallsIn code = case code of
            CTailCall _ _ -> 1 :: Int
            CLet _ _ rest -> tailCallsIn rest
            CJoin _ _ rhs inner -> tailCallsIn rhs + tailCallsIn inner
            CCase _ alternatives -> sum [tailCallsIn (alternativeBody alternative) | alternative <- alternatives]
            _ -> 0
        alternativeBody alternative = case alternative of
            AltCtor _ _ inner -> inner
            AltLit _ inner -> inner
            AltDefault inner -> inner
    case inlined [step, branchy, branchCaller] of
        Just (after, _) ->
            assert
                ( bodyOf after "h"
                    == Just
                        ( CJoin (j 0) [param 1] (returning 1)
                            ( CLet (param 2) (LValArg (local 0))
                                (CCase (var 2) [AltLit (LitInt 0) (CLet (param 3) (LValDirect (ident "step") [lit 5]) (CJump (j 0) [local 3])), AltDefault (CJump (j 0) [local 2])])
                            )
                        )
                )
                "a tail call under a case branch converts"
        Nothing -> assert False "the branching callee inlines"
    case inlined [step, joined, joinedCaller] of
        Just (after, _) ->
            assert
                (fmap tailCallsIn (bodyOf after "h") == Just 0 && evalLCNF after (ident "h") [CValLit (LitInt 4)] == Right (CValLit (LitInt 10)))
                "a tail call inside an internal join converts"
        Nothing -> assert False "the joined callee inlines"
    let tailCaller = declaration "t" [param 0] (CTailCall (ident "viaTail") [local 0])
    case inlined [step, viaTail, tailCaller] of
        Just (after, _) ->
            assert
                ( bodyOf after "t" == Just (CLet (param 1) (LValArg (local 0)) (CTailCall (ident "step") [local 1]))
                    && evalLCNF after (ident "t") [CValLit (LitInt 4)] == Right (CValLit (LitInt 5))
                )
                "tail-site inlining keeps the tail call"
        Nothing -> assert False "the tail site inlines"
    let manyTails :: Int -> FunDecl
        manyTails n = declarationWith Always "wide" [param 0] (CCase (var 0) ([AltLit (LitInt (toInteger k)) (CTailCall (ident "step") [local 0]) | k <- [0 .. n - 1]] ++ [AltDefault CUnreachable]))
        wideCaller = declaration "h" [param 0] (CLet (param 1) (LValDirect (ident "wide") [local 0]) (returning 1))
        wideCost :: Int -> Maybe InlineStats
        wideCost n = fmap snd (inlined [declarationWith Never "step" [param 0] (CReturn (lit 0)), manyTails n, wideCaller])
    -- one parameter alias, 2n + 3 code nodes and n converted tail calls: 3n + 4
    assert (wideCost 84 == Just (InlineStats 1 0 256)) "converted tail calls count toward the inserted nodes"
    assert (wideCost 85 == Just mempty) "converted tail calls cannot push a site past the node budget"

    -- the compiler shape of (40 + 2) * 3 collapses
    let multiply = declaration "lam0" [param 0, param 1] (CLet (param 2) (prim IntMul [local 0, local 1]) (returning 2))
        add = declaration "lam1" [param 4, param 5] (CLet (param 6) (prim IntAdd [local 4, local 5]) (returning 6))
        entryPoint = declaration "main" [] (CLet (param 8) (LValDirect (ident "lam1") [lit 40, lit 2]) (CTailCall (ident "lam0") [local 8, lit 3]))
        pipeline cmodule = do
            (once, _) <- either (const Nothing) Just (inlineLCNF cmodule)
            (simple, _) <- either (const Nothing) Just (simplifyLCNF once)
            prepared <- either (const Nothing) Just (prepareCalls simple)
            fst <$> either (const Nothing) Just (simplifyLCNF prepared)
    assert (fmap (\after -> bodyOf after "main") (pipeline (moduleOf [multiply, add, entryPoint])) == Just (Just (CReturn (lit 126)))) "(40 + 2) * 3 collapses to its value"

    -- dead callee (e.g. abort) does not allocate a zero-jump CJoin
    let deadCallee = declaration "dead" [param 0] CUnreachable
        deadCaller = declaration "deadCaller" [param 0] (CLet (param 1) (LValDirect (ident "dead") [local 0]) (returning 1))
    case inlined [deadCallee, deadCaller] of
        Just (after, counts) -> do
            assert (bodyOf after "deadCaller" == Just (CLet (param 2) (LValArg (local 0)) CUnreachable)) "inlining a non-returning callee omits any zero-jump CJoin"
            assert (counts == InlineStats 1 0 2 && lintClosedLCNF after == Right ()) "non-returning inline is counted and lints cleanly"
        Nothing -> assert False "the dead callee inlines"

    -- mutual recursion through LValPap and AGlobal is detected
    let hoApply = declarationWith Never "hoApply" [param 0, param 1] (CLet (param 2) (LValApp (var 0) [local 1]) (returning 2))
        papA = declaration "papA" [param 0] (CLet (param 1) (LValPap (ident "papB") []) (CTailCall (ident "hoApply") [local 1, local 0]))
        papB = declaration "papB" [param 0] (CTailCall (ident "papA") [local 0])
        globA = declaration "globA" [param 0] (CTailCall (ident "hoApply") [AGlobal (ident "globB"), local 0])
        globB = declaration "globB" [param 0] (CTailCall (ident "globA") [local 0])
    case inlined [hoApply, papA, papB, globA, globB] of
        Just (after, counts) -> do
            assert (counts == mempty) "mutual recursion through LValPap and AGlobal is not inlined"
            assert (bodyOf after "papB" == Just (funBody papB) && bodyOf after "globB" == Just (funBody globB)) "mutually recursive higher-order callers stay intact"
        Nothing -> assert False "the higher-order recursive module is accepted"
  where
    body' name after = bodyOf after name
