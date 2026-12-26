{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-09
-- modified: 2026-12-25

module CompilerWorkerWrapperTests (testCompilerWorkerWrapper) where

import AST (Identifier (..), Literal (..), PrimOp (..))
import Compiler.LCNF
import Compiler.LCNF.Eval (CValue (..), evalLCNF)
import Compiler.LCNF.Inline (codeSize)
import Compiler.LCNF.Lint (lintClosedLCNF)
import Compiler.LCNF.Ownership (insertReferenceCounts)
import Compiler.LCNF.RC (lintRC)
import Compiler.LCNF.Simplify (simplifyLCNF)
import Compiler.LCNF.WorkerWrapper (WorkerWrapperError (..), WorkerWrapperStats (..), workerWrapperLCNF)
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

lit :: Integer -> Arg
lit = ALit . LitInt

ident :: String -> Identifier
ident = Identifier . Text.pack

declaration :: String -> [Param] -> Code -> FunDecl
declaration name params body = FunDecl (ident name) params RBoxed body False Small 0

moduleOf :: [FunDecl] -> CModule
moduleOf declarations = CModule Map.empty (Map.fromList [(funName d, d) | d <- declarations])

returning :: Int -> Code
returning = CReturn . local

prim :: PrimOp -> [Arg] -> LetVal
prim operation = LValPrim (LPrimPure operation)

stats :: Int -> Int -> Int -> Int -> WorkerWrapperStats
stats = WorkerWrapperStats

number :: Integer -> CValue
number = CValLit . LitInt

run :: [FunDecl] -> Either WorkerWrapperError (CModule, WorkerWrapperStats)
run = workerWrapperLCNF . moduleOf

declarationOf :: CModule -> String -> Maybe FunDecl
declarationOf cmodule name = Map.lookup (ident name) (cmoduleDeclarations cmodule)

namesOf :: CModule -> [String]
namesOf cmodule = [Text.unpack name | Identifier name <- Map.keys (cmoduleDeclarations cmodule)]

-- | Multiplies its two parameters.
times :: FunDecl
times = declaration "times" [param 0, param 1] (CLet (param 2) (prim IntMul [local 0, local 1]) (returning 2))

testCompilerWorkerWrapper :: IO ()
testCompilerWorkerWrapper = do
    -- one static argument
    let caller = declaration "caller" [param 0] (CLet (param 1) (LValDirect (ident "times") [lit 3, local 0]) (returning 1))
        basic = [times, caller]
    case run basic of
        Right (after, counts) -> do
            assert (counts == stats 1 1 1 0) "one static scalar call makes one worker"
            assert (declarationOf after "times" == Just times) "the original keeps its ABI"
            assert (fmap (length . funParams) (declarationOf after "times$ww0") == Just 1) "the worker has one parameter fewer"
            assert
                ( fmap funBody (declarationOf after "times$ww0")
                    == Just (CLet (param 0) (LValArg (lit 3)) (CLet (param 2) (prim IntMul [local 0, local 1]) (returning 2)))
                )
                "the worker binds the literal before the original body"
            assert (fmap funBody (declarationOf after "caller") == Just (CLet (param 1) (LValDirect (ident "times$ww0") [local 0]) (returning 1))) "the call is redirected"
            assert (lintClosedLCNF after == Right ()) "the result lints"
            assert (and [evalLCNF (moduleOf basic) (ident "caller") [number n] == evalLCNF after (ident "caller") [number n] | n <- [2, 5]]) "the meaning is kept"
            assert (run basic == run basic) "the pass is deterministic"
            assert (fmap fst (workerWrapperLCNF after) == Right after) "the pass is idempotent"
            case simplifyLCNF after of
                Right (simple, _) ->
                    assert
                        (fmap funBody (declarationOf simple "times$ww0") == Just (CLet (param 2) (prim IntMul [lit 3, local 1]) (returning 2)))
                        "simplification folds the bound literal into the worker"
                Left failure -> assert False (show failure)
        Left failure -> assert False (show failure)

    -- sharing and distinct keys
    let sharing = declaration "caller" [param 0] (CLet (param 1) (LValDirect (ident "times") [lit 3, local 0]) (CLet (param 2) (LValDirect (ident "times") [lit 3, local 1]) (CLet (param 3) (LValDirect (ident "times") [lit 4, local 2]) (returning 3))))
    case run [times, sharing] of
        Right (after, counts) -> do
            assert (counts == stats 2 2 3 0) "two keys, three sites"
            assert (all (`elem` namesOf after) ["times$ww0", "times$ww1"]) "workers are numbered in key order"
            assert (evalLCNF after (ident "caller") [number 2] == evalLCNF (moduleOf [times, sharing]) (ident "caller") [number 2]) "shared workers keep the meaning"
        Left failure -> assert False (show failure)

    -- tail calls stay tail calls
    let tailing = declaration "tailing" [param 0] (CTailCall (ident "times") [lit 3, local 0])
    case run [times, tailing] of
        Right (after, _) -> assert (fmap funBody (declarationOf after "tailing") == Just (CTailCall (ident "times$ww0") [local 0])) "a tail call stays a tail call"
        Left failure -> assert False (show failure)

    -- exact float bits, chars, strings
    let nanOne = castWord64ToDouble 0x7FF8000000000001
        nanTwo = castWord64ToDouble 0x7FF8000000000002
        call n literal = CLet (param n) (LValDirect (ident "times") [ALit literal, local 0])
        scalars = declaration "caller" [param 0] (call 1 (floatLiteral 0.0) (call 2 (floatLiteral (-0.0)) (call 3 (floatLiteral nanOne) (call 4 (floatLiteral nanTwo) (call 5 (LitChar 'a') (call 6 (LitString "s") (returning 6)))))))
    case run [times, scalars] of
        Right (after, counts) -> do
            assert (counts == stats 5 5 5 0) "zeros, NaN payloads and a char are distinct keys; a string is not a candidate"
            assert (length [name | name <- namesOf after, "times$ww" `isPrefix` name] == 5) "five workers exist"
        Left failure -> assert False (show failure)

    -- the dictionary prefix is never specialized
    let dictionary = FunDecl (ident "withDict") [param 0, param 1] RBoxed (returning 1) False Small 1
        usesDict = declaration "caller" [param 0] (CLet (param 1) (LValDirect (ident "withDict") [lit 7, lit 3]) (returning 1))
    case run [dictionary, usesDict] of
        Right (after, counts) -> do
            assert (counts == stats 1 1 1 0) "only the argument after the dictionary prefix specializes"
            assert (fmap funDictArity (declarationOf after "withDict$ww0") == Just 1 && fmap funParams (declarationOf after "withDict$ww0") == Just [param 0]) "the dictionary parameter stays"
            assert (fmap funBody (declarationOf after "caller") == Just (CLet (param 1) (LValDirect (ident "withDict$ww0") [lit 7]) (returning 1))) "the dictionary argument stays at the call"
        Left failure -> assert False (show failure)

    -- partial applications, unknown calls and global values are left alone
    let indirect = declaration "indirect" [param 0] (CLet (param 1) (LValPap (ident "times") [lit 3]) (CLet (param 2) (LValApp (var 1) [local 0]) (returning 2)))
        dynamic = declaration "dynamic" [param 0] (CLet (param 1) (LValApp (var 0) [lit 3, lit 4]) (returning 1))
        global = declaration "global" [] (CReturn (AGlobal (ident "times")))
    assert (run [times, indirect, dynamic, global] == Right (moduleOf [times, indirect, dynamic, global], mempty)) "only exact direct and tail calls are candidates"

    -- recursion keeps its meaning
    let loop =
            declaration "loop" [param 0, param 1]
                ( CCase (var 0)
                    [ AltLit (LitInt 0) (returning 1)
                    , AltDefault (CLet (param 2) (prim IntSub [local 0, lit 1]) (CLet (param 3) (prim IntAdd [local 1, local 0]) (CTailCall (ident "loop") [local 2, local 3])))
                    ]
                )
        start = declaration "start" [param 0] (CLet (param 1) (LValDirect (ident "loop") [lit 3, local 0]) (returning 1))
    case run [loop, start] of
        Right (after, counts) -> do
            assert (counts == stats 1 1 1 0) "a recursive function gets a worker for its entry call"
            assert (evalLCNF after (ident "start") [number 0] == Right (number 6) && evalLCNF (moduleOf [loop, start]) (ident "start") [number 0] == Right (number 6)) "the recursive worker computes the same sum"
            assert (fmap funBody (declarationOf after "loop") == Just (funBody loop)) "the recursive original is untouched"
        Left failure -> assert False (show failure)

    -- a taken name moves the numbering on
    let taken = declaration "times$ww0" [param 0] (returning 0)
    case run [times, caller, taken] of
        Right (after, counts) -> do
            assert (counts == stats 1 1 1 0) "the collision still makes one worker"
            assert (declarationOf after "times$ww0" == Just taken && fmap (length . funParams) (declarationOf after "times$ww1") == Just 1) "the next free name is used"
        Left failure -> assert False (show failure)

    -- limits
    let bulky = declaration "bulky" [param 0, param 1] (foldr (\n rest -> CLet (param (10 + n)) (prim IntAdd [local 1, lit 1]) rest) (returning 10) [0 .. 39 :: Int])
        bulkyCaller = declaration "caller" [param 0] (CLet (param 1) (LValDirect (ident "bulky") [lit 3, local 0]) (returning 1))
    assert (codeSize (funBody bulky) == 41) "the bulky body has 41 nodes"
    assert (run [bulky, bulkyCaller] == Right (moduleOf [bulky, bulkyCaller], stats 1 0 0 1)) "an oversized body is skipped once and unchanged"
    let edge = declaration "edge" [param 0, param 1] (foldr (\n rest -> CLet (param (10 + n)) (prim IntAdd [local 1, lit 1]) rest) (returning 10) [0 .. 37 :: Int])
        edgeCaller = declaration "caller" [param 0] (CLet (param 1) (LValDirect (ident "edge") [lit 3, local 0]) (returning 1))
        edgeBoth = declaration "caller" [param 0] (CLet (param 1) (LValDirect (ident "edge") [lit 3, lit 4]) (returning 1))
    assert (codeSize (funBody edge) == 39) "the edge body has 39 nodes"
    assert (fmap snd (run [edge, edgeCaller]) == Right (stats 1 1 1 0)) "one literal binding keeps the worker at the limit"
    assert (run [edge, edgeBoth] == Right (moduleOf [edge, edgeBoth], stats 1 0 0 1)) "two literal bindings push the worker past the limit"
    let nine = declaration "caller" [param 0] (foldr (\n rest -> CLet (param (10 + n)) (LValDirect (ident "times") [lit (fromIntegral n), local 0]) rest) (returning 10) [0 .. 8 :: Int])
    case run [times, nine] of
        Right (after, counts) -> do
            assert (counts == stats 9 8 8 1) "a target gets at most eight workers"
            assert (fmap (length . filter (isDirectTo "times") . directCalls . funBody) (declarationOf after "caller") == Just 1) "the ninth key is left as a call to the original"
            assert (fmap snd (workerWrapperLCNF after) == Right (stats 1 0 0 1) && fmap fst (workerWrapperLCNF after) == Right after) "a second run changes nothing and skips again"
        Left failure -> assert False (show failure)
    let tinyTargets = [declaration ("t" ++ show n) [param 0, param 1] (returning 1) | n <- [0 .. 64 :: Int]]
        manyCaller = declaration "caller" [param 0] (foldr (\n rest -> CLet (param (10 + n)) (LValDirect (ident ("t" ++ show n)) [lit 1, local 0]) rest) (returning 10) [0 .. 64 :: Int])
    case run (manyCaller : tinyTargets) of
        Right (_, counts) -> assert (counts == stats 65 64 64 1) "a module gets at most 64 workers"
        Left failure -> assert False (show failure)

    -- invalid input
    let broken = moduleOf [declaration "broken" [] (returning 9)]
    assert (workerWrapperLCNF broken == Left (WorkerWrapperInvalidInput (either id (const []) (lintClosedLCNF broken)))) "malformed input maps the lint errors"

    -- reference counting accepts the output, including float and big literals
    let floatTimes = declaration "floatTimes" [param 0, param 1] (CLet (param 2) (prim FloatAdd [local 0, local 1]) (returning 2))
        bigTimes = declaration "bigTimes" [param 0, param 1] (CLet (param 2) (prim IntAdd [local 0, local 1]) (returning 2))
        counted =
            declaration "counted" [param 0, param 1]
                (CLet (param 2) (LValDirect (ident "floatTimes") [ALit (floatLiteral 1.5), local 0]) (CLet (param 3) (LValDirect (ident "bigTimes") [lit (2 ^ (70 :: Int)), local 1]) (returning 3)))
    case run [floatTimes, bigTimes, counted] of
        Right (after, counts) -> do
            assert (counts == stats 2 2 2 0) "float and big integer literals specialize"
            case insertReferenceCounts after of
                Right withCounts -> assert (lintRC withCounts == Right ()) "the counted worker module passes the RC lint"
                Left failure -> assert False (show failure)
        Left failure -> assert False (show failure)
  where
    isPrefix prefix name = take (length prefix) name == prefix
    directCalls code = case code of
        CLet _ (LValDirect target _) rest -> target : directCalls rest
        CLet _ _ rest -> directCalls rest
        _ -> []
    isDirectTo name target = target == ident name
