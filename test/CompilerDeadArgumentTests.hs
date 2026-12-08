{-# LANGUAGE OverloadedStrings #-}

module CompilerDeadArgumentTests (testCompilerDeadArguments) where

import AST (Identifier (..), Literal (..), PrimOp (..))
import Compiler.LCNF
import Compiler.LCNF.DeadArgs (DeadArgumentError (..), DeadArgumentStats (..), eliminateDeadArguments)
import Compiler.LCNF.Eval (CValue (..), evalLCNF)
import Compiler.LCNF.Lint (lintClosedLCNF)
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

declaration :: String -> [Param] -> Code -> FunDecl
declaration name params body = FunDecl (ident name) params RBoxed body False Small 0

moduleOf :: [FunDecl] -> CModule
moduleOf declarations =
    CModule
        { cmoduleConstructors = Map.fromList [(ctorName pairTag, pairTag)]
        , cmoduleDeclarations = Map.fromList [(funName d, d) | d <- declarations]
        }

returning :: Int -> Code
returning = CReturn . local

stats :: Int -> Int -> Int -> DeadArgumentStats
stats = DeadArgumentStats

eliminated :: [FunDecl] -> Maybe (CModule, DeadArgumentStats)
eliminated = either (const Nothing) Just . eliminateDeadArguments . moduleOf

paramsOf :: CModule -> String -> Maybe [Param]
paramsOf cmodule name = funParams <$> Map.lookup (ident name) (cmoduleDeclarations cmodule)

bodyOf :: CModule -> String -> Maybe Code
bodyOf cmodule name = funBody <$> Map.lookup (ident name) (cmoduleDeclarations cmodule)

testCompilerDeadArguments :: IO ()
testCompilerDeadArguments = do
    -- a direct call site and a tail call site
    let two = declaration "f" [param 0, param 1] (returning 0)
        direct = declaration "g" [param 0] (CLet (param 1) (LValDirect (ident "f") [local 0, lit 2]) (returning 1))
        tailer = declaration "t" [param 0] (CTailCall (ident "f") [local 0, lit 2])
    case eliminated [two, direct] of
        Just (after, counts) -> do
            assert (paramsOf after "f" == Just [param 0]) "an unused parameter is removed"
            assert (bodyOf after "g" == Just (CLet (param 1) (LValDirect (ident "f") [local 0]) (returning 1))) "the direct call drops the argument"
            assert (counts == stats 1 1 1 && lintClosedLCNF after == Right ()) "one removal in one round with one rewritten call"
        Nothing -> assert False "the direct call module simplifies"
    case eliminated [two, tailer] of
        Just (after, counts) -> do
            assert (bodyOf after "t" == Just (CTailCall (ident "f") [local 0])) "the tail call drops the argument"
            assert (counts == stats 1 1 1) "the tail call is counted"
        Nothing -> assert False "the tail call module simplifies"

    -- cascade to a fixed point
    let sink = declaration "sink" [param 0, param 1] (CReturn (lit 1))
        middle = declaration "middle" [param 0, param 1] (CLet (param 2) (LValDirect (ident "sink") [local 0, local 1]) (returning 2))
        caller = declaration "caller" [param 0, param 1] (CLet (param 2) (LValDirect (ident "middle") [local 0, local 1]) (returning 2))
        root = declaration "root" [] (CLet (param 0) (LValDirect (ident "caller") [lit 1, lit 2]) (returning 0))
        chain = [sink, middle, caller, root]
    case eliminated chain of
        Just (after, counts) -> do
            assert (all (\name -> paramsOf after name == Just []) ["sink", "middle", "caller"]) "every dead parameter of the chain goes"
            assert
                ( bodyOf after "middle" == Just (CLet (param 2) (LValDirect (ident "sink") []) (returning 2))
                    && bodyOf after "caller" == Just (CLet (param 2) (LValDirect (ident "middle") []) (returning 2))
                    && bodyOf after "root" == Just (CLet (param 0) (LValDirect (ident "caller") []) (returning 0))
                )
                "every level of calls is rewritten"
            assert (counts == stats 6 3 3) "six removals, three rewritten calls and three rounds"
            assert (eliminateDeadArguments after == Right (after, stats 0 0 0)) "a second run changes nothing"
            assert (eliminated chain == Just (after, counts)) "the result is deterministic"
            assert (Map.keys (cmoduleDeclarations after) == Map.keys (cmoduleDeclarations (moduleOf chain))) "declaration order is kept"
        Nothing -> assert False "the chain simplifies"

    -- uses that keep a parameter
    let user name body = declaration name [param 0] body
        keepers =
            [ user "scrutinee" (CCase (var 0) [AltDefault (CReturn (lit 0))])
            , user "function" (CLet (param 1) (LValApp (var 0) [lit 1]) (returning 1))
            , user "projection" (CLet (param 1) (LValProj 0 (var 0)) (returning 1))
            , user "reset" (CLet (param 1) (LValReset (var 0) 1) (CReturn (lit 0)))
            , user "reuse" (CLet (param 1) (LValReuse (var 0) pairTag [lit 1, lit 2]) (CReturn (lit 0)))
            , user "count" (CInc (var 0) (CDec (var 0) (CReturn (lit 0))))
            , user "terminal" (returning 0)
            ]
        callers = [declaration ("call_" ++ Text.unpack (unIdentifier (funName k))) [param 0] (CLet (param 1) (LValDirect (funName k) [local 0]) (returning 1)) | k <- keepers]
    assert (eliminated (keepers ++ callers) == Just (moduleOf (keepers ++ callers), stats 0 0 0)) "every kind of use keeps its parameter"

    -- targets that escape keep every parameter
    let captured = declaration "captured" [param 0, param 1] (returning 0)
        named = declaration "named" [param 0, param 1] (returning 0)
        escaping =
            [ captured
            , named
            , declaration "holder" [param 0] (CLet (param 1) (LValPap (ident "captured") [local 0]) (returning 1))
            , declaration "mentioner" [] (CLet (param 1) (LValCtor pairTag [AGlobal (ident "named"), lit 1]) (returning 1))
            , declaration "returner" [] (CReturn (AGlobal (ident "named")))
            ]
    assert (eliminated escaping == Just (moduleOf escaping, stats 0 0 0)) "a partial application or a global mention excludes a target"

    -- dictionary metadata, erased parameters
    let withDictionaries = (declaration "m" [param 0, param 1, param 2] (CLet (param 3) (prim IntAdd [local 1, local 2]) (returning 3))){funDictArity = 2}
        useDictionaries = declaration "u" [param 0, param 1, param 2] (CLet (param 3) (LValDirect (ident "m") [local 0, local 1, local 2]) (returning 3))
    case eliminated [withDictionaries, useDictionaries] of
        Just (after, counts) -> do
            assert (fmap funDictArity (Map.lookup (ident "m") (cmoduleDeclarations after)) == Just 1 && paramsOf after "m" == Just [param 1, param 2]) "the dictionary count follows the kept parameters"
            assert (bodyOf after "u" == Just (CLet (param 3) (LValDirect (ident "m") [local 1, local 2]) (returning 3)) && counts == stats 2 1 2 && paramsOf after "u" == Just [param 1, param 2]) "the call drops the leading dictionary"
        Nothing -> assert False "the dictionary module simplifies"
    let erasedUnused = declaration "e" [Param (var 0) RErased False, param 1] (returning 1)
        erasedCaller = declaration "c" [param 0] (CLet (param 1) (LValDirect (ident "e") [AErased, local 0]) (returning 1))
    case eliminated [erasedUnused, erasedCaller] of
        Just (after, _) -> assert (paramsOf after "e" == Just [param 1] && bodyOf after "c" == Just (CLet (param 1) (LValDirect (ident "e") [local 0]) (returning 1))) "an erased dead parameter is removed"
        Nothing -> assert False "the erased module simplifies"

    -- validation and meaning
    let broken = moduleOf [declaration "f" [param 0] (returning 9)]
    assert (eliminateDeadArguments broken == Left (DeadArgumentsInvalid (either id (const []) (lintClosedLCNF broken)))) "malformed input maps the lint errors"
    let compute = declaration "compute" [param 0, param 1] (CLet (param 2) (prim IntAdd [local 0, lit 1]) (returning 2))
        forward = declaration "forward" [param 0, param 1] (CLet (param 2) (LValDirect (ident "compute") [local 0, local 1]) (returning 2))
        hop = declaration "hop" [param 0, param 1] (CTailCall (ident "compute") [local 0, local 1])
        start = declaration "start" [] (CLet (param 0) (LValDirect (ident "forward") [lit 1, lit 2]) (CTailCall (ident "hop") [local 0, lit 3]))
        program = [compute, forward, hop, start]
    case eliminated program of
        Just (after, _) -> assert (evalLCNF (moduleOf program) (ident "start") [] == evalLCNF after (ident "start") [] && evalLCNF after (ident "start") [] == Right (CValLit (LitInt 3))) "removal keeps the meaning of direct and tail chains"
        Nothing -> assert False "the program simplifies"
  where
    prim op = LValPrim (LPrimPure op)
