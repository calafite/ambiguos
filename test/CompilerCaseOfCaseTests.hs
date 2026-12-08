{-# LANGUAGE OverloadedStrings #-}

module CompilerCaseOfCaseTests (testCompilerCaseOfCase) where

import AST (Identifier (..), Literal (..), PrimOp (..))
import Compiler.LCNF
import Compiler.LCNF.CaseOfCase (CaseOfCaseError (..), CaseOfCaseStats (..), caseOfCaseLCNF)
import Compiler.LCNF.Eval (CValue (..), evalLCNF)
import Compiler.LCNF.Lint (lintClosedLCNF)
import Compiler.LCNF.Simplify (simplifyLCNF)
import Compiler.LIR (LPrimOp (..))
import Data.List (nub)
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

falseTag, trueTag, pairTag :: CtorTag
falseTag = CtorTag 0 (Identifier "False") 0 True
trueTag = CtorTag 1 (Identifier "True") 0 True
pairTag = CtorTag 0 (Identifier "Pair") 2 False

declaration :: String -> [Param] -> Code -> FunDecl
declaration name params body = FunDecl (ident name) params RBoxed body False Small 0

moduleOf :: [FunDecl] -> CModule
moduleOf declarations =
    CModule
        { cmoduleConstructors = Map.fromList [(ctorName t, t) | t <- [falseTag, trueTag, pairTag]]
        , cmoduleDeclarations = Map.fromList [(funName d, d) | d <- declarations]
        }

returning :: Int -> Code
returning = CReturn . local

stats :: Int -> Int -> Int -> Int -> CaseOfCaseStats
stats = CaseOfCaseStats

pass :: [FunDecl] -> Either CaseOfCaseError (CModule, CaseOfCaseStats)
pass = caseOfCaseLCNF . moduleOf

bodyOf :: CModule -> String -> Maybe Code
bodyOf cmodule name = funBody <$> Map.lookup (ident name) (cmoduleDeclarations cmodule)

-- | Every identifier bound in a body, closures included.
binders :: Code -> [VarId]
binders code = case code of
    CLet p _ rest -> paramId p : binders rest
    CLetRec bindings rest -> map (paramId . fst) bindings ++ binders rest
    CJoin _ params rhs body -> map paramId params ++ binders rhs ++ binders body
    CCase _ alternatives -> concat [bound alternative ++ binders (altBody alternative) | alternative <- alternatives]
    CInc _ rest -> binders rest
    CDec _ rest -> binders rest
    _ -> []
  where
    bound alternative = case alternative of
        AltCtor _ names _ -> names
        _ -> []

joinsOf :: Code -> [JoinId]
joinsOf code = case code of
    CLet _ _ rest -> joinsOf rest
    CJoin join _ rhs body -> join : joinsOf rhs ++ joinsOf body
    CCase _ alternatives -> concatMap (joinsOf . altBody) alternatives
    CInc _ rest -> joinsOf rest
    CDec _ rest -> joinsOf rest
    _ -> []

altBody :: Alt -> Code
altBody alternative = case alternative of
    AltCtor _ _ body -> body
    AltLit _ body -> body
    AltDefault body -> body

testCompilerCaseOfCase :: IO ()
testCompilerCaseOfCase = do
    let j n = JoinId n
        boolContinuation = CCase (var 1) [AltCtor trueTag [] (CReturn (lit 10)), AltDefault (CReturn (lit 20))]
        producer =
            CCase (var 0)
                [ AltLit (LitInt 0) (CLet (param 2) (LValCtor falseTag []) (CJump (j 0) [local 2]))
                , AltDefault (CLet (param 3) (LValCtor trueTag []) (CJump (j 0) [local 3]))
                ]
        basic = declaration "f" [param 0] (CJoin (j 0) [param 1] boolContinuation producer)
        number = CValLit . LitInt
    case pass [basic] of
        Right (after, counts) -> do
            assert (counts == stats 1 2 12 0 && lintClosedLCNF after == Right ()) "the join is replaced by two continuation copies"
            assert (and [evalLCNF (moduleOf [basic]) (ident "f") [number n] == evalLCNF after (ident "f") [number n] | n <- [0, 1]]) "the rewrite keeps the meaning"
            assert (bodyOf after "f" /= Nothing && all (`notElem` joinsOf (maybe CUnreachable id (bodyOf after "f"))) [j 0]) "the original join is gone"
            case simplifyLCNF after of
                Right (simple, _) ->
                    assert
                        (bodyOf simple "f" == Just (CCase (var 0) [AltLit (LitInt 0) (CReturn (lit 20)), AltDefault (CReturn (lit 10))]))
                        "known constructors collapse to direct branch results"
                Left _ -> assert False "the rewritten module simplifies"
            assert (fmap (\(second, secondStats) -> second == after && secondStats == mempty) (caseOfCaseLCNF after) == Right True) "a second run changes nothing"
        Left failure -> assert False ("the basic module rewrites: " ++ show failure)

    -- an unknown result is cloned into the jump
    let unknown = declaration "f" [param 0] (CJoin (j 0) [param 1] boolContinuation (CJump (j 0) [local 0]))
    case pass [unknown] of
        Right (after, counts) -> do
            assert (bodyOf after "f" == Just (CLet (param 2) (LValArg (local 0)) (CCase (var 2) [AltCtor trueTag [] (CReturn (lit 10)), AltDefault (CReturn (lit 20))])) && counts == stats 1 1 6 0) "the case is cloned at the jump"
            let values = [CValCon trueTag [], CValCon falseTag []]
            assert (and [evalLCNF (moduleOf [unknown]) (ident "f") [value] == evalLCNF after (ident "f") [value] | value <- values]) "an unknown result keeps its meaning"
        Left failure -> assert False ("the unknown module rewrites: " ++ show failure)

    -- fresh binders and joins in every copy
    let pairContinuation =
            CCase (var 1)
                [ AltCtor pairTag [var 4, var 5]
                    ( CLet (param 6) (LValPrim (LPrimPure IntAdd) [local 4, local 5])
                        (CJoin (j 1) [param 7] (returning 7) (CJump (j 1) [local 6]))
                    )
                , AltDefault (CReturn (lit 0))
                ]
        pairProducer =
            CCase (var 0)
                [ AltLit (LitInt 0) (CLet (param 2) (LValCtor pairTag [lit 1, lit 2]) (CJump (j 0) [local 2]))
                , AltDefault (CLet (param 3) (LValCtor pairTag [lit 3, lit 4]) (CJump (j 0) [local 3]))
                ]
        fresh = declaration "f" [param 0] (CJoin (j 0) [param 1] pairContinuation pairProducer)
    case pass [fresh] of
        Right (after, counts) -> do
            let body = maybe CUnreachable id (bodyOf after "f")
                ids = binders body
            assert (lintClosedLCNF after == Right () && length ids == length (nub ids) && length (joinsOf body) == length (nub (joinsOf body))) "every copy has its own binders and joins"
            assert (counts == stats 1 2 18 0) "the copies are counted"
            assert (and [evalLCNF (moduleOf [fresh]) (ident "f") [number n] == evalLCNF after (ident "f") [number n] | n <- [0, 1]]) "the copied binders keep the meaning"
        Left failure -> assert False ("the pair module rewrites: " ++ show failure)

    -- calls stay inside their alternatives, after the producer's own work
    let work = declaration "work" [param 0] (returning 0)
        side = declaration "side" [param 0] (returning 0)
        effectful =
            declaration "f" [param 0]
                ( CJoin (j 0) [param 1]
                    (CCase (var 1) [AltCtor trueTag [] (CLet (param 2) (LValDirect (ident "side") [lit 1]) (returning 2)), AltDefault (CReturn (lit 0))])
                    (CLet (param 3) (LValDirect (ident "work") [local 0]) (CJump (j 0) [local 3]))
                )
    case pass [work, side, effectful] of
        Right (after, _) ->
            assert
                ( bodyOf after "f"
                    == Just
                        ( CLet (param 3) (LValDirect (ident "work") [local 0])
                            ( CLet (param 4) (LValArg (local 3))
                                (CCase (var 4) [AltCtor trueTag [] (CLet (param 5) (LValDirect (ident "side") [lit 1]) (returning 5)), AltDefault (CReturn (lit 0))])
                            )
                        )
                )
                "calls remain in the copied alternatives, after the producer's work"
        Left failure -> assert False ("the effectful module rewrites: " ++ show failure)

    -- guardrails leave the module untouched
    let guarded name declarations = case pass declarations of
            Right (after, counts) -> assert (after == moduleOf declarations && counts == stats 0 0 0 1) (name ++ " is skipped once")
            Left failure -> assert False (name ++ ": " ++ show failure)
        wide = CCase (var 1) ([AltLit (LitInt k) (CReturn (lit k)) | k <- [0 .. 20]] ++ [AltDefault (CReturn (lit 0))])
        manyJumps = CCase (var 0) ([AltLit (LitInt k) (CJump (j 0) [lit k]) | k <- [0 .. 8]] ++ [AltDefault CUnreachable])
        recursive = CCase (var 1) [AltLit (LitInt 0) (CReturn (lit 0)), AltDefault (CJump (j 0) [lit 0])]
    guarded "a large continuation" [declaration "f" [param 0] (CJoin (j 0) [param 1] wide (CJump (j 0) [local 0]))]
    guarded "a producer with too many jumps" [declaration "f" [param 0] (CJoin (j 0) [param 1] boolContinuation manyJumps)]
    guarded "a recursive continuation" [declaration "f" [param 0] (CJoin (j 0) [param 1] recursive (CJump (j 0) [local 0]))]
    let unused = declaration "f" [param 0] (CJoin (j 0) [param 1] boolContinuation (CReturn (lit 1)))
    assert (pass [unused] == Right (moduleOf [unused], mempty)) "an unused join is neither rewritten nor counted"

    -- validation
    let broken = moduleOf [declaration "f" [param 0] (returning 9)]
    assert (caseOfCaseLCNF broken == Left (CaseOfCaseInvalid (either id (const []) (lintClosedLCNF broken)))) "malformed input maps the lint errors"
