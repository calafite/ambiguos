{-# LANGUAGE OverloadedStrings #-}

module CompilerCaseOfCaseTests (testCompilerCaseOfCase) where

import AST (Identifier (..), Literal (..), PrimOp (..))
import Compiler.LCNF
import Compiler.LCNF.CaseOfCase (CaseOfCaseError (..), CaseOfCaseStats (..), caseOfCaseLCNF)
import Compiler.LCNF.Eval (CValue (..), evalLCNF)
import Compiler.LCNF.Inline (codeSize)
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
    testSpines
    testMultiParameter

directTargets :: Code -> [Identifier]
directTargets code = case code of
    CLet _ value rest -> [target | LValDirect target _ <- [value]] ++ directTargets rest
    CJoin _ _ rhs body -> directTargets rhs ++ directTargets body
    CCase _ alternatives -> concatMap (directTargets . altBody) alternatives
    CInc _ rest -> directTargets rest
    CDec _ rest -> directTargets rest
    _ -> []

-- | Continuations that bind values before their case.
testSpines :: IO ()
testSpines = do
    let j n = JoinId n
        classify = declaration "classify" [param 0] (CLet (param 1) (LValPrim (LPrimPure IntEq) [local 0, lit 0]) (returning 1))
        adder = declaration "adder" [param 0, param 1] (CLet (param 2) (LValPrim (LPrimPure IntAdd) [local 0, local 1]) (returning 2))
        effect = declaration "effect" [param 0] (returning 0)
        helpers = [classify, adder, effect]
        branches = [AltLit (LitInt 1) (CReturn (lit 10)), AltDefault (CReturn (lit 20))]
        number = CValLit . LitInt
        agree original after entry probes = and [evalLCNF (moduleOf original) (ident entry) [number n] == evalLCNF after (ident entry) [number n] | n <- probes]
        spine name declarations entry probes expectedJumps = case pass declarations of
            Right (after, counts) ->
                assert (removedCaseJoins counts == 1 && rewrittenCaseJumps counts == expectedJumps && lintClosedLCNF after == Right () && agree declarations after entry probes) (name ++ " is rewritten and keeps its meaning")
            Left failure -> assert False (name ++ ": " ++ show failure)
        unchanged name declarations = assert (pass declarations == Right (moduleOf declarations, mempty)) (name ++ " is not a candidate")
        twoWay = CCase (var 0) [AltLit (LitInt 0) (CJump (j 0) [lit 0]), AltDefault (CJump (j 0) [lit 5])]

    -- a primitive before the case
    let pureSpine = declaration "f" [param 0] (CJoin (j 0) [param 1] (CLet (param 2) (LValPrim (LPrimPure IntAdd) [local 1, lit 1]) (CCase (var 2) branches)) twoWay)
    spine "a primitive before the case" (pureSpine : helpers) "f" [0, 1] 2
    case pass [pureSpine] of
        Right (after, _) -> case simplifyLCNF after of
            Right (simple, _) -> assert (bodyOf simple "f" == Just (CCase (var 0) [AltLit (LitInt 0) (CReturn (lit 10)), AltDefault (CReturn (lit 20))])) "the primitive folds into direct branch results"
            Left _ -> assert False "the spine rewrite simplifies"
        Left failure -> assert False (show failure)

    -- a direct call before the case stays at the old jump point
    let directSpine =
            declaration "f" [param 0]
                ( CJoin (j 0) [param 1]
                    (CLet (param 2) (LValDirect (ident "classify") [local 1]) (CCase (var 2) [AltCtor trueTag [] (CReturn (lit 1)), AltDefault (CReturn (lit 0))]))
                    (CLet (param 3) (LValPrim (LPrimPure IntAdd) [local 0, lit 1]) (CJump (j 0) [local 3]))
                )
    spine "a direct call before the case" (directSpine : helpers) "f" [-1, 3] 1
    case pass (directSpine : helpers) of
        Right (after, _) ->
            assert
                ( bodyOf after "f"
                    == Just
                        ( CLet (param 3) (LValPrim (LPrimPure IntAdd) [local 0, lit 1])
                            ( CLet (param 4) (LValArg (local 3))
                                (CLet (param 5) (LValDirect (ident "classify") [local 4]) (CCase (var 5) [AltCtor trueTag [] (CReturn (lit 1)), AltDefault (CReturn (lit 0))]))
                            )
                        )
                )
                "the call follows the producer's work inside the copy"
        Left failure -> assert False (show failure)

    -- a dynamic call before the case
    let dynamicSpine =
            declaration "f" [param 0]
                ( CLet (param 1) (LValPap (ident "adder") [lit 1])
                    ( CJoin (j 0) [param 2]
                        (CLet (param 3) (LValApp (var 1) [local 2]) (CCase (var 3) branches))
                        (CJump (j 0) [local 0])
                    )
                )
    spine "a dynamic call before the case" (dynamicSpine : helpers) "f" [1, 5] 1

    -- an independent binding keeps its place, in every copy
    let sideSpine = declaration "f" [param 0] (CJoin (j 0) [param 1] (CLet (param 2) (LValDirect (ident "effect") [lit 0]) (CCase (var 1) branches)) twoWay)
    spine "an independent call before the case" (sideSpine : helpers) "f" [0, 1] 2
    case pass (sideSpine : helpers) of
        Right (after, _) -> assert (fmap directTargets (bodyOf after "f") == Just [ident "effect", ident "effect"]) "the independent call is cloned into both copies"
        Left failure -> assert False (show failure)

    -- chained subjects
    let chained = declaration "f" [param 0] (CJoin (j 0) [param 1] (CLet (param 2) (LValPrim (LPrimPure IntAdd) [local 1, lit 1]) (CLet (param 3) (LValPrim (LPrimPure IntMul) [local 2, lit 2]) (CCase (var 3) [AltLit (LitInt 4) (CReturn (lit 10)), AltDefault (CReturn (lit 20))]))) (CJump (j 0) [local 0]))
    spine "chained bindings" (chained : helpers) "f" [1, 0] 1

    -- conservative rejections
    let lostSubject = declaration "f" [param 0] (CJoin (j 0) [param 1] (CLet (param 2) (LValDirect (ident "classify") [local 1]) (CCase (var 1) branches)) (CJump (j 0) [local 0]))
    unchanged "a case on the original result after it was consumed" (lostSubject : helpers)
    unchanged "a continuation that returns" (declaration "f" [param 0] (CJoin (j 0) [param 1] (CLet (param 2) (LValPrim (LPrimPure IntAdd) [local 1, lit 1]) (returning 2)) (CJump (j 0) [local 0])) : helpers)
    unchanged "a continuation with a nested join" (declaration "f" [param 0] (CJoin (j 0) [param 1] (CJoin (j 1) [param 2] (returning 2) (CCase (var 1) branches)) (CJump (j 0) [local 0])) : helpers)

    -- the budget prices the prefix
    let longChain = foldr (\k inner -> CLet (param (2 + k)) (LValPrim (LPrimPure IntAdd) [local (1 + k), lit 1]) inner) (CCase (var 42) branches) [0 .. 40]
    assert
        ( pass (declaration "f" [param 0] (CJoin (j 0) [param 1] longChain (CJump (j 0) [local 0])) : helpers)
            == Right (moduleOf (declaration "f" [param 0] (CJoin (j 0) [param 1] longChain (CJump (j 0) [local 0])) : helpers), stats 0 0 0 1)
        )
        "an oversized spine is skipped once"

    -- every value form that reads the subject extends the spine
    let formSpine form = declaration "f" [param 0] (CJoin (j 0) [param 1] (CLet (param 2) form (CCase (var 2) [AltDefault (CReturn (lit 0))])) (CJump (j 0) [lit 0]))
        forms =
            [ ("a copy", LValArg (local 1))
            , ("an application of the result", LValApp (var 1) [lit 1])
            , ("a direct call", LValDirect (ident "classify") [local 1])
            , ("a partial application", LValPap (ident "adder") [local 1])
            , ("a constructor", LValCtor pairTag [local 1, lit 1])
            , ("a projection", LValProj 0 (var 1))
            , ("a primitive", LValPrim (LPrimPure IntAdd) [local 1, lit 1])
            ]
    mapM_
        ( \(name, form) -> case pass (formSpine form : helpers) of
            Right (_, counts) -> assert (removedCaseJoins counts == 1) (name ++ " keeps the spine going")
            Left failure -> assert False (name ++ ": " ++ show failure)
        )
        forms

-- | Joins that take several parameters.
testMultiParameter :: IO ()
testMultiParameter = do
    let j n = JoinId n
        number = CValLit . LitInt
        agree original after entry probes = and [evalLCNF (moduleOf original) (ident entry) [number n] == evalLCNF after (ident entry) [number n] | n <- probes]
        rewritten name declarations entry probes sites paramCount continuation = case pass declarations of
            Right (after, counts) -> do
                assert (counts == stats 1 sites (sites * (paramCount + codeSize continuation)) 0) (name ++ " has its exact stats")
                assert (lintClosedLCNF after == Right () && agree declarations after entry probes) (name ++ " lints and keeps its meaning")
                assert (maybe False (\body -> j 0 `notElem` joinsOf body) (bodyOf after entry)) (name ++ " drops the join")
                pure (Just after)
            Left failure -> assert False (name ++ ": " ++ show failure) >> pure Nothing
        twoSites first second = CCase (var 0) [AltLit (LitInt 0) (CJump (j 0) first), AltDefault (CJump (j 0) second)]

    -- a case on the first of two parameters, the second used in a branch
    let firstCont = CCase (var 1) [AltLit (LitInt 0) (returning 2), AltDefault (CLet (param 3) (LValPrim (LPrimPure IntAdd) [local 2, lit 1]) (returning 3))]
        firstJoin = declaration "f" [param 0] (CJoin (j 0) [param 1, param 2] firstCont (twoSites [lit 0, lit 7] [lit 1, lit 9]))
    firstResult <- rewritten "a case on the first parameter" [firstJoin] "f" [0, 1] 2 2 firstCont
    case firstResult of
        Just after -> assert (fmap fst (caseOfCaseLCNF after) == Right after && caseOfCaseLCNF after == Right (after, mempty)) "the rewrite is idempotent"
        Nothing -> pure ()
    assert (pass [firstJoin] == pass [firstJoin]) "the rewrite is deterministic"

    -- a subject computed from both parameters
    let sumCont = CLet (param 3) (LValPrim (LPrimPure IntAdd) [local 1, local 2]) (CCase (var 3) [AltLit (LitInt 5) (CReturn (lit 10)), AltDefault (CReturn (lit 20))])
    _ <- rewritten "a subject computed from both parameters" [declaration "f" [param 0] (CJoin (j 0) [param 1, param 2] sumCont (CJump (j 0) [local 0, lit 2]))] "f" [3, 0] 1 2 sumCont

    -- arguments that swap keep their parallel meaning
    let swapCont = CLet (param 4) (LValPrim (LPrimPure IntSub) [local 2, local 3]) (CCase (var 4) [AltDefault (returning 4)])
        swapped = declaration "f" [param 0, param 1] (CJoin (j 0) [param 2, param 3] swapCont (CJump (j 0) [local 1, local 0]))
    case pass [swapped] of
        Right (after, _) -> do
            assert
                ( bodyOf after "f"
                    == Just
                        ( CLet (param 5) (LValArg (local 1))
                            ( CLet (param 6) (LValArg (local 0))
                                (CLet (param 7) (LValPrim (LPrimPure IntSub) [local 5, local 6]) (CCase (var 7) [AltDefault (returning 7)]))
                            )
                        )
                )
                "swapped arguments are bound to fresh parameters in order"
            assert (and [evalLCNF (moduleOf [swapped]) (ident "f") [number p, number q] == evalLCNF after (ident "f") [number p, number q] | (p, q) <- [(5, 2), (1, 9)]]) "swapping keeps the meaning"
        Left failure -> assert False (show failure)

    -- a duplicated argument
    let duplicated = CCase (var 3) [AltLit (LitInt 6) (CReturn (lit 10)), AltDefault (CReturn (lit 20))]
        duplicatedCont = CLet (param 3) (LValPrim (LPrimPure IntAdd) [local 1, local 2]) duplicated
    _ <- rewritten "a duplicated argument" [declaration "f" [param 0] (CJoin (j 0) [param 1, param 2] duplicatedCont (CJump (j 0) [local 0, local 0]))] "f" [3, 1] 1 2 duplicatedCont

    -- a case on the middle of three parameters
    let middleCont = CCase (var 2) [AltLit (LitInt 0) (returning 1), AltDefault (returning 3)]
    _ <- rewritten "a case on the middle parameter" [declaration "f" [param 0] (CJoin (j 0) [param 1, param 2, param 3] middleCont (twoSites [lit 1, lit 0, lit 2] [lit 3, lit 4, lit 5]))] "f" [0, 1] 2 3 middleCont

    -- binders and joins in the copies stay unique
    let localCont = CCase (var 1) [AltDefault (CLet (param 3) (LValPrim (LPrimPure IntAdd) [local 1, local 2]) (CJoin (j 1) [param 4] (returning 4) (CJump (j 1) [local 3])))]
    freshResult <- rewritten "a continuation with local binders" [declaration "f" [param 0] (CJoin (j 0) [param 1, param 2] localCont (twoSites [lit 1, lit 2] [lit 3, lit 4]))] "f" [0, 1] 2 2 localCont
    case freshResult >>= \after -> bodyOf after "f" of
        Just body -> assert (length (binders body) == length (nub (binders body)) && length (joinsOf body) == length (nub (joinsOf body))) "every copy has its own binders and joins"
        Nothing -> pure ()

    -- a case on a free variable is not a candidate
    let freeCase = declaration "f" [param 0] (CJoin (j 0) [param 1, param 2] (CCase (var 0) [AltDefault (CReturn (lit 1))]) (CJump (j 0) [lit 1, lit 2]))
    assert (pass [freeCase] == Right (moduleOf [freeCase], mempty)) "a case on a free variable is not a candidate"

    -- the aliases count against the budget
    let wide = CCase (var 1) ([AltLit (LitInt k) (CReturn (lit k)) | k <- [0 .. 11]] ++ [AltDefault (CReturn (lit 0))])
        eightParams = [param (1 + k) | k <- [0 .. 7]]
        eightJumps = CCase (var 0) ([AltLit (LitInt k) (CJump (j 0) (replicate 8 (lit k))) | k <- [0 .. 6]] ++ [AltDefault (CJump (j 0) (replicate 8 (lit 9)))])
        budget = declaration "f" [param 0] (CJoin (j 0) eightParams wide eightJumps)
    assert (codeSize wide == 27 && 8 * (1 + codeSize wide) <= 256 && 8 * (8 + codeSize wide) > 256) "the budget fixture crosses the limit only because of the aliases"
    assert (pass [budget] == Right (moduleOf [budget], stats 0 0 0 1)) "eight parameters at eight sites exceed the budget"
