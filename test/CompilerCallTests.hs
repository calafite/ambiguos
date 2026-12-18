{-# LANGUAGE OverloadedStrings #-}

{-
author: Walter Linhares
created: 2026-12-08
modified: 2026-12-18
-}

module CompilerCallTests (testCompilerCalls) where

import AST (Identifier (..), Literal (..), PrimOp (..))
import Compiler.LCNF
import Compiler.LCNF.Calls (CallPassError (..), materializeGlobalValues, prepareCalls, rewriteKnownCalls)
import Compiler.LCNF.ClosureConvert (closureConvert)
import Compiler.LCNF.Eval (CValue (..), evalLCNF)
import Compiler.LCNF.Lint (LCNFLintError (..), lintClosedLCNF)
import Compiler.LCNF.Lower (lowerLIR)
import Compiler.LCNF.Ownership (insertReferenceCounts)
import Compiler.LCNF.RC (lintRC)
import Compiler.LIR (LPrimOp (..))
import Compiler.LIR.Erase (eraseContext)
import qualified Compiler.LIR.Eval as E
import CompilerDifferentialSupport (probeNames, probeSource, toCValue)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import Support (assert, defineOrDie)
import TypeChecker (Context)

var :: Int -> VarId
var = VarId

param :: Int -> Param
param n = Param (var n) RBoxed False

ident :: String -> Identifier
ident = Identifier . Text.pack

zeroTag, nilTag, consTag :: CtorTag
zeroTag = CtorTag 0 (Identifier "Zero") 0 False
nilTag = CtorTag 0 (Identifier "[]") 0 False
consTag = CtorTag 1 (Identifier ":") 2 False

declaration :: String -> [Param] -> Code -> FunDecl
declaration name params body = FunDecl (ident name) params RBoxed body False Small 0

moduleOf :: [FunDecl] -> CModule
moduleOf declarations =
    CModule
        { cmoduleConstructors = Map.fromList [(ctorName t, t) | t <- [zeroTag, nilTag, consTag]]
        , cmoduleDeclarations = Map.fromList [(funName d, d) | d <- declarations]
        }

-- | callees of arity one, two and three that just return their first parameter.
callees :: [FunDecl]
callees = [declaration ("callee" ++ show n) [param i | i <- [100 .. 99 + n]] (CReturn (AVar (var 100))) | n <- [1 .. 3 :: Int]]

lit :: Integer -> Arg
lit = ALit . LitInt

callerBody :: [FunDecl] -> Code -> Maybe Code
callerBody extra body = do
    rewritten <- either (const Nothing) Just (rewriteKnownCalls (moduleOf (declaration "caller" [param 0] body : extra)))
    funBody <$> Map.lookup (ident "caller") (cmoduleDeclarations rewritten)

testCompilerCalls :: Context -> IO ()
testCompilerCalls prelude = do
    testGlobalMaterialization
    testOverapplicationSplit
    testProjectedCalls
    let rewrite = callerBody callees
        returning n = CReturn (AVar (var n))
        global name = AGlobal (ident name)

    assert
        ( rewrite (CLet (param 1) (LValArg (global "callee2")) (CLet (param 2) (LValApp (var 1) [AVar (var 0), lit 1]) (returning 2)))
            == Just (CLet (param 1) (LValArg (global "callee2")) (CLet (param 2) (LValDirect (ident "callee2") [AVar (var 0), lit 1]) (returning 2)))
        )
        "an exact call of a global alias becomes direct"
    assert
        ( rewrite (CLet (param 1) (LValArg (global "callee2")) (CLet (param 2) (LValArg (AVar (var 1))) (CLet (param 3) (LValApp (var 2) [lit 1, lit 2]) (returning 3))))
            == Just (CLet (param 1) (LValArg (global "callee2")) (CLet (param 2) (LValArg (AVar (var 1))) (CLet (param 3) (LValDirect (ident "callee2") [lit 1, lit 2]) (returning 3))))
        )
        "aliases of aliases stay known"
    assert
        ( rewrite (CLet (param 1) (LValPap (ident "callee3") [AVar (var 0)]) (CLet (param 2) (LValApp (var 1) [lit 1, lit 2]) (returning 2)))
            == Just (CLet (param 1) (LValPap (ident "callee3") [AVar (var 0)]) (CLet (param 2) (LValDirect (ident "callee3") [AVar (var 0), lit 1, lit 2]) (returning 2)))
        )
        "a partial application's captures come first"
    assert
        ( rewrite (CLet (param 1) (LValArg (global "callee3")) (CLet (param 2) (LValApp (var 1) [AVar (var 0)]) (CLet (param 3) (LValApp (var 2) [lit 1, lit 2]) (returning 3))))
            == Just (CLet (param 1) (LValArg (global "callee3")) (CLet (param 2) (LValPap (ident "callee3") [AVar (var 0)]) (CLet (param 3) (LValDirect (ident "callee3") [AVar (var 0), lit 1, lit 2]) (returning 3))))
        )
        "an under-saturated call becomes a tracked partial application"
    let overApplied = CLet (param 1) (LValArg (global "callee1")) (CLet (param 2) (LValApp (var 1) [lit 1, lit 2]) (returning 2))
    assert
        ( rewrite overApplied
            == Just (CLet (param 1) (LValArg (global "callee1")) (CLet (param 3) (LValDirect (ident "callee1") [lit 1]) (CLet (param 2) (LValApp (var 3) [lit 2]) (returning 2))))
        )
        "an over-saturated call is split into a direct call and an application"
    let constructorAlias = CLet (param 1) (LValArg (global "Zero")) (CLet (param 2) (LValApp (var 1) [lit 1]) (returning 2))
    assert (rewrite constructorAlias == Just constructorAlias) "constructor globals are not declarations"
    assert
        ( rewrite
            ( CLet
                (param 1)
                (LValArg (global "callee1"))
                ( CJoin
                    (JoinId 0)
                    [param 5]
                    (returning 5)
                    ( CCase
                        (var 0)
                        [ AltCtor zeroTag [] (CLet (param 2) (LValApp (var 1) [lit 1]) (CJump (JoinId 0) [AVar (var 2)]))
                        , AltDefault (CLet (param 3) (LValApp (var 1) [lit 2]) (CJump (JoinId 0) [AVar (var 3)]))
                        ]
                    )
                )
            )
            == Just
                ( CLet
                    (param 1)
                    (LValArg (global "callee1"))
                    ( CJoin
                        (JoinId 0)
                        [param 5]
                        (returning 5)
                        ( CCase
                            (var 0)
                            [ AltCtor zeroTag [] (CLet (param 2) (LValDirect (ident "callee1") [lit 1]) (CJump (JoinId 0) [AVar (var 2)]))
                            , AltDefault (CLet (param 3) (LValDirect (ident "callee1") [lit 2]) (CJump (JoinId 0) [AVar (var 3)]))
                            ]
                        )
                    )
                )
        )
        "known calls are rewritten through joins and case branches"
    assert
        (rewrite (CLet (param 1) (LValApp (var 0) [lit 1]) (returning 1)) == Just (CLet (param 1) (LValApp (var 0) [lit 1]) (returning 1)))
        "a parameter call is unknown and stays indirect"

    let lintOf body = lintClosedLCNF (moduleOf (declaration "caller" [param 0] body : callees))
        arityOk = CLet (param 1) (LValDirect (ident "callee2") [lit 1, lit 2]) (CLet (param 2) (LValPap (ident "callee3") [lit 1, lit 2]) (CTailCall (ident "callee1") [lit 3]))
    assert (lintOf arityOk == Right ()) "exact direct, strict partial and exact tail arities lint"
    assert
        ( lintOf (CLet (param 1) (LValDirect (ident "callee2") [lit 1]) (returning 1))
            == Left [LCNFDirectCallArity (ident "caller") (ident "callee2") 2 1]
        )
        "a short direct call is rejected"
    assert
        ( lintOf (CLet (param 1) (LValDirect (ident "callee1") [lit 1, lit 2]) (returning 1))
            == Left [LCNFDirectCallArity (ident "caller") (ident "callee1") 1 2]
        )
        "a long direct call is rejected"
    assert
        (lintOf (CTailCall (ident "callee2") [lit 1]) == Left [LCNFDirectCallArity (ident "caller") (ident "callee2") 2 1])
        "a tail call needs the exact arity"
    assert
        ( lintOf (CLet (param 1) (LValPap (ident "callee2") [lit 1, lit 2]) (returning 1))
            == Left [LCNFPapArity (ident "caller") (ident "callee2") 2 2]
        )
        "a saturated partial application is rejected"
    assert
        (lintOf (CLet (param 1) (LValDirect (ident "Zero") []) (returning 1)) == Left [LCNFNotADeclaration (ident "caller") (ident "Zero")])
        "unknown-target errors stay primary"
    assert
        ( case rewriteKnownCalls (moduleOf [declaration "bad" [param 0] (CReturn (AVar (var 9)))]) of
            Left (CallPassInvalid (_ : _)) -> True
            _ -> False
        )
        "invalid input is rejected"
    testDeadAliases
    testReferenceCountsInCalls
    testTailLoops prelude

countCalls :: CModule -> (Int, Int, Int)
countCalls cmodule = foldr add (0, 0, 0) (map (counts . funBody) (Map.elems (cmoduleDeclarations cmodule)))
  where
    add (a, b, c) (x, y, z) = (a + x, b + y, c + z)
    counts code = case code of
        CLet _ value rest -> add (valueCounts value) (counts rest)
        CLetRec bindings rest -> foldr (add . valueCounts . snd) (counts rest) bindings
        CJoin _ _ rhs body -> add (counts rhs) (counts body)
        CCase _ alternatives -> foldr (add . counts . altCode) (0, 0, 0) alternatives
        CTailCall _ _ -> (0, 0, 1)
        _ -> (0, 0, 0)
    valueCounts value = case value of
        LValDirect _ _ -> (1, 0, 0)
        LValClosure _ body -> counts body
        _ -> (0, 0, 0)
    altCode alternative = case alternative of
        AltCtor _ _ body -> body
        AltLit _ body -> body
        AltDefault body -> body

closureCount :: CModule -> Int
closureCount cmodule = sum [closures (funBody d) | d <- Map.elems (cmoduleDeclarations cmodule)]
  where
    closures code = case code of
        CLet _ value rest -> valueClosures value + closures rest
        CLetRec bindings rest -> sum (map (valueClosures . snd) bindings) + closures rest
        CJoin _ _ rhs body -> closures rhs + closures body
        CCase _ alternatives -> sum (map (closures . altBody') alternatives)
        _ -> 0
    valueClosures value = case value of
        LValClosure _ body -> 1 + closures body
        _ -> 0
    altBody' alternative = case alternative of
        AltCtor _ _ body -> body
        AltLit _ body -> body
        AltDefault body -> body

{- | self-tail-recursive loops: a declaration wrapped in a join that jumps to
itself with the original parameters.
-}
loopCount :: CModule -> Int
loopCount cmodule = length [() | d <- Map.elems (cmoduleDeclarations cmodule), isLoop d]
  where
    isLoop d = case funBody d of
        CJoin join _ _ (CJump entry arguments) -> join == entry && arguments == map (AVar . paramId) (funParams d)
        _ -> False

testTailLoops :: Context -> IO ()
testTailLoops prelude = do
    let returning n = CReturn (AVar (var n))
        subOne result operand = CLet (param result) (LValPrim (LPrimPure IntSub) [AVar (var operand), lit 1])
        decl cmodule name = Map.lookup (ident name) (cmoduleDeclarations cmodule)
        bodyOf cmodule name = funBody <$> decl cmodule name
        prepared cmodule = either (const Nothing) Just (prepareCalls cmodule)
        preparedBody extra name = prepared (moduleOfPrepared extra) >>= \after -> bodyOf after name
        ground = CValLit . LitInt
        countdown =
            declaration
                "countdown"
                [param 0]
                ( CCase
                    (var 0)
                    [ AltLit (LitInt 0) (CReturn (lit 0))
                    , AltDefault (subOne 2 0 (CLet (param 3) (LValDirect (ident "countdown") [AVar (var 2)]) (returning 3)))
                    ]
                )
        factorial =
            declaration
                "fact"
                [param 0, param 1]
                ( CCase
                    (var 0)
                    [ AltLit (LitInt 0) (returning 1)
                    , AltDefault
                        ( subOne
                            2
                            0
                            ( CLet
                                (param 3)
                                (LValPrim (LPrimPure IntMul) [AVar (var 1), AVar (var 0)])
                                (CLet (param 4) (LValDirect (ident "fact") [AVar (var 2), AVar (var 3)]) (returning 4))
                            )
                        )
                    ]
                )

    assert
        (preparedBody [declaration "f" [param 0] (CJoin (JoinId 0) [param 1] (returning 1) (CJump (JoinId 0) [AVar (var 0)]))] "f" == Just (returning 0))
        "an identity join is removed"
    let nonIdentity = CJoin (JoinId 0) [param 1] (CLet (param 2) (LValPrim (LPrimPure IntSub) [AVar (var 1), lit 1]) (returning 2)) (CJump (JoinId 0) [AVar (var 0)])
    assert (preparedBody [declaration "f" [param 0] nonIdentity] "f" == Just nonIdentity) "a join that does work is kept"
    let notTail = CLet (param 1) (LValDirect (ident "callee1") [AVar (var 0)]) (CLet (param 2) (LValPrim (LPrimPure IntSub) [AVar (var 1), lit 1]) (returning 2))
    assert (preparedBody [declaration "f" [param 0] notTail] "f" == Just notTail) "only the exact return shape becomes a tail call"
    assert
        ( preparedBody [declaration "f" [param 0] (CLet (param 1) (LValDirect (ident "callee1") [AVar (var 0)]) (returning 1))] "f"
            == Just (CTailCall (ident "callee1") [AVar (var 0)])
        )
        "an exact return call becomes a tail call"

    assert
        ( case prepared (moduleOfPrepared [countdown]) of
            Just after -> case bodyOf after "countdown" of
                Just (CJoin loopJoin [loopParam] _ (CJump entry [AVar original])) ->
                    loopJoin == entry && original == var 0 && paramId loopParam /= var 0 && loopJoin == JoinId 0 && countSelfTails after == 0
                _ -> False
            Nothing -> False
        )
        "self recursion becomes a loop join over fresh parameters"
    assert
        ( case prepared (moduleOfPrepared [declaration "even" [param 0] (CLet (param 1) (LValDirect (ident "odd") [AVar (var 0)]) (returning 1)), declaration "odd" [param 0] (CLet (param 1) (LValDirect (ident "even") [AVar (var 0)]) (returning 1))]) of
            Just after -> bodyOf after "even" == Just (CTailCall (ident "odd") [AVar (var 0)]) && bodyOf after "odd" == Just (CTailCall (ident "even") [AVar (var 0)])
            Nothing -> False
        )
        "mutual tail calls stay tail calls"
    assert
        ( case prepared (moduleOfPrepared [countdown, factorial]) of
            Just after ->
                evalLCNF after (ident "countdown") [ground 5000] == Right (ground 0)
                    && evalLCNF (moduleOfPrepared [countdown]) (ident "countdown") [ground 5000] == Right (ground 0)
                    && evalLCNF after (ident "fact") [ground 5, ground 1] == Right (ground 120)
                    && evalLCNF (moduleOfPrepared [factorial]) (ident "fact") [ground 5, ground 1] == Right (ground 120)
            Nothing -> False
        )
        "loops run thousands of iterations and agree with the original"

    let lengthAcc =
            declaration
                "lenAcc"
                [param 0, param 1]
                ( CCase
                    (var 0)
                    [ AltCtor nilTag [] (returning 1)
                    , AltCtor
                        consTag
                        [var 2, var 3]
                        ( CLet
                            (param 4)
                            (LValPrim (LPrimPure IntAdd) [AVar (var 1), lit 1])
                            (CLet (param 5) (LValDirect (ident "lenAcc") [AVar (var 3), AVar (var 4)]) (returning 5))
                        )
                    ]
                )
        listOf n = foldr (\i rest -> CValCon consTag [ground i, rest]) (CValCon nilTag []) [1 .. n]
    assert
        ( case prepared (moduleOfPrepared [lengthAcc]) of
            Just after -> evalLCNF after (ident "lenAcc") [listOf 300, ground 0] == Right (ground 300) && loopCount after == 1
            Nothing -> False
        )
        "list tail recursion loops and agrees"

    let higherOrder =
            [ declaration "addN" [param 100, param 101] (CLet (param 102) (LValPrim (LPrimPure IntAdd) [AVar (var 100), AVar (var 101)]) (CReturn (AVar (var 102))))
            , declaration
                "main"
                [param 0]
                ( CLet
                    (param 1)
                    (LValPap (ident "addN") [AVar (var 0)])
                    (CLet (param 2) (LValApp (var 1) [lit 1]) (CLet (param 3) (LValApp (var 1) [lit 10]) (CLet (param 4) (LValPrim (LPrimPure IntAdd) [AVar (var 2), AVar (var 3)]) (returning 4))))
                )
            ]
    assert
        ( case prepared (moduleOfPrepared higherOrder) of
            Just after ->
                evalLCNF after (ident "main") [ground 5] == Right (ground 21)
                    && evalLCNF (moduleOfPrepared higherOrder) (ident "main") [ground 5] == Right (ground 21)
                    && (let (direct, _, _) = countCalls after in direct == 2)
            Nothing -> False
        )
        "partial applications agree before and after call rewriting"

    context <- defineOrDie prelude probeSource
    lirModule <- either (\errors -> fail ("probe erase failed: " ++ show errors)) pure (eraseContext context)
    lowered <- either (\failure -> fail ("probe lowering failed: " ++ show failure)) pure (lowerLIR lirModule)
    closed <- either (\failure -> fail ("probe closure conversion failed: " ++ show failure)) pure (closureConvert lowered)
    case prepareCalls closed of
        Left failure -> assert False ("probe module prepares: " ++ show failure)
        Right after -> do
            let observed = [(name, expected, evalLCNF after name []) | name <- probeNames, Right value <- [E.evalModule lirModule name], Just expected <- [toCValue value]]
                mismatches = [o | o@(_, expected, actual) <- observed, actual /= Right expected]
            assert (length observed == length probeNames) "every probe stays comparable after call preparation"
            assert (null mismatches) ("call preparation preserves probe values: " ++ show mismatches)

    preludeLir <- either (\errors -> fail ("prelude erase failed: " ++ show errors)) pure (eraseContext prelude)
    preludeLowered <- either (\failure -> fail ("prelude lowering failed: " ++ show failure)) pure (lowerLIR preludeLir)
    preludeClosed <- either (\failure -> fail ("prelude closure conversion failed: " ++ show failure)) pure (closureConvert preludeLowered)
    case prepareCalls preludeClosed of
        Left failure -> assert False ("the prelude prepares: " ++ show failure)
        Right after -> do
            let (direct, _, tails) = countCalls after
            assert (Map.size (cmoduleDeclarations after) == Map.size (cmoduleDeclarations preludeClosed)) "preparation keeps every declaration"
            assert (closureCount after == 0) "preparation leaves no closures"
            assert (direct > 0) ("the prelude gains direct calls: " ++ show (direct, tails, loopCount after))
  where
    countSelfTails cmodule = let (_, _, tails) = countCalls cmodule in tails
    moduleOfPrepared extra = moduleOf (extra ++ callees)

testDeadAliases :: IO ()
testDeadAliases = do
    let returning n = CReturn (AVar (var n))
        global name = AGlobal (ident name)
        cleaned body = do
            after <- either (const Nothing) Just (prepareCalls (moduleOf (declaration "caller" [param 0] body : callees)))
            funBody <$> Map.lookup (ident "caller") (cmoduleDeclarations after)
    assert
        ( cleaned (CLet (param 1) (LValArg (global "callee1")) (CLet (param 2) (LValApp (var 1) [lit 1]) (returning 2)))
            == Just (CTailCall (ident "callee1") [lit 1])
        )
        "a dead global alias disappears after the call becomes direct"
    let liveGlobal = CLet (param 1) (LValArg (global "callee1")) (CReturn (AVar (var 1)))
    assert (cleaned liveGlobal == Just (CLet (param 1) (LValPap (ident "callee1") []) (CReturn (AVar (var 1))))) "a live global alias becomes a partial application"
    let liveVariable = CLet (param 1) (LValArg (AVar (var 0))) (returning 1)
    assert (cleaned liveVariable == Just liveVariable) "a live variable alias stays"
    let liveLiteral = CLet (param 1) (LValArg (lit 3)) (returning 1)
    assert (cleaned liveLiteral == Just liveLiteral) "a live literal alias stays"
    let deadPrim = CLet (param 1) (LValPrim (LPrimPure IntAdd) [lit 1, lit 2]) (returning 0)
    assert (cleaned deadPrim == Just deadPrim) "a dead primitive stays"
    let deadCtor = CLet (param 1) (LValCtor zeroTag []) (returning 0)
    assert (cleaned deadCtor == Just deadCtor) "a dead constructor stays"
    assert (cleaned (CLet (param 1) (LValPap (ident "callee2") [lit 1]) (returning 0)) == Just (returning 0)) "a dead partial application is dropped"
    let livePap = CLet (param 1) (LValPap (ident "callee2") [lit 1]) (returning 1)
    assert (cleaned livePap == Just livePap) "a live partial application stays"
    assert
        ( cleaned (CLet (param 1) (LValArg (lit 3)) (CLet (param 2) (LValArg (AVar (var 1))) (returning 0)))
            == Just (returning 0)
        )
        "a chain of dead aliases disappears"
    assert
        ( cleaned
            ( CCase
                (var 0)
                [ AltCtor zeroTag [] (CLet (param 1) (LValArg (lit 1)) (returning 0))
                , AltDefault (CJoin (JoinId 0) [param 2] (CLet (param 3) (LValArg (lit 2)) (returning 2)) (CJump (JoinId 0) [lit 5]))
                ]
            )
            == Just
                ( CCase
                    (var 0)
                    [ AltCtor zeroTag [] (returning 0)
                    , AltDefault (CJoin (JoinId 0) [param 2] (returning 2) (CJump (JoinId 0) [lit 5]))
                    ]
                )
        )
        "cleanup recurses through cases and joins"

testReferenceCountsInCalls :: IO ()
testReferenceCountsInCalls = do
    let returning n = CReturn (AVar (var n))
        counted =
            declaration
                "counted"
                [param 0]
                (CInc (var 0) (CLet (param 1) (LValDirect (ident "callee1") [AVar (var 0)]) (CDec (var 0) (returning 1))))
        countdown =
            declaration
                "countdown"
                [param 0]
                ( CCase
                    (var 0)
                    [ AltLit (LitInt 0) (CReturn (ALit (LitInt 0)))
                    , AltDefault
                        ( CInc
                            (var 0)
                            ( CLet
                                (param 2)
                                (LValPrim (LPrimPure IntSub) [AVar (var 0), ALit (LitInt 1)])
                                (CDec (var 0) (CLet (param 3) (LValDirect (ident "countdown") [AVar (var 2)]) (returning 3)))
                            )
                        )
                    ]
                )
        prepared names = either (const Nothing) Just (prepareCalls (moduleOf (names ++ callees)))
    assert
        ( case prepared [counted] of
            Just after -> fmap funBody (Map.lookup (ident "counted") (cmoduleDeclarations after)) == Just (funBody counted)
            Nothing -> False
        )
        "reference counts around a call stay in order"
    assert
        ( case prepared [countdown] of
            Just after -> case fmap funBody (Map.lookup (ident "countdown") (cmoduleDeclarations after)) of
                Just (CJoin _ [loopParam] (CCase _ [_, AltDefault (CInc incremented (CLet _ _ (CDec decremented _)))]) _) ->
                    incremented == paramId loopParam && decremented == paramId loopParam
                _ -> False
            Nothing -> False
        )
        "loopification renames reference-count operands to the loop parameter"

testGlobalMaterialization :: IO ()
testGlobalMaterialization = do
    let nullary = declaration "nullary" [] (CReturn (lit 0))
        showLike = declaration "show" [param 100] (CReturn (AVar (var 100)))
        extras = callees ++ [nullary, showLike]
        materialized decls name = do
            after <- either (const Nothing) Just (materializeGlobalValues (moduleOf decls))
            funBody <$> Map.lookup (ident name) (cmoduleDeclarations after)
        prepared decls name = do
            after <- either (const Nothing) Just (prepareCalls (moduleOf decls))
            funBody <$> Map.lookup (ident name) (cmoduleDeclarations after)
        global name = AGlobal (ident name)
        returning n = CReturn (AVar (var n))

    let overapplied = declaration "caller" [param 0] (CLet (param 1) (LValArg (global "show")) (CLet (param 2) (LValApp (var 1) [AVar (var 0), lit 1]) (returning 2)))
    assert
        ( prepared (overapplied : extras) "caller"
            == Just (CLet (param 3) (LValDirect (ident "show") [AVar (var 0)]) (CLet (param 2) (LValApp (var 3) [lit 1]) (returning 2)))
        )
        "an over-applied declaration global becomes a call followed by an application"
    let valueGlobal = declaration "caller" [param 0] (CLet (param 1) (LValArg (global "nullary")) (returning 1))
    assert (materialized (valueGlobal : extras) "caller" == Just (CLet (param 1) (LValDirect (ident "nullary") []) (returning 1))) "a nullary declaration global is evaluated"

    let positions =
            declaration
                "caller"
                [param 0]
                ( CLet
                    (param 1)
                    (LValCtor consTag [global "callee1", global "Zero"])
                    ( CJoin
                        (JoinId 0)
                        [param 2]
                        (CTailCall (ident "callee2") [global "nullary", AVar (var 2)])
                        (CJump (JoinId 0) [global "callee1"])
                    )
                )
        hoisted =
            CLet
                (param 3)
                (LValPap (ident "callee1") [])
                ( CLet
                    (param 1)
                    (LValCtor consTag [AVar (var 3), global "Zero"])
                    ( CJoin
                        (JoinId 0)
                        [param 2]
                        (CLet (param 4) (LValDirect (ident "nullary") []) (CTailCall (ident "callee2") [AVar (var 4), AVar (var 2)]))
                        (CLet (param 5) (LValPap (ident "callee1") []) (CJump (JoinId 0) [AVar (var 5)]))
                    )
                )
    assert (materialized (positions : extras) "caller" == Just hoisted) "nested declaration globals hoist left to right and constructors stay"
    let returned = declaration "caller" [param 0] (CReturn (global "callee1"))
    assert (materialized (returned : extras) "caller" == Just (CLet (param 1) (LValPap (ident "callee1") []) (returning 1))) "a returned declaration global is materialized"

    let once = materializeGlobalValues (moduleOf (positions : extras))
    assert (either (const False) (\cmodule -> materializeGlobalValues cmodule == Right cmodule && lintClosedLCNF cmodule == Right ()) once) "materialization is idempotent and lints"

testOverapplicationSplit :: IO ()
testOverapplicationSplit = do
    let nullary = declaration "nullary" [] (CReturn (lit 0))
        add2 = declaration "add2" [param 100, param 101] (CLet (param 102) (LValPrim (LPrimPure IntAdd) [AVar (var 100), AVar (var 101)]) (CReturn (AVar (var 102))))
        makeAdder = declaration "makeAdder" [param 100] (CLet (param 101) (LValPap (ident "add2") [AVar (var 100)]) (CReturn (AVar (var 101))))
        extras = callees ++ [nullary, add2, makeAdder]
        rewritten body = callerBody extras body
        global name = AGlobal (ident name)
        returning n = CReturn (AVar (var n))

    assert
        ( rewritten (CLet (param 1) (LValArg (global "callee1")) (CLet (param 2) (LValApp (var 1) [AVar (var 0), lit 1, lit 2]) (returning 2)))
            == Just (CLet (param 1) (LValArg (global "callee1")) (CLet (param 3) (LValDirect (ident "callee1") [AVar (var 0)]) (CLet (param 2) (LValApp (var 3) [lit 1, lit 2]) (returning 2))))
        )
        "a selector applied to extra arguments becomes a call followed by an application"
    assert
        ( rewritten (CLet (param 1) (LValPap (ident "callee2") [AVar (var 0)]) (CLet (param 2) (LValApp (var 1) [lit 1, lit 2]) (returning 2)))
            == Just (CLet (param 1) (LValPap (ident "callee2") [AVar (var 0)]) (CLet (param 3) (LValDirect (ident "callee2") [AVar (var 0), lit 1]) (CLet (param 2) (LValApp (var 3) [lit 2]) (returning 2))))
        )
        "a captured partial application keeps its captures in the saturated call"
    assert
        ( rewritten (CLet (param 1) (LValArg (global "nullary")) (CLet (param 2) (LValApp (var 1) [lit 1]) (returning 2)))
            == Just (CLet (param 1) (LValArg (global "nullary")) (CLet (param 3) (LValDirect (ident "nullary") []) (CLet (param 2) (LValApp (var 3) [lit 1]) (returning 2))))
        )
        "a nullary producer is called before its result is applied"
    let unknown = CLet (param 1) (LValApp (var 0) [lit 1, lit 2]) (returning 1)
    assert (rewritten unknown == Just unknown) "an unknown application is not split"
    assert
        ( rewritten (CLet (param 1) (LValArg (global "callee2")) (CLet (param 2) (LValApp (var 1) [lit 1, lit 2]) (CLet (param 3) (LValApp (var 1) [lit 1]) (returning 3))))
            == Just (CLet (param 1) (LValArg (global "callee2")) (CLet (param 2) (LValDirect (ident "callee2") [lit 1, lit 2]) (CLet (param 3) (LValPap (ident "callee2") [lit 1]) (returning 3))))
        )
        "exact and partial applications behave as before"
    assert
        ( case rewritten (CLet (param 50) (LValArg (global "callee1")) (CLet (param 51) (LValApp (var 50) [lit 1, lit 2]) (returning 51))) of
            Just (CLet _ _ (CLet intermediate _ _)) -> paramId intermediate == var 52
            _ -> False
        )
        "the intermediate variable is fresh"

    let maker = CLet (param 1) (LValArg (global "makeAdder")) (CLet (param 2) (LValApp (var 1) [lit 1, lit 2]) (returning 2))
        original = moduleOf (declaration "caller" [param 0] maker : extras)
    case rewriteKnownCalls original of
        Right after -> do
            assert (rewriteKnownCalls after == Right after) "a second pass changes nothing"
            assert
                (evalLCNF original (ident "caller") [CValLit (LitInt 0)] == evalLCNF after (ident "caller") [CValLit (LitInt 0)] && evalLCNF after (ident "caller") [CValLit (LitInt 0)] == Right (CValLit (LitInt 3)))
                "splitting keeps the meaning"
        Left failure -> assert False ("the overapplication module rewrites: " ++ show failure)

-- | applications of callables projected from statically known constructors.
testProjectedCalls :: IO ()
testProjectedCalls = do
    let rewritten body = callerBody callees body
        x = AVar (var 0)
        returning n = CReturn (AVar (var n))
        -- let m = pap <callee> [x]; let d = ctor [m, 5]; the rest
        withDictionary callee rest =
            CLet (param 1) (LValPap (ident callee) [x]) (CLet (param 2) (LValCtor consTag [AVar (var 1), lit 5]) rest)
        prefix callee = \rest -> withDictionary callee rest
    -- exact application through a projection
    assert
        ( rewritten (prefix "callee2" (CLet (param 3) (LValProj 0 (var 2)) (CLet (param 4) (LValApp (var 3) [lit 1]) (returning 4))))
            == Just (prefix "callee2" (CLet (param 3) (LValProj 0 (var 2)) (CLet (param 4) (LValDirect (ident "callee2") [x, lit 1]) (returning 4))))
        )
        "a projected method applied exactly becomes a direct call and its bindings stay"
    -- under- and over-application
    assert
        ( rewritten (prefix "callee3" (CLet (param 3) (LValProj 0 (var 2)) (CLet (param 4) (LValApp (var 3) [lit 1]) (returning 4))))
            == Just (prefix "callee3" (CLet (param 3) (LValProj 0 (var 2)) (CLet (param 4) (LValPap (ident "callee3") [x, lit 1]) (returning 4))))
        )
        "a projected method applied partially becomes a larger partial application"
    assert
        ( rewritten (prefix "callee2" (CLet (param 3) (LValProj 0 (var 2)) (CLet (param 4) (LValApp (var 3) [lit 1, lit 2]) (returning 4))))
            == Just (prefix "callee2" (CLet (param 3) (LValProj 0 (var 2)) (CLet (param 5) (LValDirect (ident "callee2") [x, lit 1]) (CLet (param 4) (LValApp (var 5) [lit 2]) (returning 4)))))
        )
        "a projected method applied to too many arguments is split with a fresh intermediate"
    -- an unknown sibling does not block the known field
    assert
        ( rewritten
            ( CLet
                (param 1)
                (LValPap (ident "callee2") [x])
                ( CLet
                    (param 2)
                    (LValCtor consTag [AVar (var 1), x])
                    (CLet (param 3) (LValProj 0 (var 2)) (CLet (param 4) (LValProj 1 (var 2)) (CLet (param 5) (LValApp (var 3) [lit 1]) (CLet (param 6) (LValApp (var 4) [lit 1]) (returning 6)))))
                )
            )
            == Just
                ( CLet
                    (param 1)
                    (LValPap (ident "callee2") [x])
                    ( CLet
                        (param 2)
                        (LValCtor consTag [AVar (var 1), x])
                        (CLet (param 3) (LValProj 0 (var 2)) (CLet (param 4) (LValProj 1 (var 2)) (CLet (param 5) (LValDirect (ident "callee2") [x, lit 1]) (CLet (param 6) (LValApp (var 4) [lit 1]) (returning 6)))))
                    )
                )
        )
        "the known field resolves while the unknown sibling stays dynamic"
    -- nested constructors and two projections
    assert
        ( rewritten
            ( CLet
                (param 1)
                (LValPap (ident "callee2") [x])
                ( CLet
                    (param 2)
                    (LValCtor consTag [AVar (var 1), lit 5])
                    ( CLet
                        (param 3)
                        (LValCtor consTag [AVar (var 2), lit 6])
                        (CLet (param 4) (LValProj 0 (var 3)) (CLet (param 5) (LValProj 0 (var 4)) (CLet (param 6) (LValApp (var 5) [lit 1]) (returning 6))))
                    )
                )
            )
            == Just
                ( CLet
                    (param 1)
                    (LValPap (ident "callee2") [x])
                    ( CLet
                        (param 2)
                        (LValCtor consTag [AVar (var 1), lit 5])
                        ( CLet
                            (param 3)
                            (LValCtor consTag [AVar (var 2), lit 6])
                            (CLet (param 4) (LValProj 0 (var 3)) (CLet (param 5) (LValProj 0 (var 4)) (CLet (param 6) (LValDirect (ident "callee2") [x, lit 1]) (returning 6))))
                        )
                    )
                )
        )
        "a nested projection resolves the inner partial application"
    -- aliases of the constructor and of the projected method
    assert
        ( rewritten (prefix "callee2" (CLet (param 3) (LValArg (AVar (var 2))) (CLet (param 4) (LValProj 0 (var 3)) (CLet (param 5) (LValArg (AVar (var 4))) (CLet (param 6) (LValApp (var 5) [lit 1]) (returning 6))))))
            == Just (prefix "callee2" (CLet (param 3) (LValArg (AVar (var 2))) (CLet (param 4) (LValProj 0 (var 3)) (CLet (param 5) (LValArg (AVar (var 4))) (CLet (param 6) (LValDirect (ident "callee2") [x, lit 1]) (returning 6))))))
        )
        "aliases keep the knowledge"
    -- an unknown source and malformed input
    let unknownSource = CLet (param 1) (LValProj 0 (var 0)) (CLet (param 2) (LValApp (var 1) [lit 1]) (returning 2))
        unknownModule = moduleOf (declaration "caller" [param 0] unknownSource : callees)
    assert (rewritten unknownSource == Just unknownSource) "a projection from an unknown value stays dynamic"
    assert (case rewriteKnownCalls (moduleOf [declaration "caller" [param 0] (returning 9)]) of Left (CallPassInvalid (_ : _)) -> True; _ -> False) "malformed input is rejected"
    assert (fmap (const ()) (rewriteKnownCalls unknownModule) == Right ()) "the unknown-source module is valid"
    -- a join parameter is not known, even when a known constructor exists outside
    let joined =
            prefix
                "callee2"
                ( CJoin
                    (JoinId 0)
                    [param 10]
                    (CLet (param 11) (LValProj 0 (var 10)) (CLet (param 12) (LValApp (var 11) [lit 1]) (returning 12)))
                    (CJump (JoinId 0) [AVar (var 2)])
                )
    assert (rewritten joined == Just joined) "a join parameter does not inherit known values"
    -- determinism, idempotence, meaning and reference counting
    let whole = moduleOf (declaration "caller" [param 0] (prefix "callee2" (CLet (param 3) (LValProj 0 (var 2)) (CLet (param 4) (LValApp (var 3) [lit 1]) (returning 4)))) : callees)
    case (rewriteKnownCalls whole, prepareCalls whole) of
        (Right after, Right ready) -> do
            assert (rewriteKnownCalls after == Right after && prepareCalls ready == Right ready) "preparation is idempotent"
            assert (rewriteKnownCalls whole == Right after) "preparation is deterministic"
            assert (evalLCNF whole (ident "caller") [CValLit (LitInt 3)] == evalLCNF ready (ident "caller") [CValLit (LitInt 3)]) "the meaning is kept"
            case insertReferenceCounts ready of
                Right counted -> assert (lintRC counted == Right ()) "the counted projected-call module passes the RC lint"
                Left failure -> assert False (show failure)
        _ -> assert False "the projected-call module prepares"
