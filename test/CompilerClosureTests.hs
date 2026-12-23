{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-08
-- modified: 2026-12-23

module CompilerClosureTests (testCompilerClosures) where

import AST (Identifier (..), Literal (..), PrimOp (..))
import Compiler.LCNF
import Compiler.LCNF.ClosureConvert (ClosureConvertError (..), closureConvert, freeVariablesCode, liftNonRecursiveClosures)
import Compiler.LCNF.Eval (CValue (..), evalLCNF)
import Compiler.LCNF.Lint (LCNFLintError (..), lintClosedLCNF, lintLCNF)
import Compiler.LCNF.Lower (lowerLIR)
import Compiler.LIR (LPrimOp (..))
import qualified Compiler.LIR.Eval as E
import CompilerDifferentialSupport (probeNames, probeSource, toCValue)
import Compiler.LIR.Erase (eraseContext)
import qualified Data.Map.Lazy as Lazy
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import qualified Data.Text as Text
import Support (assert, defineOrDie)
import TypeChecker (Context)

var :: Int -> VarId
var = VarId

param :: Int -> Param
param n = Param (var n) RBoxed False

vars :: [Int] -> Set.Set VarId
vars = Set.fromList . map var

succTag, zeroTag :: CtorTag
zeroTag = CtorTag 0 (Identifier "Zero") 0 False
succTag = CtorTag 1 (Identifier "Succ") 1 False

testCompilerClosures :: Context -> IO ()
testCompilerClosures prelude = do
    let free = freeVariablesCode
    assert (free (CLet (param 1) (LValArg (AVar (var 0))) (CReturn (AVar (var 1)))) == vars [0]) "let: rhs free, binder bound in the body"
    assert (free (CLet (param 1) (LValArg (AVar (var 1))) (CReturn (AVar (var 1)))) == vars [1]) "let: the binder is not in scope in its own rhs"
    assert
        ( free (CLetRec [(param 1, LValClosure [param 2] (CLet (param 3) (LValApp (var 1) [AVar (var 2), AVar (var 9)]) (CReturn (AVar (var 3)))))] (CReturn (AVar (var 1))))
            == vars [9]
        )
        "letrec: binders scope over every rhs and the body"
    assert (free (CJoin (JoinId 0) [param 1] (CReturn (AVar (var 1))) (CJump (JoinId 0) [AVar (var 5)])) == vars [5]) "join: params bind only the rhs"
    assert (free (CJoin (JoinId 0) [param 1] (CReturn (AVar (var 7))) (CJump (JoinId 0) [ALit (LitInt 1)])) == vars [7]) "join: the rhs contributes its free variables"
    assert
        ( free (CCase (var 0) [AltCtor succTag [var 1] (CReturn (AVar (var 1))), AltCtor zeroTag [] (CReturn (AVar (var 2))), AltDefault CUnreachable])
            == vars [0, 2]
        )
        "case: scrutinee free, constructor binders local to their alternative"
    assert (free (CLet (param 1) (LValProj 0 (var 3)) (CReturn (AVar (var 1)))) == vars [3]) "projection source is free"
    assert (free (CLet (param 1) (LValApp (var 4) [AVar (var 5), AGlobal (Identifier "g"), AErased]) (CReturn (AVar (var 1)))) == vars [4, 5]) "application function and arguments are free"
    assert (free (CLet (param 1) (LValCtor succTag [AVar (var 6)]) (CReturn (AVar (var 1)))) == vars [6]) "constructor arguments are free"
    assert (free (CLet (param 1) (LValPrim (LPrimPure IntAdd) [AVar (var 7), ALit (LitInt 1)]) (CReturn (AVar (var 1)))) == vars [7]) "primitive arguments are free"
    assert (free (CLet (param 1) (LValReset (var 8) 1) (CLet (param 2) (LValReuse (var 1) succTag [AVar (var 9)]) (CReturn (AVar (var 2))))) == vars [8, 9]) "reset and reuse operands are free"
    assert
        ( free (CLet (param 1) (LValClosure [param 2] (CLet (param 3) (LValClosure [param 4] (CReturn (AVar (var 0)))) (CReturn (AVar (var 2))))) (CReturn (AVar (var 1))))
            == vars [0]
        )
        "a nested closure captures through its enclosing closure"
    assert (free (CTailCall (Identifier "f") [AVar (var 3), AGlobal (Identifier "g")]) == vars [3]) "global names are not variables"
    assert (free (CInc (var 4) (CDec (var 5) (CReturn (lit' 1)))) == vars [4, 5]) "reference-count operands are free"
    assert (free (CLet (param 4) (LValArg (AVar (var 0))) (CInc (var 4) (CReturn (lit' 1)))) == vars [0]) "a bound reference-count operand is not free"
    testReferenceCountConversion

    testLifting prelude
    testRecursiveGroups prelude
    testClosedLint prelude
    testThreeStage prelude

declaration :: String -> [Param] -> Code -> FunDecl
declaration name params body = FunDecl (Identifier (Text.pack name)) params RBoxed body False Small 0

moduleOf :: [FunDecl] -> CModule
moduleOf declarations = CModule Map.empty (Map.fromList [(funName d, d) | d <- declarations])

ident :: String -> Identifier
ident = Identifier . Text.pack

add :: Int -> Int -> Int -> Code -> Code
add result left right = CLet (param result) (LValPrim (LPrimPure IntAdd) [AVar (var left), AVar (var right)])

countClosures :: CModule -> Int
countClosures cmodule = sum [codeClosures (funBody d) | d <- Map.elems (cmoduleDeclarations cmodule)]
  where
    codeClosures code = case code of
        CLet _ value rest -> valueClosures value + codeClosures rest
        CLetRec bindings rest -> sum (map (valueClosures . snd) bindings) + codeClosures rest
        CJoin _ _ rhs body -> codeClosures rhs + codeClosures body
        CCase _ alternatives -> sum (map altClosures alternatives)
        _ -> 0
    valueClosures value = case value of
        LValClosure _ body -> 1 + codeClosures body
        _ -> 0
    altClosures alternative = case alternative of
        AltCtor _ _ body -> codeClosures body
        AltLit _ body -> codeClosures body
        AltDefault body -> codeClosures body

testLifting :: Context -> IO ()
testLifting prelude = do
    let adder name =
            declaration name [param 0, param 1]
                ( CLet (param 2)
                    (LValClosure [param 3] (add 4 0 3 (add 5 4 1 (CReturn (AVar (var 5))))))
                    (CLet (param 6) (LValApp (var 2) [ALit (LitInt 10)]) (CReturn (AVar (var 6))))
                )
        capturing =
            declaration "f" [param 0, param 1]
                ( CLet (param 2)
                    (LValClosure [param 3] (add 4 0 3 (add 5 4 1 (CReturn (AVar (var 5))))))
                    (CReturn (AVar (var 2)))
                )
        decl cmodule name = Map.lookup (ident name) (cmoduleDeclarations cmodule)
        lifted cmodule = either (const Nothing) Just (liftNonRecursiveClosures cmodule)

    assert
        ( case lifted (moduleOf [capturing]) of
            Just converted ->
                (fmap funBody (decl converted "f") == Just (CLet (param 2) (LValPap (ident "f_lam_0") [AVar (var 0), AVar (var 1)]) (CReturn (AVar (var 2)))))
                    && (fmap funParams (decl converted "f_lam_0") == Just [param 0, param 1, param 3])
                    && not (maybe True funIsGlobal (decl converted "f_lam_0"))
            Nothing -> False
        )
        "a closure capturing two variables lifts with sorted captures before its parameters"

    let adderModule = moduleOf [adder "g"]
    assert
        ( case lifted adderModule of
            Just converted ->
                evalLCNF adderModule (ident "g") [CValLit (LitInt 1), CValLit (LitInt 2)] == Right (CValLit (LitInt 13))
                    && evalLCNF converted (ident "g") [CValLit (LitInt 1), CValLit (LitInt 2)] == Right (CValLit (LitInt 13))
            Nothing -> False
        )
        "a captured adder evaluates identically before and after lifting"

    let nested =
            declaration "n" [param 0]
                ( CLet (param 1)
                    ( LValClosure [param 2]
                        ( CLet (param 3)
                            (LValClosure [param 4] (add 5 0 2 (add 6 5 4 (CReturn (AVar (var 6))))))
                            (CReturn (AVar (var 3)))
                        )
                    )
                    ( CLet (param 7) (LValApp (var 1) [ALit (LitInt 5)])
                        (CLet (param 8) (LValApp (var 7) [ALit (LitInt 7)]) (CReturn (AVar (var 8))))
                    )
                )
        nestedModule = moduleOf [nested]
    assert
        ( case lifted nestedModule of
            Just converted ->
                fmap funParams (decl converted "n_lam_0") == Just [param 0, param 2, param 4]
                    && fmap funParams (decl converted "n_lam_1") == Just [param 0, param 2]
                    && lintLCNF converted == Right ()
                    && evalLCNF nestedModule (ident "n") [CValLit (LitInt 1)] == Right (CValLit (LitInt 13))
                    && evalLCNF converted (ident "n") [CValLit (LitInt 1)] == Right (CValLit (LitInt 13))
            Nothing -> False
        )
        "a nested closure lifts the inner one first and both lint and evaluate"

    let siblings =
            declaration "s" [param 0]
                ( CLet (param 1) (LValClosure [param 2] (CReturn (AVar (var 0))))
                    (CLet (param 3) (LValClosure [param 4] (CReturn (AVar (var 0)))) (CReturn (AVar (var 3))))
                )
    assert
        ( case lifted (moduleOf [siblings]) of
            Just converted ->
                case fmap funBody (decl converted "s") of
                    Just (CLet _ (LValPap first _) (CLet _ (LValPap second _) _)) -> first == ident "s_lam_0" && second == ident "s_lam_1"
                    _ -> False
            Nothing -> False
        )
        "sibling closures get distinct deterministic names"

    assert
        ( case lifted (moduleOf [capturing, declaration "f_lam_0" [param 0] (CReturn (AVar (var 0)))]) of
            Just converted -> Map.member (ident "f_lam_1") (cmoduleDeclarations converted) && fmap funParams (decl converted "f_lam_0") == Just [param 0]
            Nothing -> False
        )
        "an existing name is skipped"

    assert
        ( case lifted (moduleOf [declaration "f" [param 0] (CLet (param 1) (LValClosure [param 2] (CReturn (AVar (var 2)))) (CReturn (AVar (var 1))))]) of
            Just converted -> case fmap funBody (decl converted "f") of
                Just (CLet _ (LValPap name []) _) -> name == ident "f_lam_0"
                _ -> False
            Nothing -> False
        )
        "a closure without captures becomes a partial application with no arguments"

    let recursive =
            declaration "f" [param 0]
                ( CLetRec
                    [(param 1, LValClosure [param 2] (CLet (param 3) (LValClosure [param 4] (CReturn (AVar (var 2)))) (CReturn (AVar (var 3)))))]
                    (CReturn (AVar (var 1)))
                )
    assert
        ( case lifted (moduleOf [recursive]) of
            Just converted -> case fmap funBody (decl converted "f") of
                Just (CLetRec [(_, LValClosure [_] (CLet _ (LValPap name [AVar captured]) _))] _) ->
                    name == ident "f_lam_0" && captured == var 2 && fmap funParams (decl converted "f_lam_0") == Just [param 2, param 4]
                _ -> False
            Nothing -> False
        )
        "an immediate letrec closure stays while its nested closure is lifted"
    assert
        ( case liftNonRecursiveClosures (moduleOf [declaration "f" [] (CReturn (AVar (var 9)))]) of
            Left (ClosureInputInvalid (_ : _)) -> True
            _ -> False
        )
        "invalid input is rejected"

    lirModule <- either (\errors -> fail ("prelude erase failed: " ++ show errors)) pure (eraseContext prelude)
    preludeModule <- either (\failure -> fail ("prelude lowering failed: " ++ show failure)) pure (lowerLIR lirModule)
    assert
        ( case liftNonRecursiveClosures preludeModule of
            Right converted ->
                lintLCNF converted == Right ()
                    && countClosures converted < countClosures preludeModule
                    && and
                        [ Map.lookup name (cmoduleDeclarations converted) == Just original
                        | (name, original) <- Map.toList (cmoduleDeclarations preludeModule)
                        , countClosures (moduleOf [original]) == 0
                        ]
            Left _ -> False
        )
        "the prelude converts, lints, and loses closures"

sub :: Int -> Int -> Code -> Code
sub result left = CLet (param result) (LValPrim (LPrimPure IntSub) [AVar (var left), ALit (LitInt 1)])

litArg :: Integer -> Arg
litArg = ALit . LitInt

testRecursiveGroups :: Context -> IO ()
testRecursiveGroups prelude = do
    let decl cmodule name = Map.lookup (ident name) (cmoduleDeclarations cmodule)
        converted cmodule = either (const Nothing) Just (closureConvert cmodule)
        ground n = CValLit (LitInt n)
        agree cmodule name arguments = case converted cmodule of
            Just after ->
                let before = evalLCNF cmodule (ident name) arguments
                 in before == evalLCNF after (ident name) arguments && countClosures after == 0 && lintLCNF after == Right ()
                        && either (const False) (const True) before
            Nothing -> False
        sumTo =
            declaration "sumTo" [param 0]
                ( CLetRec
                    [ ( param 1
                      , LValClosure [param 2]
                            ( CCase (var 2)
                                [ AltLit (LitInt 0) (CReturn (litArg 0))
                                , AltDefault (sub 3 2 (CLet (param 4) (LValApp (var 1) [AVar (var 3)]) (add 5 2 4 (CReturn (AVar (var 5))))))
                                ]
                            )
                      )
                    ]
                    (CLet (param 6) (LValApp (var 1) [AVar (var 0)]) (CReturn (AVar (var 6))))
                )
        parity =
            declaration "parity" [param 0]
                ( CLetRec
                    [ ( param 1
                      , LValClosure [param 2]
                            ( CCase (var 2)
                                [ AltLit (LitInt 0) (CReturn (litArg 1))
                                , AltDefault (sub 3 2 (CLet (param 4) (LValApp (var 5) [AVar (var 3)]) (CReturn (AVar (var 4)))))
                                ]
                            )
                      )
                    , ( param 5
                      , LValClosure [param 6]
                            ( CCase (var 6)
                                [ AltLit (LitInt 0) (CReturn (litArg 0))
                                , AltDefault (sub 7 6 (CLet (param 8) (LValApp (var 1) [AVar (var 7)]) (CReturn (AVar (var 8)))))
                                ]
                            )
                      )
                    ]
                    (CLet (param 9) (LValApp (var 1) [AVar (var 0)]) (CReturn (AVar (var 9))))
                )
        escaping =
            [ declaration "mk" [param 0]
                ( CLetRec
                    [ ( param 1
                      , LValClosure [param 2]
                            ( CCase (var 2)
                                [ AltLit (LitInt 0) (CReturn (AVar (var 0)))
                                , AltDefault (sub 3 2 (CLet (param 4) (LValApp (var 1) [AVar (var 3)]) (CReturn (AVar (var 4)))))
                                ]
                            )
                      )
                    ]
                    (CReturn (AVar (var 1)))
                )
            , declaration "use" [param 5]
                ( CLet (param 6) (LValDirect (ident "mk") [AVar (var 5)])
                    (CLet (param 7) (LValApp (var 6) [litArg 3]) (CReturn (AVar (var 7))))
                )
            ]
        passing =
            [ declaration "apply" [param 0, param 1] (CLet (param 2) (LValApp (var 0) [AVar (var 1)]) (CReturn (AVar (var 2))))
            , declaration "top" [param 3]
                ( CLetRec
                    [ ( param 4
                      , LValClosure [param 5]
                            ( CCase (var 5)
                                [ AltLit (LitInt 0) (CReturn (litArg 42))
                                , AltDefault (sub 6 5 (CLet (param 7) (LValApp (var 4) [AVar (var 6)]) (CReturn (AVar (var 7)))))
                                ]
                            )
                      )
                    ]
                    (CLet (param 8) (LValDirect (ident "apply") [AVar (var 4), AVar (var 3)]) (CReturn (AVar (var 8))))
                )
            ]

    assert (all (\n -> agree (moduleOf [sumTo]) "sumTo" [ground n]) [0, 1, 3, 5]) "a self-recursive local closure evaluates identically after conversion"
    assert
        ( case converted (moduleOf [sumTo]) of
            Just after -> fmap funParams (decl after "sumTo_lam_0") == Just [param 2] && evalLCNF after (ident "sumTo") [ground 5] == Right (ground 15)
            Nothing -> False
        )
        "the lifted self-recursive function keeps its parameters and computes the sum"
    assert (all (\n -> agree (moduleOf [parity]) "parity" [ground n]) [0 .. 6]) "mutually recursive local closures evaluate identically"
    assert (agree (moduleOf escaping) "use" [ground 9]) "a recursive function returned first-class still works"
    assert (agree (moduleOf passing) "top" [ground 3]) "a recursive function passed as an argument still works"

    let shared =
            declaration "h" [param 0, param 9]
                ( CLetRec
                    [ (param 1, LValClosure [param 2] (add 3 9 2 (CLet (param 4) (LValApp (var 5) [AVar (var 3)]) (CReturn (AVar (var 4))))))
                    , (param 5, LValClosure [param 6] (add 7 0 6 (CReturn (AVar (var 7)))))
                    ]
                    (CReturn (AVar (var 1)))
                )
    assert
        ( case converted (moduleOf [shared]) of
            Just after ->
                fmap funParams (decl after "h_lam_0") == Just [param 0, param 9, param 2]
                    && fmap funParams (decl after "h_lam_1") == Just [param 0, param 9, param 6]
                    && all (maybe False prefixOk . fmap funBody . decl after) ["h_lam_0", "h_lam_1"]
                    && (case fmap funBody (decl after "h") of
                            Just (CLet binder1 (LValPap first _) (CLet binder2 (LValPap second _) (CReturn _))) ->
                                binder1 == param 1 && binder2 == param 5 && first == ident "h_lam_0" && second == ident "h_lam_1"
                            _ -> False)
            Nothing -> False
        )
        "group members share one sorted capture list and rebuild every sibling"
    assert
        ( case converted (moduleOf [declaration "a" [param 0] (CLetRec [(param 1, LValArg (AGlobal (ident "a")))] (CReturn (AVar (var 1))))]) of
            Just after -> fmap funBody (decl after "a") == Just (CLet (param 1) (LValArg (AGlobal (ident "a"))) (CReturn (AVar (var 1))))
            Nothing -> False
        )
        "an alias-only group becomes sequential lets"
    let mixed =
            declaration "m" [param 0]
                ( CLetRec
                    [(param 1, LValClosure [param 2] (CReturn (AVar (var 2)))), (param 3, LValArg (AGlobal (ident "m")))]
                    (CReturn (AVar (var 1)))
                )
    assert
        ( case converted (moduleOf [mixed]) of
            Just after -> case fmap funBody (decl after "m") of
                Just (CLet _ (LValPap name []) (CLet _ (LValArg (AGlobal _)) _)) -> name == ident "m_lam_0" && countClosures after == 0
                _ -> False
            Nothing -> False
        )
        "a mixed closure and alias group is supported"
    assert
        ( case closureConvert (moduleOf [declaration "bad" [param 0] (CLetRec [(param 1, LValArg AErased)] (CReturn (AVar (var 1))))]) of
            Left (ClosureInputInvalid (_ : _)) -> True
            _ -> False
        )
        "a malformed recursive group is rejected by validation"
    assert
        ( case converted (moduleOf [sumTo, declaration "sumTo_lam_0" [param 0] (CReturn (AVar (var 0)))]) of
            Just after -> Map.member (ident "sumTo_lam_1") (cmoduleDeclarations after) && fmap funParams (decl after "sumTo_lam_0") == Just [param 0]
            Nothing -> False
        )
        "recursive group names skip taken names"
    let nestedInGroup =
            declaration "q" [param 0]
                ( CLetRec
                    [(param 1, LValClosure [param 2] (CLet (param 3) (LValClosure [param 4] (CReturn (AVar (var 2)))) (CReturn (AVar (var 3)))))]
                    (CReturn (AVar (var 1)))
                )
    assert
        ( case converted (moduleOf [nestedInGroup]) of
            Just after -> Map.member (ident "q_lam_0") (cmoduleDeclarations after) && Map.member (ident "q_lam_1") (cmoduleDeclarations after) && countClosures after == 0
            Nothing -> False
        )
        "closures nested in a recursive group are lifted deterministically"

    lirModule <- either (\errors -> fail ("prelude erase failed: " ++ show errors)) pure (eraseContext prelude)
    preludeModule <- either (\failure -> fail ("prelude lowering failed: " ++ show failure)) pure (lowerLIR lirModule)
    let step = CValClosure [param 100, param 101] (add 102 100 101 (CReturn (AVar (var 102)))) Lazy.empty
        foldProbe cmodule n = evalLCNF cmodule (ident "primIntFold") [ground n, ground 0, step]
    assert (countClosures preludeModule == 163) ("the prelude has 163 closures before conversion, found " ++ show (countClosures preludeModule))
    case closureConvert preludeModule of
        Left failure -> assert False ("the prelude converts: " ++ show failure)
        Right after -> do
            assert (countClosures after == 0 && lintLCNF after == Right ()) "the converted prelude has no closures and lints"
            assert
                ( all (\n -> foldProbe preludeModule n == foldProbe after n && foldProbe after n == Right (ground (n * (n - 1) `div` 2))) [0, 1, 5, 20]
                )
                "IntFold agrees before and after conversion"
            assert (Map.size (cmoduleDeclarations after) > Map.size (cmoduleDeclarations preludeModule)) "conversion adds lifted declarations"
  where
    prefixOk body = case body of
        CLet (Param (VarId 1) _ _) (LValPap _ _) (CLet (Param (VarId 5) _ _) (LValPap _ _) _) -> True
        _ -> False

testClosedLint :: Context -> IO ()
testClosedLint _ = do
    let nestedClosures =
            declaration "k" [param 0]
                ( CLet (param 1) (LValClosure [param 2] (CLet (param 3) (LValClosure [param 4] (CReturn (AVar (var 2)))) (CReturn (AVar (var 3)))))
                    ( CLetRec [(param 5, LValClosure [param 6] (CReturn (AVar (var 6))))] (CReturn (AVar (var 1)))
                    )
                )
        other = declaration "j" [param 0] (CReturn (AVar (var 0)))
        cmodule = moduleOf [nestedClosures, other]
    assert (lintLCNF cmodule == Right ()) "ordinary linting accepts a module with closures"
    assert
        ( lintClosedLCNF cmodule == Left (replicate 3 (LCNFUnliftedClosure (ident "k")))
        )
        "closed linting reports every remaining closure"
    assert
        ( lintClosedLCNF (moduleOf [other]) == Right ()
        )
        "closed linting accepts a module without closures"
    assert
        ( case closureConvert cmodule of
            Right converted -> lintClosedLCNF converted == Right ()
            Left _ -> False
        )
        "a converted module is closed"
    assert
        ( case lintClosedLCNF (moduleOf [declaration "bad" [param 0] (CReturn (AVar (var 9)))]) of
            Left errors -> any isUnbound errors
            Right () -> False
        )
        "closed linting still reports structural errors"
    assert
        ( lintClosedLCNF (moduleOf [declaration "r" [param 0] (CLetRec [(param 1, LValArg (AGlobal (ident "r")))] (CReturn (AVar (var 1))))]) == Right ()
        )
        "a letrec without closures is allowed"
  where
    isUnbound error' = case error' of
        LCNFUnboundVar _ _ -> True
        _ -> False

-- | The permanent LIR / LCNF / closed-LCNF gate over the shared probes.
testThreeStage :: Context -> IO ()
testThreeStage prelude = do
    context <- defineOrDie prelude probeSource
    lirModule <- either (\errors -> fail ("probe erase failed: " ++ show errors)) pure (eraseContext context)
    lowered <- either (\failure -> fail ("probe lowering failed: " ++ show failure)) pure (lowerLIR lirModule)
    closed <- either (\failure -> fail ("probe closure conversion failed: " ++ show failure)) pure (closureConvert lowered)
    let observe name = case E.evalModule lirModule name of
            Right value | Just expected <- toCValue value -> Just (name, expected, evalLCNF lowered name [], evalLCNF closed name [])
            _ -> Nothing
        observations = [o | Just o <- map observe probeNames]
        mismatches = [(name, expected, before, after) | (name, expected, before, after) <- observations, before /= Right expected || after /= Right expected]
    assert (length observations == length probeNames) ("every probe is comparable: " ++ show (length observations) ++ " of " ++ show (length probeNames))
    assert (length probeNames == 26) "there are twenty-six probes"
    assert (null mismatches) ("LIR, LCNF and closed LCNF agree: " ++ show mismatches)
    assert (countClosures closed == 0 && lintClosedLCNF closed == Right ()) "the converted probe module is closed"

lit' :: Integer -> Arg
lit' = ALit . LitInt

testReferenceCountConversion :: IO ()
testReferenceCountConversion = do
    let counted =
            declaration "counted" [param 0]
                ( CLet (param 1) (LValClosure [param 2] (CInc (var 0) (CDec (var 0) (CReturn (AVar (var 2))))))
                    (CLet (param 3) (LValApp (var 1) [lit' 5]) (CInc (var 3) (CDec (var 3) (CReturn (AVar (var 3))))))
                )
        plain = declaration "plain" [param 0] (CInc (var 0) (CDec (var 0) (CReturn (AVar (var 0)))))
        cmodule = moduleOf [counted, plain]
    assert
        ( case closureConvert cmodule of
            Right converted ->
                lintClosedLCNF converted == Right ()
                    && fmap funParams (Map.lookup (ident "counted_lam_0") (cmoduleDeclarations converted)) == Just [param 0, param 2]
                    && evalLCNF cmodule (ident "counted") [CValLit (LitInt 9)] == Right (CValLit (LitInt 5))
                    && evalLCNF converted (ident "counted") [CValLit (LitInt 9)] == Right (CValLit (LitInt 5))
            Left _ -> False
        )
        "closure conversion captures a reference-count operand and evaluation ignores the counts"
    assert (evalLCNF cmodule (ident "plain") [CValLit (LitInt 3)] == Right (CValLit (LitInt 3))) "balanced inc and dec leave the result unchanged"
