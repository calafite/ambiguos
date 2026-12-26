{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-07
-- modified: 2026-12-25

module CompilerLCNFTests (testCompilerLCNF) where

import AST (Identifier (..), Literal (..), PrimOp (..))
import Compiler.LCNF
import Compiler.LCNF.Eval (CValue (..), LCNFEvalError (LCNFPrimitiveFailure), evalLCNF)
import Compiler.LCNF.Lint (LCNFLintError (..), lintLCNF)
import Compiler.LCNF.Pretty (renderCModule)
import Compiler.LCNF.Simplify (simplifyLCNF)
import Compiler.LIR (LPrimOp (..))
import Compiler.LIR.Eval (EvalError (..))
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import GHC.Float (castWord64ToDouble)
import Support (assert, floatLiteral)

var :: Int -> VarId
var = VarId

param :: Int -> Param
param n = Param (var n) RBoxed False

zeroTag, succTag :: CtorTag
zeroTag = CtorTag 0 (Identifier "Zero") 0 False
succTag = CtorTag 1 (Identifier "Succ") 1 False

int :: Integer -> Arg
int = ALit . LitInt

declaration :: Identifier -> [Param] -> Rep -> Code -> FunDecl
declaration name params rep body = FunDecl name params rep body False Small 0

moduleOf :: [FunDecl] -> CModule
moduleOf declarations =
    CModule
        { cmoduleConstructors = Map.fromList [(ctorName t, t) | t <- [zeroTag, succTag]]
        , cmoduleDeclarations = Map.fromList [(funName d, d) | d <- declarations]
        }

lintBody :: [Param] -> Code -> Either [LCNFLintError] ()
lintBody params body = lintLCNF (moduleOf [declaration (Identifier "f") params RBoxed body])

rejects :: [Param] -> Code -> [LCNFLintError] -> Bool
rejects params body expected = lintBody params body == Left expected

testCompilerLCNF :: IO ()
testCompilerLCNF = do
    testRender
    testReferenceCounts
    testDictionaryArityLint
    let f = Identifier "f"
        x0 = param 0

    assert
        ( lintBody
            [x0]
            ( CLet
                (param 1)
                (LValPrim (LPrimPure IntAdd) [AVar (var 0), int 1])
                ( CLet
                    (param 2)
                    (LValCtor succTag [AVar (var 1)])
                    ( CCase
                        (var 2)
                        [AltCtor succTag [var 3] (CReturn (AVar (var 3))), AltDefault CUnreachable]
                    )
                )
            )
            == Right ()
        )
        "a straight-line function with a case lints"
    assert
        ( lintBody
            [x0]
            ( CLet
                (param 1)
                (LValClosure [param 2] (CLet (param 3) (LValPrim (LPrimPure IntAdd) [AVar (var 0), AVar (var 2)]) (CReturn (AVar (var 3)))))
                (CReturn (AVar (var 1)))
            )
            == Right ()
        )
        "a closure may capture an outer variable"
    assert
        ( lintBody
            [x0]
            ( CLetRec
                [(param 1, LValClosure [param 2] (CLet (param 3) (LValApp (var 1) [AVar (var 2)]) (CReturn (AVar (var 3)))))]
                (CReturn (AVar (var 1)))
            )
            == Right ()
        )
        "a recursive local closure lints"
    assert
        ( lintBody
            [x0]
            ( CJoin
                (JoinId 0)
                [param 1]
                (CReturn (AVar (var 1)))
                ( CCase
                    (var 0)
                    [ AltCtor zeroTag [] (CJump (JoinId 0) [int 1])
                    , AltCtor succTag [var 2] (CJump (JoinId 0) [AVar (var 2)])
                    ]
                )
            )
            == Right ()
        )
        "jumps from case branches to a join lint"

    assert
        ( rejects
            [x0]
            ( CCase
                (var 0)
                [ AltCtor zeroTag [] (CLet (param 1) (LValArg (int 1)) (CReturn (AVar (var 1))))
                , AltCtor succTag [var 2] (CLet (param 1) (LValArg (int 2)) (CReturn (AVar (var 1))))
                ]
            )
            [LCNFDuplicateVar f (var 1)]
        )
        "an SSA variable is unique across disjoint branches"
    assert (rejects [x0] (CReturn (AVar (var 9))) [LCNFUnboundVar f (var 9)]) "unbound variable"
    assert
        (rejects [x0] (CLet (param 1) (LValArg (AVar (var 1))) (CReturn (AVar (var 1)))) [LCNFUnboundVar f (var 1)])
        "a let binder is not in scope in its own value"
    assert
        (rejects [x0] (CLet (param 1) (LValArg (AGlobal (Identifier "nope"))) (CReturn (AVar (var 1)))) [LCNFUnboundGlobal f (Identifier "nope")])
        "unbound global"
    assert
        (rejects [x0] (CTailCall (Identifier "Zero") []) [LCNFNotADeclaration f (Identifier "Zero")])
        "a tail call must name a declaration"
    assert
        (rejects [x0] (CLet (param 1) (LValCtor succTag []) (CReturn (AVar (var 1)))) [LCNFConstructorArity f succTag 0])
        "constructor argument count"
    assert
        (rejects [x0] (CLet (param 1) (LValCtor succTag{ctorArity = 2} [int 1, int 2]) (CReturn (AVar (var 1)))) [LCNFConstructorTagMismatch f succTag succTag{ctorArity = 2}])
        "constructor tag must match the registry"
    assert
        (rejects [x0] (CLet (param 1) (LValCtor (CtorTag 0 (Identifier "Mystery") 0 False) []) (CReturn (AVar (var 1)))) [LCNFUnknownConstructor f (CtorTag 0 (Identifier "Mystery") 0 False)])
        "unknown constructor"
    assert
        (rejects [x0] (CCase (var 0) [AltCtor succTag [] CUnreachable]) [LCNFAltBinderCount f succTag 0])
        "alternative binder count"
    assert
        (rejects [x0] (CLet (param 1) (LValPrim (LPrimPure IntFold) []) (CReturn (AVar (var 1)))) [LCNFInvalidPrimitive f (LPrimPure IntFold)])
        "a structural primitive is invalid"
    assert
        (rejects [x0] (CLet (param 1) (LValPrim (LPrimPure IntAdd) [int 1]) (CReturn (AVar (var 1)))) [LCNFPrimitiveArity f (LPrimPure IntAdd) 2 1])
        "primitive arity"
    assert
        (lintBody [x0] (CLet (param 1) (LValPrim (LPrimIO IOGetLine) [AErased]) (CReturn (AVar (var 1)))) == Right ())
        "a correctly classified IO primitive lints"
    assert
        (rejects [x0] (CCase (var 0) [AltCtor zeroTag [] CUnreachable, AltCtor zeroTag [] CUnreachable]) [LCNFDuplicateConstructorAlt f zeroTag])
        "duplicate constructor alternatives"
    assert
        (rejects [x0] (CCase (var 0) [AltLit (LitInt 1) CUnreachable, AltLit (LitInt 1) CUnreachable]) [LCNFDuplicateLiteralAlt f (LitInt 1)])
        "duplicate literal alternatives"
    let nan = floatLiteral (castWord64ToDouble 0x7FF8000000000000)
        floatCase literals = lintBody [x0] (CCase (var 0) ([AltLit literal CUnreachable | literal <- literals] ++ [AltDefault CUnreachable]))
    assert (floatCase [nan] == Right () && floatCase [nan, nan] == Right ()) "NaN alternatives never overlap"
    assert (floatCase [floatLiteral 0.0, floatLiteral (-0.0)] == Right ()) "signed-zero patterns do not overlap"
    assert (floatCase [floatLiteral 1.5, floatLiteral 2.5] == Right ()) "distinct floats do not overlap"
    assert
        (rejects [x0] (CCase (var 0) [AltLit (LitInt 1) CUnreachable, AltLit (LitInt 1) CUnreachable, AltLit (LitInt 1) CUnreachable]) [LCNFDuplicateLiteralAlt f (LitInt 1), LCNFDuplicateLiteralAlt f (LitInt 1)])
        "each later repeat is reported"
    assert
        (rejects [x0] (CCase (var 0) [AltDefault CUnreachable, AltLit (LitInt 1) CUnreachable]) [LCNFDefaultNotLast f])
        "the default must be last"
    assert
        (rejects [x0] (CCase (var 0) [AltDefault CUnreachable, AltDefault CUnreachable]) [LCNFMultipleDefaults f])
        "at most one default"
    assert
        ( rejects
            [x0]
            ( CJoin
                (JoinId 0)
                []
                CUnreachable
                (CLet (param 1) (LValClosure [] (CJump (JoinId 0) [])) (CReturn (AVar (var 1))))
            )
            [LCNFUnboundJoin f (JoinId 0)]
        )
        "a closure is a join-scope barrier"
    assert
        ( lintBody
            [x0]
            ( CLet
                (param 1)
                (LValClosure [] (CJoin (JoinId 5) [] (CReturn (int 1)) (CJump (JoinId 5) [])))
                (CReturn (AVar (var 1)))
            )
            == Right ()
        )
        "joins local to a closure still work"
    assert
        (rejects [x0] (CJoin (JoinId 0) [param 1] (CReturn (AVar (var 1))) (CJump (JoinId 0) [])) [LCNFJumpArity f (JoinId 0) 1 0])
        "jump arity"
    assert
        ( rejects
            [x0]
            (CJoin (JoinId 0) [] CUnreachable (CJoin (JoinId 0) [] CUnreachable CUnreachable))
            [LCNFDuplicateJoin f (JoinId 0)]
        )
        "join identifiers are unique"
    assert (rejects [x0] (CJump (JoinId 3) []) [LCNFUnboundJoin f (JoinId 3)]) "unbound join"
    assert
        ( lintLCNF (moduleOf [declaration (Identifier "f") [Param (var 0) RI64 False] RBoxed CUnreachable])
            == Left [LCNFUnsupportedRepresentation f RI64]
        )
        "unboxed parameters are unsupported for now"
    assert
        (lintLCNF (moduleOf [declaration (Identifier "f") [x0] RF64 CUnreachable]) == Left [LCNFUnsupportedRepresentation f RF64])
        "an unboxed return is unsupported for now"
    assert
        (lintBody [x0] (CLet (param 1) (LValArg AErased) (CReturn (AVar (var 1)))) == Right ())
        "the erased sentinel is a boxed M2 value"
    assert
        (lintLCNF (moduleOf [declaration (Identifier "f") [x0] RBoxed (CReturn AErased)]) == Right ())
        "a mixed dependent result may return the boxed erased sentinel"
    assert
        (lintLCNF (moduleOf [declaration (Identifier "f") [x0] RErased (CReturn AErased)]) == Right ())
        "an erased return lints"
    assert
        (rejects [x0] (CLetRec [(param 1, LValCtor zeroTag [])] (CReturn (AVar (var 1)))) [LCNFInvalidLetRecRhs f (var 1)])
        "a letrec value must be a closure"
    assert
        (rejects [x0] (CLet (param 1) (LValReset (var 0) 1) (CReturn (AVar (var 1)))) [LCNFPrematurePerceus f])
        "reset is premature"
    assert
        (rejects [x0] (CLet (param 1) (LValReuse (var 0) zeroTag []) (CReturn (AVar (var 1)))) [LCNFPrematurePerceus f])
        "reuse is premature"
    let bad name = declaration name [x0] RBoxed (CReturn (AVar (var 9)))
    assert
        ( lintLCNF (moduleOf [bad (Identifier "b"), bad (Identifier "a")])
            == Left [LCNFUnboundVar (Identifier "a") (var 9), LCNFUnboundVar (Identifier "b") (var 9)]
        )
        "errors follow ascending declaration order"

    testEvaluator

testEvaluator :: IO ()
testEvaluator = do
    let addOne =
            declaration
                (Identifier "addOne")
                [param 0]
                RBoxed
                (CLet (param 1) (LValPrim (LPrimPure IntAdd) [AVar (var 0), int 1]) (CReturn (AVar (var 1))))
        makeAdder =
            declaration
                (Identifier "makeAdder")
                [param 0]
                RBoxed
                ( CLet
                    (param 1)
                    (LValClosure [param 2] (CLet (param 3) (LValPrim (LPrimPure IntAdd) [AVar (var 0), AVar (var 2)]) (CReturn (AVar (var 3)))))
                    (CReturn (AVar (var 1)))
                )
        predecessor =
            declaration
                (Identifier "predecessor")
                [param 0]
                RBoxed
                ( CCase
                    (var 0)
                    [ AltCtor zeroTag [] (CReturn (AGlobal (Identifier "Zero")))
                    , AltCtor succTag [var 1] (CReturn (AVar (var 1)))
                    ]
                )
        throughJoin =
            declaration
                (Identifier "throughJoin")
                [param 0]
                RBoxed
                ( CJoin
                    (JoinId 0)
                    [param 1]
                    (CLet (param 2) (LValPrim (LPrimPure IntAdd) [AVar (var 1), int 1]) (CReturn (AVar (var 2))))
                    (CJump (JoinId 0) [AVar (var 0)])
                )
        recursiveJoin =
            declaration
                (Identifier "recursiveJoin")
                [param 0]
                RBoxed
                ( CJoin
                    (JoinId 0)
                    [param 1]
                    ( CCase
                        (var 1)
                        [ AltLit (LitInt 0) (CReturn (int 0))
                        , AltDefault
                            ( CLet
                                (param 2)
                                (LValPrim (LPrimPure IntSub) [AVar (var 1), int 1])
                                (CJump (JoinId 0) [AVar (var 2)])
                            )
                        ]
                    )
                    (CJump (JoinId 0) [AVar (var 0)])
                )
        localLoop =
            declaration
                (Identifier "localLoop")
                [param 0]
                RBoxed
                ( CLetRec
                    [
                        ( param 1
                        , LValClosure
                            [param 2]
                            ( CCase
                                (var 2)
                                [ AltCtor zeroTag [] (CReturn (AGlobal (Identifier "Zero")))
                                , AltCtor
                                    succTag
                                    [var 3]
                                    (CLet (param 4) (LValApp (var 1) [AVar (var 3)]) (CReturn (AVar (var 4))))
                                ]
                            )
                        )
                    ]
                    (CLet (param 5) (LValApp (var 1) [AVar (var 0)]) (CReturn (AVar (var 5))))
                )
        project =
            declaration
                (Identifier "project")
                [param 0]
                RBoxed
                (CLet (param 1) (LValProj 0 (var 0)) (CReturn (AVar (var 1))))
        effect =
            declaration
                (Identifier "effect")
                []
                RBoxed
                (CLet (param 0) (LValPrim (LPrimIO IOGetLine) [AErased]) (CReturn (AVar (var 0))))
        cmodule = moduleOf [addOne, makeAdder, predecessor, throughJoin, recursiveJoin, localLoop, project, effect]
        literal n = CValLit (LitInt n)
        zero = CValCon zeroTag []
        succValue value = CValCon succTag [value]

    assert (lintLCNF cmodule == Right ()) "the evaluator fixture lints"
    assert (evalLCNF cmodule (Identifier "addOne") [literal 4] == Right (literal 5)) "LCNF evaluates primitives"
    assert (evalLCNF cmodule (Identifier "makeAdder") [literal 4, literal 3] == Right (literal 7)) "LCNF evaluates captured closures and over-application"
    assert (evalLCNF cmodule (Identifier "predecessor") [succValue (succValue zero)] == Right (succValue zero)) "LCNF evaluates constructor cases"
    assert (evalLCNF cmodule (Identifier "throughJoin") [literal 4] == Right (literal 5)) "LCNF evaluates join jumps"
    assert (evalLCNF cmodule (Identifier "recursiveJoin") [literal 20] == Right (literal 0)) "LCNF evaluates recursive joins"
    assert (evalLCNF cmodule (Identifier "localLoop") [succValue (succValue zero)] == Right zero) "LCNF evaluates recursive local closures"
    assert (evalLCNF cmodule (Identifier "project") [succValue zero] == Right zero) "LCNF evaluates projections"
    assert
        (evalLCNF cmodule (Identifier "effect") [] == Left (LCNFPrimitiveFailure (UnsupportedPrimitive (LPrimIO IOGetLine))))
        "the pure LCNF evaluator rejects forced IO"
    let floatBranches = [AltLit (floatLiteral 0.0) (CReturn (int 1)), AltDefault (CReturn (int 2))]
        floatCase = declaration (Identifier "floatCase") [param 0] RBoxed (CCase (var 0) floatBranches)
        floatModule = moduleOf [floatCase]
        constantCase =
            declaration
                (Identifier "constantCase")
                []
                RBoxed
                (CLet (param 0) (LValArg (ALit (floatLiteral (-0.0)))) (CCase (var 0) floatBranches))
        constantModule = moduleOf [constantCase]
        negativeZeroValue = CValLit (floatLiteral (-0.0))
    assert (evalLCNF floatModule (Identifier "floatCase") [negativeZeroValue] == Right (CValLit (LitInt 2))) "LCNF float matching distinguishes signed zero"
    case simplifyLCNF constantModule of
        Right (simplifiedModule, _) -> do
            assert (evalLCNF simplifiedModule (Identifier "constantCase") [] == Right (CValLit (LitInt 2))) "LCNF simplification preserves signed-zero matching"
            assert (maybe False ((== CReturn (int 2)) . funBody) (Map.lookup (Identifier "constantCase") (cmoduleDeclarations simplifiedModule))) "LCNF simplification reduces an unmatched negative zero to the default"
        Left _ -> assert False "a literal float case simplifies"

testRender :: IO ()
testRender = do
    let body =
            CLet
                (param 1)
                (LValClosure [param 2] (CLet (param 3) (LValPrim (LPrimPure IntAdd) [AVar (var 0), AVar (var 2)]) (CReturn (AVar (var 3)))))
                ( CLetRec
                    [(param 4, LValClosure [param 5] (CLet (param 6) (LValApp (var 4) [AVar (var 5)]) (CReturn (AVar (var 6)))))]
                    ( CJoin
                        (JoinId 0)
                        [param 7]
                        (CReturn (AVar (var 7)))
                        ( CCase
                            (var 0)
                            [ AltCtor succTag [var 8] (CJump (JoinId 0) [AVar (var 8)])
                            , AltLit (LitInt 0) (CTailCall (Identifier "g") [AErased, ALit (LitString "s")])
                            , AltDefault CUnreachable
                            ]
                        )
                    )
                )
        cmodule = moduleOf [declaration (Identifier "second") [x0Param] RBoxed CUnreachable, declaration (Identifier "first") [x0Param] RBoxed body]
        x0Param = param 0
        rendered = renderCModule cmodule
        position fragment = Text.length (fst (Text.breakOn fragment rendered))
    assert (position "fun first" < position "fun second") "declarations render in ascending order"
    assert (renderCModule cmodule == rendered) "rendering is deterministic"
    mapM_
        (\fragment -> assert (fragment `Text.isInfixOf` rendered) ("rendering contains " ++ Text.unpack fragment))
        [ "fun first(%0:boxed) -> boxed"
        , "let %1:boxed = closure (%2:boxed) {"
        , "prim IntAdd(%0, %2)"
        , "letrec %4:boxed = closure"
        , "join j0(%7:boxed) = {"
        , "case %0 of"
        , "Succ#1/1 %8 ->"
        , "jump j0(%8)"
        , "tailcall @g(erased, \"s\")"
        , "_ ->"
        , "unreachable"
        , "con Succ tag=1 arity=1 enum=false"
        ]
    assert (not (any (`Text.isInfixOf` rendered) ["fromList", "VarId", "Param {", "CtorTag {"])) "rendering has no derived Show noise"

testReferenceCounts :: IO ()
testReferenceCounts = do
    let f = Identifier "f"
        x0 = param 0
        balanced = CInc (var 0) (CLet (param 1) (LValCtor succTag [AVar (var 0)]) (CDec (var 0) (CReturn (AVar (var 1)))))
    assert (lintBody [x0] balanced == Right ()) "bound reference-count operations lint"
    assert (rejects [x0] (CInc (var 9) (CReturn (AVar (var 0)))) [LCNFUnboundVar f (var 9)]) "an unbound inc operand is rejected"
    assert (rejects [x0] (CDec (var 9) (CReturn (AVar (var 0)))) [LCNFUnboundVar f (var 9)]) "an unbound dec operand is rejected"
    assert (rejects [x0] (CInc (var 1) (CLet (param 1) (LValArg (AVar (var 0))) (CReturn (AVar (var 1))))) [LCNFUnboundVar f (var 1)]) "an inc cannot see a later binder"
    let rendered = renderCModule (moduleOf [declaration f [x0] RBoxed balanced])
        position fragment = Text.length (fst (Text.breakOn fragment rendered))
    assert ("inc %0" `Text.isInfixOf` rendered && "dec %0" `Text.isInfixOf` rendered) "reference counts render"
    assert (position "inc %0" < position "ctor Succ" && position "ctor Succ" < position "dec %0") "reference counts keep their order"

testDictionaryArityLint :: IO ()
testDictionaryArityLint = do
    let f = Identifier "f"
        withArity count = (declaration f [Param (VarId 0) RBoxed False] RBoxed (CReturn (AVar (VarId 0)))){funDictArity = count}
        lintArity count = lintLCNF (moduleOf [withArity count])
    assert (lintArity 0 == Right () && lintArity 1 == Right ()) "a dictionary arity within the parameters lints"
    assert (lintArity (-1) == Left [LCNFInvalidDictionaryArity f (-1) 1]) "a negative dictionary arity is rejected"
    assert (lintArity 2 == Left [LCNFInvalidDictionaryArity f 2 1]) "a dictionary arity beyond the parameters is rejected"
