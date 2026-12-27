{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-08
-- modified: 2026-12-27

module CompilerSimplifyTests (testCompilerSimplify) where

import AST (Identifier (..), Literal (..), PrimOp (..))
import Compiler.LCNF
import Compiler.LCNF.Eval (CValue (..), evalLCNF)
import Compiler.LCNF.Lint (LCNFLintError (..), lintClosedLCNF)
import Compiler.LCNF.Simplify (SimplifyError (..), SimplifyStats (..), isTotalNonTrapping, simplifyLCNF)
import Compiler.LCNF.Specialize (SpecializeStats (..), specializeDictionaries)
import Compiler.LIR (LPrimOp (..))
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import Support (assert, floatLiteral)

-- | creates one local variable id from its numeric index.
var :: Int -> VarId
var = VarId

-- | creates a boxed parameter with one local variable id.
param :: Int -> Param
param n = Param (var n) RBoxed False

-- | refers to one local variable by its numeric index.
local :: Int -> Arg
local = AVar . var

-- | wraps an integer as a literal argument.
lit :: Integer -> Arg
lit = ALit . LitInt

-- | creates one identifier from its source text.
ident :: String -> Identifier
ident = Identifier . Text.pack

-- | the constructor tags used by the synthetic test module.
falseTag, trueTag, pairTag, emptyTag, consTag :: CtorTag
falseTag = CtorTag 0 (Identifier "False") 0 True
trueTag = CtorTag 1 (Identifier "True") 0 True
pairTag = CtorTag 0 (Identifier "Pair") 2 False
emptyTag = CtorTag 0 (Identifier "[]") 0 True
consTag = CtorTag 1 (Identifier ":") 2 False

-- | constructs a function declaration with the supplied body and parameters.
declaration :: String -> [Param] -> Code -> FunDecl
declaration name params body = FunDecl (ident name) params RBoxed body False Small 0

-- | builds a module containing the supplied declarations and test constructors.
moduleOf :: [FunDecl] -> CModule
moduleOf declarations =
    CModule
        { cmoduleConstructors = Map.fromList [(ctorName t, t) | t <- [falseTag, trueTag, pairTag, emptyTag, consTag]]
        , cmoduleDeclarations = Map.fromList [(funName d, d) | d <- declarations]
        }

-- | creates a pure primitive value for an lcnf binding.
prim :: PrimOp -> [Arg] -> LetVal
prim op = LValPrim (LPrimPure op)

-- | returns one local value from a function body.
returning :: Int -> Code
returning = CReturn . local

-- | builds the expected simplification counters.
stats :: Int -> Int -> Int -> Int -> SimplifyStats
stats = SimplifyStats

{- | simplifies one function body with an unknown first parameter.
the result includes the simplified body and its counters.
-}
run :: Code -> Maybe (Code, SimplifyStats)
run body = do
    (after, counts) <- either (const Nothing) Just (simplifyLCNF (moduleOf [declaration "f" [param 0] body, declaration "g" [param 0, param 1] (returning 0)]))
    code <- funBody <$> Map.lookup (ident "f") (cmoduleDeclarations after)
    pure (code, counts)

{- | a known text is a list of characters when a match asks for its constructors or a field is read from it.
the simplifier compared a literal with literal branches only, so a text went to the default branch, and a
program that was compiled gave another answer than its run.
-}
testKnownText :: IO ()
testKnownText = do
    assert (chosen "" [empty, first] == Just (CReturn (lit 10))) "the empty text is the empty list"
    assert (chosen "bx" [empty, first] == Just (CReturn (ALit (LitChar 'b')))) "a text has its first character"
    assert (chosen "bx" [empty, others] == Just (CReturn (ALit (LitString (Text.pack "x"))))) "a text has the rest of its characters"
    assert (chosen "bx" [first, AltDefault (CReturn (lit 0))] == Just (CReturn (ALit (LitChar 'b')))) "a text that fits a branch does not take the default"
    assert (chosen "" [first, AltDefault (CReturn (lit 0))] == Just (CReturn (lit 0))) "a text that fits no branch takes the default"
    assert (field 0 == Just (CReturn (ALit (LitChar 'b')))) "the first field of a text is its first character"
    assert (field 1 == Just (CReturn (ALit (LitString (Text.pack "x"))))) "the second field of a text is the rest"
  where
    known text = CLet (param 1) (LValArg (ALit (LitString (Text.pack text))))
    chosen text alternatives = fst <$> run (known text (CCase (var 1) alternatives))
    field index = fst <$> run (known "bx" (CLet (param 2) (LValProj index (var 1)) (returning 2)))
    empty = AltCtor emptyTag [] (CReturn (lit 10))
    first = AltCtor consTag [var 2, var 3] (returning 2)
    others = AltCtor consTag [var 2, var 3] (returning 3)

-- | checks primitive, case, and dead-binding simplifications against their expected values.
testCompilerSimplify :: IO ()
testCompilerSimplify = do
    testKnownText
    -- constants
    assert
        (run (CLet (param 1) (prim IntAdd [lit 2, lit 3]) (CLet (param 2) (prim IntMul [local 1, lit 4]) (returning 2))) == Just (CReturn (lit 20), stats 2 0 0 2))
        "an integer chain folds transitively"
    assert
        (run (CLet (param 1) (prim IntPow [lit 10, lit 30]) (returning 1)) == Just (CReturn (lit (10 ^ (30 :: Int))), stats 1 0 0 1))
        "a result beyond the fixnum range folds"
    mapM_
        ( \(operation, arguments, expected) ->
            assert (run (CLet (param 1) (prim operation arguments) (returning 1)) == Just (CReturn (lit expected), stats 1 0 0 1)) ("total or bounded " ++ show operation ++ " folds")
        )
        [(IntDiv, [lit 7, lit 0], 0), (IntMod, [lit 7, lit 0], 7), (IntPow, [lit 2, lit (-1)], 0), (IntPow, [lit 2, lit 10], 1024), (IntDiv, [lit (-7), lit 2], -4), (IntMod, [lit (-7), lit 2], 1)]
    assert
        (run (CLet (param 1) (prim IntLt [lit 1, lit 2]) (returning 1)) == Just (CLet (param 1) (LValCtor trueTag []) (returning 1), stats 1 0 0 0))
        "a comparison folds to the Bool constructor"

    -- known constructors and cases
    assert
        ( run (CLet (param 1) (LValCtor pairTag [lit 1, lit 2]) (CLet (param 2) (LValProj 1 (var 1)) (returning 2)))
            == Just (CReturn (lit 2), stats 0 0 1 2)
        )
        "a projection of a known constructor folds"
    assert
        ( run
            ( CLet (param 1) (LValCtor pairTag [local 0, lit 5])
                (CCase (var 1) [AltCtor pairTag [var 2, var 3] (returning 3), AltDefault (CReturn (lit 9))])
            )
            == Just (CReturn (lit 5), stats 0 1 0 3)
        )
        "a constructor case binds its fields in order and reduces"
    let literalCase scrutinee =
            CLet (param 1) (LValArg (lit scrutinee)) (CCase (var 1) [AltLit (LitInt 3) (CReturn (lit 1)), AltLit (LitInt 4) (CReturn (lit 2)), AltDefault (CReturn (lit 0))])
    assert (run (literalCase 3) == Just (CReturn (lit 1), stats 0 1 0 1)) "a literal case selects its alternative"
    assert (run (literalCase 5) == Just (CReturn (lit 0), stats 0 1 0 1)) "a literal case falls to its default"
    assert
        ( run (CLet (param 1) (LValArg (lit 5)) (CCase (var 1) [AltLit (LitInt 3) (CReturn (lit 1))]))
            == Just (CUnreachable, stats 0 1 0 1)
        )
        "a literal case with no match is unreachable"

    -- dead bindings
    let dead =
            CLet (param 1) (LValArg (local 0))
                ( CLet (param 2) (LValCtor pairTag [local 0, local 0])
                    ( CLet (param 3) (LValPap (ident "g") [local 0])
                        ( CLet (param 4) (prim IntAdd [local 0, lit 1])
                            ( CLet (param 5) (LValProj 0 (var 0))
                                ( CLet (param 6) (LValDirect (ident "g") [local 0, local 0])
                                    ( CLet (param 7) (LValApp (var 0) [local 0])
                                        ( CLet (param 8) (LValPrim (LPrimIO IOGetLine) [AErased])
                                            ( CLet (param 9) (LValReset (var 0) 2)
                                                (CLet (param 10) (LValReuse (var 9) pairTag [local 0, local 0]) (CReturn (lit 0)))
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
        kept =
            CLet (param 6) (LValDirect (ident "g") [local 0, local 0])
                ( CLet (param 7) (LValApp (var 0) [local 0])
                    ( CLet (param 8) (LValPrim (LPrimIO IOGetLine) [AErased])
                        (CLet (param 9) (LValReset (var 0) 2) (CLet (param 10) (LValReuse (var 9) pairTag [local 0, local 0]) (CReturn (lit 0))))
                    )
                )
    assert (run dead == Just (kept, stats 0 0 0 5)) "pure unused bindings go and calls, effects, reset and reuse stay"
    let unusedDiv = CLet (param 1) (prim IntDiv [local 0, lit 0]) (CReturn (lit 0))
        unusedArrayGet = CLet (param 1) (prim ArrayGet [local 0, lit (-1)]) (CReturn (lit 0))
        unusedAdd = CLet (param 1) (prim IntAdd [lit 1, lit 2]) (CReturn (lit 0))
        unusedIntFold = moduleOf [declaration "f" [param 0] (CLet (param 1) (prim IntFold []) (CReturn (lit 0)))]
    assert (run unusedDiv == Just (CReturn (lit 0), stats 0 0 0 1)) "an unused total IntDiv is dropped"
    assert (run unusedArrayGet == Just (unusedArrayGet, stats 0 0 0 0)) "unused ArrayGet is not dropped"
    assert (run unusedAdd == Just (CReturn (lit 0), stats 1 0 0 1)) "unused IntAdd is folded and removed"
    assert (not (isTotalNonTrapping IntFold) && isTotalNonTrapping IntDiv && isTotalNonTrapping IntMod && not (isTotalNonTrapping ArrayGet) && isTotalNonTrapping IntAdd) "total integer division is droppable while array access is not"
    assert (simplifyLCNF unusedIntFold == Left (SimplifyInvalid [LCNFInvalidPrimitive (ident "f") (LPrimPure IntFold)])) "IntFold is rejected by lint rather than dropped"

    -- limits
    let floats = CLet (param 1) (prim FloatAdd [ALit (floatLiteral 1.5), ALit (floatLiteral 2.5)]) (returning 1)
    assert (run floats == Just (floats, stats 0 0 0 0)) "float arithmetic is not folded"
    let overPower = CLet (param 1) (prim IntPow [lit 2, lit 257]) (returning 1)
        wideBase = CLet (param 1) (prim IntPow [lit (2 ^ (100 :: Int)), lit 100]) (returning 1)
        hugeText = ALit (LitString (Text.replicate 40000 "a"))
        longAppend = CLet (param 1) (prim StringAppend [hugeText, hugeText]) (returning 1)
    mapM_ (\(name, body) -> assert (run body == Just (body, stats 0 0 0 0)) (name ++ " is left alone")) [("an exponent above 256", overPower), ("a result above 4096 bits", wideBase), ("a huge string result", longAppend)]
    assert (run (CLet (param 1) (prim IntPow [lit 2, lit 200]) (returning 1)) == Just (CReturn (lit (2 ^ (200 :: Int))), stats 1 0 0 1)) "a bounded large power folds"

    -- scoping
    let joined = CJoin (JoinId 0) [param 1] (returning 1) (CLet (param 2) (LValArg (lit 5)) (CJump (JoinId 0) [local 2]))
    assert (run joined == Just (CJoin (JoinId 0) [param 1] (returning 1) (CJump (JoinId 0) [lit 5]), stats 0 0 0 1)) "join parameters do not take known values"
    let branches =
            CCase (var 0)
                [ AltLit (LitInt 1) (CLet (param 1) (prim IntAdd [lit 1, lit 1]) (returning 1))
                , AltDefault (CLet (param 2) (prim IntAdd [lit 2, lit 2]) (returning 2))
                ]
    assert (run branches == Just (CCase (var 0) [AltLit (LitInt 1) (CReturn (lit 2)), AltDefault (CReturn (lit 4))], stats 2 0 0 2)) "every alternative is simplified"

    -- aliases resolve completely and through variable-only positions
    let chain =
            foldr
                (\n inner -> CLet (param n) (LValArg (if n == 1 then lit 5 else local (n - 1))) inner)
                (CLet (param 121) (prim IntAdd [local 120, lit 1]) (returning 121))
                [1 .. 120]
    assert (run chain == Just (CReturn (lit 6), stats 1 0 0 121)) "a long alias chain resolves in one pass"
    case run chain of
        Just (collapsed, _) -> assert (run collapsed == Just (collapsed, mempty)) "a collapsed chain is stable"
        Nothing -> assert False "the chain simplifies"
    assert
        ( run (CLet (param 1) (LValCtor pairTag [lit 1, lit 2]) (CLet (param 2) (LValArg (local 1)) (CLet (param 3) (LValProj 1 (var 2)) (returning 3))))
            == Just (CReturn (lit 2), stats 0 0 1 3)
        )
        "a projection through an alias reduces"
    assert
        ( run
            ( CLet (param 1) (LValCtor pairTag [local 0, lit 5])
                (CLet (param 2) (LValArg (local 1)) (CCase (var 2) [AltCtor pairTag [var 3, var 4] (returning 4), AltDefault (CReturn (lit 9))]))
            )
            == Just (CReturn (lit 5), stats 0 1 0 4)
        )
        "a case through an alias reduces"
    assert
        ( run (CLet (param 1) (LValArg (local 0)) (CLet (param 2) (LValApp (var 1) [lit 1]) (returning 2)))
            == Just (CLet (param 2) (LValApp (var 0) [lit 1]) (returning 2), stats 0 0 0 1)
        )
        "an application through an alias calls the underlying variable"

    -- validation, stability and meaning
    let broken = moduleOf [declaration "f" [param 0] (returning 9)]
    assert (simplifyLCNF broken == Left (SimplifyInvalid (either id (const []) (lintClosedLCNF broken)))) "malformed input maps the lint errors"
    let representative =
            moduleOf
                [ declaration "f" [param 0] (CLet (param 1) (prim IntMul [lit 6, lit 7]) (CLet (param 2) (prim IntLt [local 1, lit 50]) (CCase (var 2) [AltCtor trueTag [] (returning 1), AltDefault (CReturn (lit 0))])))
                , declaration "g" [param 0, param 1] (CLet (param 2) (LValCtor pairTag [lit 1, lit 2]) (CLet (param 3) (LValProj 0 (var 2)) (returning 3)))
                ]
    case simplifyLCNF representative of
        Right (once, _) -> do
            assert (simplifyLCNF once == Right (once, mempty)) "simplification is idempotent"
            assert
                (and [evalLCNF representative (ident name) arguments == evalLCNF once (ident name) arguments | (name, arguments) <- [("f", [CValLit (LitInt 0)]), ("g", [CValLit (LitInt 0), CValLit (LitInt 0)])]])
                "simplification keeps the meaning"
        Left failure -> assert False ("the representative module simplifies: " ++ show failure)

    -- zero-jump CJoin elimination
    let deadJoin = CJoin (JoinId 0) [param 1] (returning 1) (CReturn (lit 42))
        branchDeadJoin =
            CJoin (JoinId 0) [param 1] (returning 1)
                (CLet (param 2) (LValCtor trueTag []) (CCase (var 2) [AltCtor trueTag [] (CReturn (lit 9)), AltDefault (CJump (JoinId 0) [lit 0])]))
    assert (run deadJoin == Just (CReturn (lit 42), stats 0 0 0 0)) "an unreachable CJoin is eliminated"
    assert (run branchDeadJoin == Just (CReturn (lit 9), stats 0 1 0 1)) "a CJoin left unreachable by case reduction is eliminated"

    -- Specialize preserves non-total dictionary builders while dropping pure ones
    let dictTag = CtorTag 0 (Identifier "Dict") 1 False
        method = declaration "method" [param 0] (returning 0)
        goodDict = declaration "goodDict" [] (CLet (param 0) (LValPap (ident "method") []) (CLet (param 1) (LValCtor dictTag [local 0]) (returning 1)))
        badDict = declaration "badDict" [] (CLet (param 0) (prim IntDiv [lit 1, lit 0]) CUnreachable)
        consumer =
            (declaration "consumer" [param 0, param 1] (returning 1)){funDictArity = 1}
        specCaller =
            declaration "specCaller" [param 0]
                ( CLet (param 1) (LValDirect (ident "goodDict") [])
                    ( CLet (param 2) (LValDirect (ident "consumer") [local 1, local 0])
                        ( CLet (param 3) (LValDirect (ident "badDict") [])
                            (CLet (param 4) (LValDirect (ident "consumer") [local 3, local 2]) (returning 4))
                        )
                    )
                )
        specMod =
            CModule
                { cmoduleConstructors = Map.fromList [(ctorName t, t) | t <- [falseTag, trueTag, pairTag, dictTag]]
                , cmoduleDeclarations = Map.fromList [(funName d, d) | d <- [method, goodDict, badDict, consumer, specCaller]]
                }
        directNames code = case code of
            CLet _ (LValDirect target _) rest -> target : directNames rest
            CLet _ _ rest -> directNames rest
            CTailCall target _ -> [target]
            _ -> []
    case specializeDictionaries specMod of
        Right (specAfter, specStats) -> do
            let callerTargets = maybe [] (directNames . funBody) (Map.lookup (ident "specCaller") (cmoduleDeclarations specAfter))
            assert (removedDictionaryBindings specStats == 1) "only the total pure dictionary binding is removed"
            assert (ident "goodDict" `notElem` callerTargets && ident "badDict" `elem` callerTargets) "badDict binding is preserved while goodDict is dropped"
        Left failure -> assert False ("specialization adequacy check failed: " ++ show failure)
