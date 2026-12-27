{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-29
-- modified: 2026-12-27

module EvaluationTests (
    testInvalidIntToChar,
    testNonFiniteIntConversion,
    testPrimitiveConversions,
    testEvaluation,
) where

import AST (CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), Literal (..), Pattern (..), PrimOp (..), PrimType (..), Statement (..), Visibility (..), identifierLocalId, unIdentifier)
import qualified Data.Map.Strict as Map
import Data.Maybe (isJust)
import qualified Data.Set as Set
import Evaluation (Neutral (..), Value (..), areDefinitionallyEqual, emptyEnvironment, environmentFromList, evaluate, evaluateWeakHeadNormalForm, insertVar, normalize)
import Evaluation.Strict (StrictEvalError (..), StrictValue (..), defaultByRunStepLimit, evalStrictClosed)
import Substitution (alphaEquivalent, freeVariables, substitute)
import Support (assert, floatLiteral, parseOrDie)

{- | checks evaluation, quotation, and alpha equivalence across local scopes.
quoted binders must keep display names while carrying stable identities.
-}
testEvaluation :: IO ()
testEvaluation = do
    testPrimitiveConversions
    firstLambda <- parseOrDie "\\a b -> a"
    secondLambda <- parseOrDie "\\a b -> b"
    identityLambda <- parseOrDie "\\x -> x"
    renamedIdentity <- parseOrDie "\\y -> y"
    assert (not (areDefinitionallyEqual emptyEnvironment firstLambda secondLambda)) "closures with distinct bound-variable use are not definitionally equal"
    assert (areDefinitionallyEqual emptyEnvironment identityLambda renamedIdentity) "alpha-equivalent identities are definitionally equal"
    let lazyByRun = ByRun (Variable (Identifier "True"))
    assert (normalize emptyEnvironment lazyByRun == lazyByRun) "lazy evaluation keeps by-run evidence neutral"
    let env = environmentFromList [(Identifier "free", VNeutral (NVar (Identifier "y")))]
        quoted = normalize env (Lambda Explicit (Identifier "y") Nothing (Variable (Identifier "free")))
    assert
        ( case quoted of
            Lambda Explicit binder Nothing (Variable freeReference) ->
                unIdentifier binder == "y1"
                    && isJust (identifierLocalId binder)
                    && freeReference == Identifier "y"
            _ -> False
        )
        "quotation freshens a binder that would capture a closure variable"
    let innerEnv = environmentFromList [(Identifier "inner", VNeutral (NVar (Identifier "y")))]
        nestedEnv = environmentFromList [(Identifier "constant", evaluate innerEnv (Lambda Explicit (Identifier "z") Nothing (Variable (Identifier "inner"))))]
        nestedQuoted = normalize nestedEnv (Lambda Explicit (Identifier "y") Nothing (Application Explicit (Variable (Identifier "constant")) (Variable (Identifier "y"))))
    assert
        ( case nestedQuoted of
            Lambda Explicit binder Nothing (Variable freeReference) ->
                unIdentifier binder == "y1"
                    && isJust (identifierLocalId binder)
                    && freeReference == Identifier "y"
            _ -> False
        )
        "quotation freshens a binder against variables hidden in nested closure environments"
    let shadowed = normalize emptyEnvironment (Lambda Explicit (Identifier "x") Nothing (Lambda Explicit (Identifier "x") Nothing (Variable (Identifier "x"))))
    assert
        ( case shadowed of
            Lambda Explicit outerBinder Nothing (Lambda Explicit innerBinder Nothing (Variable reference)) ->
                unIdentifier outerBinder == "x"
                    && unIdentifier innerBinder == "x"
                    && isJust (identifierLocalId outerBinder)
                    && isJust (identifierLocalId innerBinder)
                    && outerBinder /= innerBinder
                    && reference == innerBinder
            _ -> False
        )
        "quotation keeps binder names when no capture is possible"
    let outerUse = normalize emptyEnvironment (Lambda Explicit (Identifier "x") Nothing (Lambda Explicit (Identifier "x") Nothing (Variable (Identifier "x"))))
        constFirst = Lambda Explicit (Identifier "a") Nothing (Lambda Explicit (Identifier "a1") Nothing (Variable (Identifier "a")))
    assert (alphaEquivalent (normalize emptyEnvironment constFirst) constFirst && not (alphaEquivalent (normalize emptyEnvironment constFirst) outerUse)) "quotation preserves which binder a variable refers to"
    let names = map Identifier ["A", "x", "P", "d", "y", "proof"]
        stuckJ = foldl (Application Explicit) J (map Variable names)
    assert (alphaEquivalent (normalize emptyEnvironment stuckJ) stuckJ) "stuck J quotes back to its applications"
    let abortExpr = Application Explicit (Application Explicit Abort (Variable (Identifier "Nat"))) (Variable (Identifier "notVoid"))
    assert (alphaEquivalent (normalize emptyEnvironment abortExpr) abortExpr) "stuck Abort quotes back with its type and argument"
    let caseEnv = environmentFromList [(Identifier "captured", VLit (LitInt 42))]
        stuckCase =
            Case
                (Variable (Identifier "scrutinee"))
                Nothing
                [CaseBranch (PatCon (Identifier "Just") [PatVar (Identifier "x")]) [GuardedRhs [] (Variable (Identifier "captured"))] []]
        quotedCase = normalize caseEnv stuckCase
    assert
        ( case quotedCase of
            Case _ _ [CaseBranch (PatCon _ [PatVar binder]) [GuardedRhs [] (Literal (LitInt 42))] []] ->
                isJust (identifierLocalId binder)
                    && alphaEquivalent
                        quotedCase
                        ( Case
                            (Variable (Identifier "scrutinee"))
                            Nothing
                            [CaseBranch (PatCon (Identifier "Just") [PatVar (Identifier "x")]) [GuardedRhs [] (Literal (LitInt 42))] []]
                        )
            _ -> False
        )
        "stuck cases quote closed-over values"
    let
        -- \| creates a branch that binds one named value.
        justBranch binderName bodyExpression = CaseBranch (PatCon (Identifier "Just") [PatVar (Identifier binderName)]) [GuardedRhs [] bodyExpression] []
        -- \| applies two named variables to one another.
        pairOf leftName rightName = Application Explicit (Variable (Identifier leftName)) (Variable (Identifier rightName))
        swapEnv = environmentFromList [(Identifier "p", VNeutral (NVar (Identifier "q"))), (Identifier "q", VLit (LitInt 5))]
        swapCase = Case (Variable (Identifier "scrutinee")) Nothing [justBranch "x" (Variable (Identifier "p"))]
    assert (alphaEquivalent (normalize swapEnv swapCase) (Case (Variable (Identifier "scrutinee")) Nothing [justBranch "x" (Variable (Identifier "q"))])) "stuck case substitution is simultaneous"
    let captureEnv = environmentFromList [(Identifier "outer", VNeutral (NVar (Identifier "x")))]
        binderCase = Case (Variable (Identifier "scrutinee")) Nothing [justBranch "x" (pairOf "outer" "x")]
        expectedCapture = Case (Variable (Identifier "scrutinee")) Nothing [justBranch "x1" (pairOf "x" "x1")]
    assert (alphaEquivalent (normalize captureEnv binderCase) expectedCapture) "stuck case substitution avoids capture by pattern binders"
    emptyString <- parseOrDie "\"\""
    emptyList <- parseOrDie "[]"
    assert (areDefinitionallyEqual emptyEnvironment emptyString emptyList) "empty strings equal empty character lists"
    let
        -- \| applies a primitive operation to visibility-tagged arguments.
        apply primitive arguments = foldl (\function (visibility, argument) -> Application visibility function argument) (PrimOp primitive) arguments
        -- \| creates an explicit integer argument.
        int literalValue = (Explicit, Literal (LitInt literalValue))
        -- \| creates an explicit floating-point argument.
        float literalValue = (Explicit, Literal (floatLiteral literalValue))
        -- \| checks that an operation remains unreduced for its arguments.
        stuck primitive arguments = case evaluate emptyEnvironment (apply primitive arguments) of
            VPrimOp actualPrimitive _ -> primitive == actualPrimitive
            _ -> False
        foldStep =
            Lambda
                Explicit
                (Identifier "i")
                Nothing
                ( Lambda
                    Explicit
                    (Identifier "acc")
                    Nothing
                    (apply IntAdd [intVariable "i", intVariable "acc"])
                )
        -- \| creates an explicit argument from a source variable name.
        intVariable variableName = (Explicit, Variable (Identifier variableName))
        natEnvironment =
            environmentFromList
                [ (Identifier "Succ", VCon (Identifier "Succ") [])
                , (Identifier "Zero", VCon (Identifier "Zero") [])
                ]
        natExpr =
            Application
                Explicit
                (Variable (Identifier "Succ"))
                (Application Explicit (Variable (Identifier "Succ")) (Variable (Identifier "Zero")))
    assert (evaluate emptyEnvironment (apply IntDiv [int 4, int 0]) == VLit (LitInt 0)) "division by zero is zero"
    assert (evaluate emptyEnvironment (apply IntMod [int 4, int 0]) == VLit (LitInt 4)) "modulo by zero is the dividend"
    assert (stuck IntPow [int 2, int (-1)]) "negative integer powers remain stuck"
    assert (evaluate emptyEnvironment (apply FloatNeg [float 1.5]) == VLit (floatLiteral (-1.5))) "FloatNeg reduces"
    assert (evaluate emptyEnvironment (apply FloatTruncate [float (-1.5)]) == VLit (LitInt (-1))) "FloatTruncate reduces"
    assert (evaluate emptyEnvironment (apply FloatSqrt [float 4]) == VLit (floatLiteral 2)) "FloatSqrt reduces"
    assert (evaluate emptyEnvironment (apply FloatSin [float 0]) == VLit (floatLiteral 0)) "FloatSin reduces"
    assert (evaluate emptyEnvironment (apply FloatCos [float 0]) == VLit (floatLiteral 1)) "FloatCos reduces"
    assert (evaluate emptyEnvironment (apply FloatExp [float 0]) == VLit (floatLiteral 1)) "FloatExp reduces"
    assert (evaluate emptyEnvironment (apply FloatLog [float 1]) == VLit (floatLiteral 0)) "FloatLog reduces"
    assert (evaluate natEnvironment (Application Explicit (PrimOp NatToInt) natExpr) == VLit (LitInt 2)) "NatToInt reduces"
    assert (evaluate emptyEnvironment (apply IntFold [(Implicit, PrimType PTInt), int 3, int 0, (Explicit, foldStep)]) == VLit (LitInt 3)) "IntFold reduces with its four arguments"
    assert
        ( evaluate emptyEnvironment (apply StringIndex [floatString "abc", int 1])
            == VCon (Identifier "Just") [(Implicit, VPrimType PTChar), (Explicit, VLit (LitChar 'b'))]
        )
        "StringIndex reduces"
    assert (evaluate emptyEnvironment (apply StringSlice [floatString "abc", int 1]) == VLit (LitString "bc")) "StringSlice reduces"
    assert (not (alphaEquivalent (Literal (floatLiteral 0.0)) (Literal (floatLiteral (-0.0))))) "signed-zero literals remain structurally distinct"
    let floatCase actual =
            Case
                (Literal actual)
                Nothing
                [ CaseBranch (PatLit (floatLiteral 0.0)) [GuardedRhs [] (Literal (LitInt 1))] []
                , CaseBranch PatWild [GuardedRhs [] (Literal (LitInt 2))] []
                ]
        strictCase actual = evalStrictClosed defaultByRunStepLimit Map.empty Set.empty (floatCase actual)
        nanFloat = floatLiteral (0 / 0)
    assert (evaluate emptyEnvironment (floatCase (floatLiteral 0.0)) == VLit (LitInt 1)) "lazy float matching selects an exact zero"
    assert (evaluate emptyEnvironment (floatCase (floatLiteral (-0.0))) == VLit (LitInt 2)) "lazy float matching distinguishes signed zero"
    assert (case strictCase (floatLiteral (-0.0)) of Right (SValLit (LitInt 2), _) -> True; _ -> False) "strict float matching distinguishes signed zero"
    assert (evaluate emptyEnvironment (floatCase nanFloat) == VLit (LitInt 2)) "lazy NaN matching reaches the default"
    assert (case strictCase nanFloat of Right (SValLit (LitInt 2), _) -> True; _ -> False) "strict NaN matching reaches the default"
    let strictConstructors = Set.fromList [Identifier "False", Identifier "True"]
        strictRun = evalStrictClosed 32 Map.empty strictConstructors
        abortingLambda = Lambda Explicit (Identifier "proof") Nothing Abort
        -- \| builds a boolean case selected by one exact float pattern.
        floatBooleanCase actual expected =
            Case
                (Literal (floatLiteral actual))
                Nothing
                [ CaseBranch (PatLit (floatLiteral expected)) [GuardedRhs [] (Variable (Identifier "True"))] []
                , CaseBranch PatWild [GuardedRhs [] (Variable (Identifier "False"))] []
                ]
        falseFlagBody = Variable (Identifier "flag")
        trueFlagEnvironment = Map.singleton (Identifier "flag") (Variable (Identifier "True"))
        falseFlagEnvironment = Map.singleton (Identifier "flag") (Variable (Identifier "False"))
        validatedTrueFlag = evalStrictClosed 32 trueFlagEnvironment strictConstructors falseFlagBody
        sameEnvironmentFlagCheck = evalStrictClosed 32 trueFlagEnvironment strictConstructors (ByRun falseFlagBody)
        crossEnvironmentFlagCheck = evalStrictClosed 32 falseFlagEnvironment strictConstructors (ByRun falseFlagBody)
        positiveZeroValueBody = floatBooleanCase 0.0 0.0
        negativeZeroValueBody = floatBooleanCase (-0.0) 0.0
        negativeZeroPatternBody = floatBooleanCase 0.0 (-0.0)
        validatedPositiveZero = evalStrictClosed 32 Map.empty strictConstructors positiveZeroValueBody
        checkedPositiveZero = strictRun (ByRun positiveZeroValueBody)
        negativeZeroValueWithFuel = strictRun (ByRun negativeZeroValueBody)
        negativeZeroPatternWithFuel = strictRun (ByRun negativeZeroPatternBody)
        erasedWildcardCase = Case Abort Nothing [CaseBranch PatWild [GuardedRhs [] (Variable (Identifier "True"))] []]
        erasedVariableCase = Case Abort Nothing [CaseBranch (PatVar (Identifier "ghost")) [GuardedRhs [] (Variable (Identifier "True"))] []]
        erasedPatternGuardCase =
            Case
                (Variable (Identifier "True"))
                Nothing
                [CaseBranch PatWild [GuardedRhs [PatGuard PatWild Abort] (Variable (Identifier "True"))] []]
        erasedNestedCase =
            Case
                (Tuple [Literal (LitInt 1), Abort])
                Nothing
                [ CaseBranch (PatTuple [PatWild, PatCon (Identifier "True") []]) [GuardedRhs [] (Variable (Identifier "False"))] []
                , CaseBranch PatWild [GuardedRhs [] (Variable (Identifier "True"))] []
                ]
        ignoredErasedField =
            Case
                (Tuple [Literal (LitInt 1), Abort])
                Nothing
                [CaseBranch (PatTuple [PatWild, PatWild]) [GuardedRhs [] (Variable (Identifier "True"))] []]
        ignoredImplicit =
            Application
                Implicit
                (Lambda Implicit (Identifier "ignored") Nothing (Variable (Identifier "True")))
                (Variable (Identifier "missing"))
        implicitWildcardCase =
            Application
                Implicit
                ( Lambda
                    Implicit
                    (Identifier "ghost")
                    Nothing
                    (Case (Variable (Identifier "ghost")) Nothing [CaseBranch PatWild [GuardedRhs [] (Variable (Identifier "True"))] []])
                )
                (Variable (Identifier "missing"))
        checkedRunBody =
            Case
                (Variable (Identifier "True"))
                Nothing
                [CaseBranch (PatCon (Identifier "True") []) [GuardedRhs [] (Variable (Identifier "True"))] []]
        checkedNestedRun = strictRun (ByRun checkedRunBody)
    assert
        (case strictRun (ByRun (Variable (Identifier "True"))) of Right (SValRefl SValErased (SValCon (Identifier "True") []), _) -> True; _ -> False)
        "strict evaluation represents a true byRun as canonical Refl evidence"
    assert
        (case strictRun (ByRun (Variable (Identifier "False"))) of Left (StrictRuntimeError _) -> True; _ -> False)
        "direct strict evaluation rejects an unverified false byRun"
    assert
        (case strictRun (ByRun (Literal (LitInt 1))) of Left (StrictRuntimeError _) -> True; _ -> False)
        "direct strict evaluation rejects a non-boolean byRun body"
    assert
        (case strictRun abortingLambda of Right (SValClosure{}, _) -> True; _ -> False)
        "strict evaluation does not run an unapplied lambda body"
    assert
        (case checkedNestedRun of Right (SValRefl SValErased (SValCon (Identifier "True") []), _) -> True; _ -> False)
        "strict evaluation checks nested run evidence without external facts"
    assert (case validatedTrueFlag of Right (SValCon (Identifier "True") [], _) -> True; _ -> False) "strict flag evaluates to true in its certification environment"
    assert (case sameEnvironmentFlagCheck of Right (SValRefl SValErased (SValCon (Identifier "True") []), _) -> True; _ -> False) "strict byRun succeeds in the same environment"
    assert (case crossEnvironmentFlagCheck of Left (StrictRuntimeError "byRun body did not evaluate to True: False") -> True; _ -> False) "strict byRun rejects a false flag in the current environment"
    assert (case validatedPositiveZero of Right (SValCon (Identifier "True") [], _) -> True; _ -> False) "strict float values select the positive zero pattern"
    assert (case checkedPositiveZero of Right (SValRefl SValErased (SValCon (Identifier "True") []), _) -> True; _ -> False) "strict byRun checks a positive zero value case"
    assert (case negativeZeroValueWithFuel of Left (StrictRuntimeError "byRun body did not evaluate to True: False") -> True; _ -> False) "strict byRun rejects the negative zero value case"
    assert (case negativeZeroPatternWithFuel of Left (StrictRuntimeError "byRun body did not evaluate to True: False") -> True; _ -> False) "strict byRun rejects the negative zero pattern case"
    assert (case strictRun erasedWildcardCase of Left (StrictRuntimeError _) -> True; _ -> False) "strict cases reject wildcard selection on an erased value"
    assert (case strictRun erasedVariableCase of Left (StrictRuntimeError _) -> True; _ -> False) "strict cases reject variable selection on an erased value"
    assert (case strictRun erasedPatternGuardCase of Left (StrictRuntimeError _) -> True; _ -> False) "strict pattern guards reject erased values"
    assert (case strictRun implicitWildcardCase of Left (StrictRuntimeError _) -> True; _ -> False) "strict implicit fallback cannot select a wildcard branch"
    assert (case strictRun erasedNestedCase of Left (StrictRuntimeError _) -> True; _ -> False) "strict cases reject nested constructor selection on an erased field"
    assert (case strictRun ignoredErasedField of Right (SValCon (Identifier "True") [], _) -> True; _ -> False) "strict cases allow erased fields to be ignored"
    assert (case strictRun ignoredImplicit of Right (SValCon (Identifier "True") [], _) -> True; _ -> False) "strict evaluation preserves ignored implicit arguments"
    assert (alphaEquivalent (Literal (floatLiteral (0 / 0))) (Literal (floatLiteral (0 / 0)))) "NaN literals are alpha-equivalent"
    assert (alphaEquivalent (PrimType PTInt) (PrimType PTInt) && not (alphaEquivalent (PrimType PTInt) (PrimType PTFloat))) "primitive types compare in alpha-equivalence"
    assert (alphaEquivalent (PrimOp IntAdd) (PrimOp IntAdd) && not (alphaEquivalent (PrimOp IntAdd) (PrimOp IntSub))) "primitive operations compare in alpha-equivalence"
    assert (alphaEquivalent (Projection (Variable (Identifier "r")) (Identifier "x")) (Projection (Variable (Identifier "r")) (Identifier "x"))) "projections compare in alpha-equivalence"
    assert (alphaEquivalent (RecordLiteral (Identifier "R") [(Identifier "x", Literal (LitInt 1))]) (RecordLiteral (Identifier "R") [(Identifier "x", Literal (LitInt 1))])) "record literals compare in alpha-equivalence"
    let
        -- \| creates a branch whose binder is also returned.
        branchCase binderName =
            Case
                (Variable (Identifier "target"))
                Nothing
                [CaseBranch (PatVar (Identifier binderName)) [GuardedRhs [] (Variable (Identifier binderName))] []]
        -- \| creates a guarded branch with one local pattern binder.
        guardCase binderName =
            Case
                (Variable (Identifier "target"))
                Nothing
                [CaseBranch PatWild [GuardedRhs [PatGuard (PatVar (Identifier binderName)) (Variable (Identifier "source"))] (Variable (Identifier binderName))] []]
    assert (alphaEquivalent (branchCase "x") (branchCase "y")) "case branch pattern binders alpha-rename"
    assert (alphaEquivalent (guardCase "x") (guardCase "y")) "pattern guard binders alpha-rename"
    let captureCase =
            Case
                (Variable (Identifier "source"))
                Nothing
                [CaseBranch (PatAs (Identifier "y") (PatVar (Identifier "inside"))) [GuardedRhs [] (Variable (Identifier "source"))] []]
        captureResult = substitute (Identifier "source") (Variable (Identifier "y")) captureCase
    assert
        ( captureResult
            == Case
                (Variable (Identifier "y"))
                Nothing
                [CaseBranch (PatAs (Identifier "y1") (PatVar (Identifier "inside"))) [GuardedRhs [] (Variable (Identifier "y"))] []]
        )
        "substitution renames colliding PatAs binders"
    let guardCapture =
            Case
                (Variable (Identifier "target"))
                Nothing
                [CaseBranch PatWild [GuardedRhs [PatGuard (PatVar (Identifier "y")) (Variable (Identifier "source"))] (Variable (Identifier "source"))] []]
    assert
        ( substitute (Identifier "source") (Variable (Identifier "y")) guardCapture
            == Case
                (Variable (Identifier "target"))
                Nothing
                [CaseBranch PatWild [GuardedRhs [PatGuard (PatVar (Identifier "y1")) (Variable (Identifier "y"))] (Variable (Identifier "y"))] []]
        )
        "substitution avoids capture by pattern guards"
    let guardedFree =
            Case
                (Variable (Identifier "target"))
                Nothing
                [CaseBranch PatWild [GuardedRhs [PatGuard (PatVar (Identifier "x")) (Variable (Identifier "external"))] (Variable (Identifier "x"))] []]
    assert (freeVariables guardedFree == Set.fromList [Identifier "target", Identifier "external"]) "pattern guards bind only subsequent guards and body"
    additionBody <- parseOrDie "\\x y -> case x of { Zero -> y; Succ n -> Succ (addition n y) }"
    let gluedEnv =
            environmentFromList
                [ (Identifier "Zero", VCon (Identifier "Zero") [])
                , (Identifier "Succ", VCon (Identifier "Succ") [])
                , (Identifier "addition", VGlued (NVar (Identifier "addition")) (evaluate gluedEnv additionBody))
                ]
        -- \| applies the successor constructor to one expression.
        gluedSucc expression = Application Explicit (Variable (Identifier "Succ")) expression
        -- \| applies the addition function to two expressions.
        gluedAdd leftExpression rightExpression = Application Explicit (Application Explicit (Variable (Identifier "addition")) leftExpression) rightExpression
        varX = Variable (Identifier "x")
        varY = Variable (Identifier "y")
        zeroExpr = Variable (Identifier "Zero")
    assert (areDefinitionallyEqual gluedEnv (gluedAdd zeroExpr varY) varY) "glued addition Zero y equals y"
    assert (areDefinitionallyEqual gluedEnv (gluedAdd (gluedSucc varX) varY) (gluedSucc (gluedAdd varX varY))) "glued addition (Succ x) y equals Succ (addition x y)"
    assert (areDefinitionallyEqual gluedEnv (gluedAdd varX varY) (gluedAdd varX varY)) "glued addition x y equals itself"
    assert (normalize gluedEnv (gluedAdd varX varY) == gluedAdd varX varY) "glued quotation keeps blocked addition folded"
    assert (normalize gluedEnv (gluedAdd (gluedSucc varX) varY) == gluedSucc (gluedAdd varX varY)) "glued quotation keeps recursive blocked addition folded under Succ"
    let errorGluedEnv = environmentFromList [(Identifier "boom", VGlued (NVar (Identifier "boom")) (error "should not unfold identical glued neutral"))]
    assert (areDefinitionallyEqual errorGluedEnv (Variable (Identifier "boom")) (Variable (Identifier "boom"))) "identical glued neutral short-circuits without forcing unfolded thunk"
    redexId <- parseOrDie "(\\x -> x) 42"
    assert (evaluateWeakHeadNormalForm emptyEnvironment redexId == Literal (LitInt 42)) "WHNF reduces head beta-redex"
    piRedex <- parseOrDie "(\\a -> a -> a) Int"
    assert (alphaEquivalent (evaluateWeakHeadNormalForm emptyEnvironment piRedex) (Pi Explicit (Identifier "_") (PrimType PTInt) (PrimType PTInt))) "WHNF reduces outer application to Pi"
    nestedRedex <- parseOrDie "\\x -> (\\y -> y) x"
    assert (alphaEquivalent (evaluateWeakHeadNormalForm emptyEnvironment nestedRedex) nestedRedex) "WHNF leaves beta-redex under Lambda unreduced"
    assert
        ( case normalize emptyEnvironment nestedRedex of
            Lambda Explicit binder Nothing (Variable reference) ->
                isJust (identifierLocalId binder) && reference == binder
            _ -> False
        )
        "normalize reduces beta-redex under Lambda"
    let pairWithExpensive = Application Explicit (Application Explicit (Variable (Identifier "Pair")) (Variable (Identifier "boom"))) (Literal (LitInt 1))
        whnfPairEnv = insertVar (Identifier "Pair") (VCon (Identifier "Pair") []) errorGluedEnv
    assert (evaluateWeakHeadNormalForm whnfPairEnv pairWithExpensive == pairWithExpensive) "WHNF on Pair does not force glued argument thunk"
    piWithExpensive <- parseOrDie "(\\a -> (x :: a) -> boom) Int"
    let whnfPiResult = evaluateWeakHeadNormalForm errorGluedEnv piWithExpensive
    assert (alphaEquivalent whnfPiResult (Pi Explicit (Identifier "x") (PrimType PTInt) (Variable (Identifier "boom")))) "WHNF on Pi substitutes domain without forcing glued codomain"
    lamWithCapturedGlued <- parseOrDie "(\\f -> \\x -> f) boom"
    assert (alphaEquivalent (evaluateWeakHeadNormalForm errorGluedEnv lamWithCapturedGlued) (Lambda Explicit (Identifier "x") Nothing (Variable (Identifier "boom")))) "WHNF on Lambda substitutes captured glued value without forcing its thunk"
    let shadowedOuterEnv = environmentFromList [(Identifier "x", VCon (Identifier "False") [])]
        capturedTrueEnv = environmentFromList [(Identifier "x", VCon (Identifier "True") [])]
        capturedLambda = evaluate capturedTrueEnv (Lambda Explicit (Identifier "y") Nothing (Variable (Identifier "x")))
        shadowedClosureEnv = insertVar (Identifier "g") capturedLambda shadowedOuterEnv
        whnfShadowed = evaluateWeakHeadNormalForm shadowedClosureEnv (Variable (Identifier "g"))
    assert (alphaEquivalent whnfShadowed (Lambda Explicit (Identifier "y") Nothing (Variable (Identifier "True")))) "WHNF quotation substitutes closure-captured constructors even when shadowed in outer env"
    let tNatEnv = environmentFromList [(Identifier "T", VGlued (NVar (Identifier "T")) (VNeutral (NVar (Identifier "Nat"))))]
        fnDef = Lambda Explicit (Identifier "x") Nothing (Lambda Explicit (Identifier "y") Nothing (Variable (Identifier "T")))
        tVoidEnv =
            environmentFromList
                [ (Identifier "T", VGlued (NVar (Identifier "T")) VVoidType)
                , (Identifier "fn", VGlued (NVar (Identifier "fn")) (evaluate tNatEnv fnDef))
                ]
        fnApplied = Application Explicit (Application Explicit (Variable (Identifier "fn")) (Variable (Identifier "Zero"))) (Variable (Identifier "Zero"))
    assert (areDefinitionallyEqual tVoidEnv fnApplied (Variable (Identifier "Nat"))) "shadowed type T=Nat; fn; T=Void keeps lexical T=Nat in fn"
    assert (not (areDefinitionallyEqual tVoidEnv fnApplied VoidType)) "shadowed type T=Nat; fn; T=Void does not collapse fn to Void"
    let motiveCase =
            Case
                (Variable (Identifier "scrut"))
                (Just (Identifier "y", Application Explicit (Variable (Identifier "y")) (Variable (Identifier "src"))))
                []
        substMotiveRes = substitute (Identifier "src") (Variable (Identifier "y")) motiveCase
    assert
        ( substMotiveRes
            == Case
                (Variable (Identifier "scrut"))
                (Just (Identifier "y1", Application Explicit (Variable (Identifier "y1")) (Variable (Identifier "y"))))
                []
        )
        "substitution avoids capture by case motive binder"
    let whereBranchCase =
            Case
                (Variable (Identifier "scrut"))
                Nothing
                [ CaseBranch
                    PatWild
                    [GuardedRhs [] (Application Explicit (Variable (Identifier "y")) (Variable (Identifier "src")))]
                    [Definition False (Identifier "y") Nothing (Literal (LitInt 1))]
                ]
        substWhereRes = substitute (Identifier "src") (Variable (Identifier "y")) whereBranchCase
    assert
        ( substWhereRes
            == Case
                (Variable (Identifier "scrut"))
                Nothing
                [ CaseBranch
                    PatWild
                    [GuardedRhs [] (Application Explicit (Variable (Identifier "y1")) (Variable (Identifier "y")))]
                    [Definition False (Identifier "y1") Nothing (Literal (LitInt 1))]
                ]
        )
        "substitution avoids capture by case branch where bindings"
    let fnClauseStmt =
            FunctionDefinition
                False
                (Identifier "y")
                Nothing
                [Clause (Identifier "y") [PatWild] [GuardedRhs [] (Application Explicit (Variable (Identifier "y1")) (Variable (Identifier "src")))] []]
        whereWithFnCase =
            Case
                (Variable (Identifier "scrut"))
                Nothing
                [CaseBranch PatWild [GuardedRhs [] (Variable (Identifier "src"))] [fnClauseStmt]]
        substFnWhereRes = substitute (Identifier "src") (Variable (Identifier "y")) whereWithFnCase
    assert
        ( substFnWhereRes
            == Case
                (Variable (Identifier "scrut"))
                Nothing
                [ CaseBranch
                    PatWild
                    [GuardedRhs [] (Variable (Identifier "y"))]
                    [ FunctionDefinition
                        False
                        (Identifier "y2")
                        Nothing
                        [Clause (Identifier "y2") [PatWild] [GuardedRhs [] (Application Explicit (Variable (Identifier "y1")) (Variable (Identifier "y")))] []]
                    ]
                ]
        )
        "substitution avoids free variables in FunctionDefinition clauses when renaming"
    let partialLoopCase =
            Case
                (Literal (LitInt 1))
                Nothing
                [ CaseBranch
                    PatWild
                    [GuardedRhs [BoolGuard (Variable (Identifier "loop"))] (Literal (LitInt 0))]
                    [Definition True (Identifier "loop") Nothing (Variable (Identifier "loop"))]
                ]
    assert
        ( case evaluateWeakHeadNormalForm emptyEnvironment partialLoopCase of
            Case{} -> True
            _ -> False
        )
        "WHNF on Case with partial where loop keeps loop opaque without diverging"
  where
    floatString value = (Explicit, Literal (LitString value))

-- | checks that non-finite floats become zero when converted to integers.
testNonFiniteIntConversion :: IO ()
testNonFiniteIntConversion = do
    let zero = VLit (LitInt 0)
    assert (evaluateConversion FloatToInt (Literal (floatLiteral (0 / 0))) == zero) "NaN converts to zero"
    assert (evaluateConversion FloatToInt (Literal (floatLiteral (1 / 0))) == zero) "positive infinity converts to zero"
    assert (evaluateConversion FloatToInt (Literal (floatLiteral (-1 / 0))) == zero) "negative infinity converts to zero"
    assert (evaluateConversion FloatTruncate (Literal (floatLiteral (0 / 0))) == zero) "NaN truncates to zero"
    assert (evaluateConversion FloatTruncate (Literal (floatLiteral (1 / 0))) == zero) "infinity truncates to zero"
    assert (evaluateConversion FloatTruncate (Literal (floatLiteral (-1 / 0))) == zero) "negative infinity truncates to zero"
    assert (evaluateConversion FloatToInt (Literal (floatLiteral (1 / 0))) /= VLit (LitInt 1)) "positive infinity does not convert to one"

-- | checks that invalid integer codes become the null character.
testInvalidIntToChar :: IO ()
testInvalidIntToChar = do
    let nullCharacter = VLit (LitChar '\0')
    assert (evaluateConversion IntToChar (Literal (LitInt 65)) == VLit (LitChar 'A')) "a valid character code keeps its character"
    assert (evaluateConversion IntToChar (Literal (LitInt 0x110000)) == nullCharacter) "an out-of-range character code converts to null"
    assert (evaluateConversion IntToChar (Literal (LitInt (-1))) == nullCharacter) "a negative character code converts to null"
    assert (evaluateConversion IntToChar (Literal (LitInt 0xD800)) == nullCharacter) "a surrogate character code converts to null"
    assert (evaluateConversion IntToChar (Literal (LitInt 0x110000)) /= VLit (LitChar 'a')) "an invalid character code does not convert to a letter"

-- | evaluates one primitive application over a literal argument.
evaluateConversion :: PrimOp -> Expression -> Value
evaluateConversion operation argument =
    evaluate emptyEnvironment (Application Explicit (PrimOp operation) argument)

-- | checks total conversion of non-finite floats and invalid character codes.
testPrimitiveConversions :: IO ()
testPrimitiveConversions = do
    testNonFiniteIntConversion
    testInvalidIntToChar
