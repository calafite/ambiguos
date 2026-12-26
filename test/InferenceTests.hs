{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-29
-- modified: 2026-12-25

module InferenceTests (
    testInference,
) where

import AST (Expression (..), Identifier (..), Literal (..), PrimType (..), UniverseLevel (..), Visibility (..), identifierLocalId, propRank)
import Core.Lower (lowerCheckedContext)
import Core.Validate (validateClosedGlobalEnv)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import qualified Data.Text as Text
import Evaluation (Neutral (..), Value (..), environmentLookup, evaluate, executeIO, insertVar)
import qualified Module
import Parser (parseProgram)
import Support (assert, assertType, defineOrDie, evalOrDie, floatLiteral, loadOrDie, orFail, parseOrDie)
import TypeChecker (Context (..), Goal (..), caseSplitGoal, checkStatement, checkStatements, emptyContext, lookupContext, renderGoals, renderTypeDiagnostic, synthesize)
import TypeChecker.Types (UnivConstraint (..), runElab)
import TypeChecker.Universe (solveConstraints)
import TypeChecker.Unify (unify)

-- | verifies proposition typing and inference behavior through the public checker.
testInference :: IO Context
testInference = do
    propExpression <- parseOrDie "Prop"
    (_, propType, propGoals) <- orFail "Prop inhabits Type" (synthesize emptyContext propExpression)
    assert (propType == Universe TypeLevel && null propGoals) "Prop inhabits Type"
    ambiguousLevels <- orFail "universe solver defaults to Type, not Prop" (solveConstraints [ULeq (UVar 91) (UVar 91)])
    assert (Map.lookup 91 ambiguousLevels /= Just propRank) "ambiguous universe levels never solve to Prop"
    case runElab emptyContext (unify emptyContext (Universe PropLevel) (Universe TypeLevel)) of
        Left _ -> pure ()
        Right _ -> assert False "Prop and Type do not unify"
    invalidPropSort <- parseOrDie "Prop :: Prop"
    case synthesize emptyContext invalidPropSort of
        Left _ -> pure ()
        Right _ -> assert False "Prop does not inhabit Prop"
    propositionDecl <- orFail "Prop declaration parse" (parseProgram "data Proposition :: Prop where\n    Holds :: Proposition")
    (propContext, _, propDeclGoals) <- orFail "Prop declaration check" (checkStatements emptyContext propositionDecl)
    assert (null propDeclGoals) "Prop declaration leaves no goals"
    assert (Map.member (Identifier "Proposition") (contextData propContext)) "a datatype can be declared in Prop"
    case lowerCheckedContext propContext of
        Right coreEnv -> assert (validateClosedGlobalEnv coreEnv == Right ()) "a checked Prop declaration reaches independent Core validation"
        Left err -> assert False ("a checked Prop declaration lowers into Core: " ++ show err)
    badPositive <- orFail "negative Prop positivity parse" (parseProgram "data Bad :: Prop where\n    MkBad :: (P :: Prop) -> (Bad -> P) -> P -> Bad")
    case checkStatements emptyContext badPositive of
        Left diagnostic ->
            assert ("NonStrictlyPositive" `Text.isInfixOf` Text.pack (show diagnostic)) ("the positivity checker reports the negative Prop occurrence: " ++ show diagnostic)
        Right _ -> assert False "a Prop datatype cannot occur negatively below a proposition-valued arrow"
    preludeContext <- loadOrDie "prelude.amb"
    propCaseProgram <- orFail "large Prop case parse" (parseProgram "data Choice :: Prop where\n    LeftChoice :: Choice\n    RightChoice :: Choice\n\nchooseChoice :: Choice -> Nat\nchooseChoice value = case value of\n    LeftChoice -> Zero\n    RightChoice -> Zero")
    case checkStatements preludeContext propCaseProgram of
        Left diagnostic ->
            assert ("Choice" `Text.isInfixOf` renderTypeDiagnostic Nothing Nothing diagnostic) "the elaborator names the proposition rejected by large elimination"
        Right _ -> assert False "the elaborator rejects large elimination from a multi-constructor proposition"
    recordPropProgram <- orFail "non-proof Prop record parse" (parseProgram "record HiddenData :: Prop where\n    payload :: Nat")
    case checkStatements preludeContext recordPropProgram of
        Left diagnostic ->
            assert ("HiddenData" `Text.isInfixOf` renderTypeDiagnostic Nothing Nothing diagnostic) "Prop record field errors name the record"
        Right _ -> assert False "the elaborator rejects non-proof fields in Prop records"
    invalidPropRecord <- Module.loadModule "test/fixtures/PropRecordField.amb"
    assert
        (case invalidPropRecord of Left _ -> True; Right _ -> False)
        ("ordinary module loading rejects a non-proof projection from a Prop record: " ++ show invalidPropRecord)
    invalidPropCase <- Module.loadModule "test/fixtures/PropEliminationCase.amb"
    assert
        (case invalidPropCase of Left _ -> True; Right _ -> False)
        "ordinary module loading rejects large elimination from Prop"
    allowedPropEliminations <- Module.loadModule "test/fixtures/PropAllowedEliminations.amb"
    assert
        (case allowedPropEliminations of Right _ -> True; Left _ -> False)
        ("empty, proof-field, index-field, mutual, and proof-record propositions check: " ++ show allowedPropEliminations)
    routeResults <-
        mapM
            Module.loadModule
            [ "test/fixtures/PropEliminationClause.amb"
            , "test/fixtures/PropEliminationNested.amb"
            , "test/fixtures/PropEliminationLet.amb"
            , "test/fixtures/PropEliminationGuard.amb"
            , "test/fixtures/PropEliminationDo.amb"
            , "test/fixtures/PropEliminationClass.amb"
            , "test/fixtures/PropEliminationAbsurd.amb"
            ]
    assert
        ( all
            ( \result -> case result of
                Left (Module.ModuleTypeError _ diagnostic) -> "Choice" `Text.isInfixOf` Text.pack (show diagnostic)
                Left (Module.ModuleCoreValidationError _ message) -> "Choice" `Text.isInfixOf` message
                _ -> False
            )
            routeResults
        )
        ("all pattern elimination routes reject Choice with a named diagnostic: " ++ show routeResults)
    propByRunResults <-
        mapM
            Module.loadModule
            [ "test/fixtures/PropByRunBadCase.amb"
            , "test/fixtures/PropByRunBadClause.amb"
            , "test/fixtures/PropByRunBadExhaustive.amb"
            ]
    assert
        (all (\result -> case result of Left _ -> True; Right _ -> False) propByRunResults)
        ("byRun cannot eliminate Prop data in cases, clauses, or exhaustive cases: " ++ show propByRunResults)
    reversed <- evalOrDie preludeContext "reverse \"hello\""
    assert (reversed == VLit (LitString "olleh")) "prelude reverse evaluates"
    lengthValue <- evalOrDie preludeContext "length \"hello\""
    assert (lengthValue == VLit (LitInt 5)) "prelude length evaluates"
    appended <- evalOrDie preludeContext "append \"foo\" \"bar\""
    assert (appended == VLit (LitString "foobar")) "prelude string append evaluates"
    bindingsContext <- loadOrDie "bindings.amb"
    proof <- evalOrDie bindingsContext "additionZeroRight Zero"
    assert (proof == VRefl (VNeutral (NVar (Identifier "Nat"))) (VCon (Identifier "Zero") [])) "dependent proof evaluates"
    chuddyContext <- loadOrDie "chuddy.amb"
    fibonacciValue <- evalOrDie chuddyContext "fibonacci 8"
    assert (fibonacciValue == VLit (LitInt 21)) "partial fibonacci evaluates"
    lastValue <- evalOrDie chuddyContext "lastElement [1, 2, 3]"
    assert (lastValue == VCon (Identifier "Just") [(Implicit, VPrimType PTInt), (Explicit, VLit (LitInt 3))]) "polymorphic list pattern evaluates"
    inferredContext <- defineOrDie preludeContext "ronaldo x = if x then \"cio\" else \"normal\""
    assert
        ( case lookupContext (Identifier "ronaldo") inferredContext of
            Right (Pi Explicit binder (Variable booleanType) resultType) ->
                identifierLocalId binder /= Nothing
                    && unIdentifier binder == "x"
                    && booleanType == Identifier "Bool"
                    && resultType == Application Explicit (Variable (Identifier "List")) (PrimType PTChar)
            _ -> False
        )
        "boolean function infers its input type with a resolved binder"
    ronaldoTrue <- evalOrDie inferredContext "ronaldo True"
    assert (ronaldoTrue == VLit (LitString "cio")) "inferred boolean function evaluates"
    ronaldoFalse <- evalOrDie inferredContext "ronaldo False"
    assert (ronaldoFalse == VLit (LitString "normal")) "inferred boolean function evaluates on False"
    eqContext <- defineOrDie inferredContext "ronaldoEq x = if x == True then \"cio\" else \"normal\""
    assertType eqContext "ronaldoEq" "(x :: Bool) -> List Char"
    ronaldoEqTrue <- evalOrDie eqContext "ronaldoEq True"
    assert (ronaldoEqTrue == VLit (LitString "cio")) "inferred equality function evaluates"
    inferredContext2 <- defineOrDie eqContext "addOne x = x + 1"
    assertType inferredContext2 "addOne" "(x :: Int) -> Int"
    addOneValue <- evalOrDie inferredContext2 "addOne 41"
    assert (addOneValue == VLit (LitInt 42)) "inferred arithmetic function evaluates"
    invalidExpression <- parseOrDie "True + 1"
    case synthesize preludeContext invalidExpression of
        Left _ -> pure ()
        Right _ -> assert False "invalid arithmetic is rejected"
    floatSum <- evalOrDie preludeContext "1.5 + 1"
    assert (floatSum == VLit (floatLiteral 2.5)) "mixed int/float arithmetic coerces to float"
    polymorphicContext <- defineOrDie inferredContext2 "myId x = x\nmyApply f x = f x"
    assertType polymorphicContext "myId" "{a :: Type} -> (x :: a) -> a"
    assertType polymorphicContext "myApply" "{a :: Type} -> {b :: Type} -> (f :: a -> b) -> (x :: a) -> b"
    myIdTrue <- evalOrDie polymorphicContext "myId True"
    myIdInt <- evalOrDie polymorphicContext "myId 42"
    assert (myIdTrue == VCon (Identifier "True") []) "generalized identity accepts Bool"
    assert (myIdInt == VLit (LitInt 42)) "generalized identity accepts Int"
    myApplyValue <- evalOrDie polymorphicContext "myApply not True"
    assert (myApplyValue == VCon (Identifier "False") []) "generalized application evaluates"
    eqExpr <- parseOrDie "(==)"
    (_, eqSynthType, eqGoals) <- orFail "synthesize (==)" (synthesize preludeContext eqExpr)
    assert (null eqGoals) "synthesizing (==) leaves no goals"
    assert
        ( case eqSynthType of
            Pi Implicit paramA (Universe _) (Pi Instance _ (Application Explicit (Variable (Identifier "Eq")) (Variable paramA')) (Pi Explicit _ (Variable paramA'') (Pi Explicit _ (Variable paramA''') (Variable (Identifier "Bool"))))) ->
                paramA == paramA' && paramA == paramA'' && paramA == paramA'''
            _ -> False
        )
        "synthesizing (==) generalizes Eq a => a -> a -> Bool"
    eqPolyContext <- defineOrDie polymorphicContext "eqVal x y = x == y\nmyFmap g xs = fmap g xs"
    assertType eqPolyContext "eqVal" "{a :: Type} -> {{_dict :: Eq a}} -> (x :: a) -> (y :: a) -> Bool"
    eqInt <- evalOrDie eqPolyContext "eqVal 1 1"
    eqBool <- evalOrDie eqPolyContext "eqVal True False"
    assert (eqInt == VCon (Identifier "True") []) "generalized eqVal works on Int"
    assert (eqBool == VCon (Identifier "False") []) "generalized eqVal works on Bool"
    fmapMaybe <- evalOrDie eqPolyContext "myFmap (\\x -> x + 1) (Just 4)"
    fmapList <- evalOrDie eqPolyContext "myFmap (\\x -> x + 1) [1, 2]"
    assert (fmapMaybe == VCon (Identifier "Just") [(Implicit, VPrimType PTInt), (Explicit, VLit (LitInt 5))]) "generalized myFmap works on Maybe"
    assert
        ( fmapList
            == VCon
                (Identifier ":")
                [ (Implicit, VPrimType PTInt)
                , (Explicit, VLit (LitInt 2))
                , (Explicit, VCon (Identifier ":") [(Implicit, VPrimType PTInt), (Explicit, VLit (LitInt 3)), (Explicit, VCon (Identifier "[]") [(Implicit, VPrimType PTInt)])])
                ]
        )
        "generalized myFmap works on List"
    holeProgram <-
        orFail
            "hole parse"
            (parseProgram "foo :: Int -> Int\nfoo x = _")
    case holeProgram of
        [holeStatement] -> do
            (holeContext, _, goals) <- orFail "hole typecheck" (checkStatement preludeContext holeStatement)
            assert (not (null goals)) "explicit holes report unsolved goals"
            assert
                ( case lookupContext (Identifier "foo") holeContext of
                    Right (Pi Explicit binder (PrimType PTInt) (PrimType PTInt)) ->
                        identifierLocalId binder /= Nothing && unIdentifier binder == "_"
                    _ -> False
                )
                "explicit holes keep the declared type with a resolved binder"
        _ -> assert False "hole program has a single definition"
    tupleLet <- evalOrDie preludeContext "let (a, b) = (1, 2) in a + b"
    assert (tupleLet == VLit (LitInt 3)) "tuple let binding evaluates"
    tupleLam <- evalOrDie preludeContext "(\\(x, y) -> x + y) (1, 2)"
    assert (tupleLam == VLit (LitInt 3)) "tuple lambda evaluates"
    guarded <- evalOrDie preludeContext "case 1 of { x | x == 1 -> 2 ; _ -> 3 }"
    assert (guarded == VLit (LitInt 2)) "case guard evaluates"
    asPat <- evalOrDie preludeContext "case True of { b@_ -> b ; _ -> False }"
    assert (asPat == VCon (Identifier "True") []) "as-pattern binds the whole scrutinee"
    namedMetaExpr <- parseOrDie "(Nothing :: Int)"
    case synthesize preludeContext namedMetaExpr of
        Left diag ->
            let rendered = renderTypeDiagnostic Nothing Nothing diag
             in do
                    assert ("?a" `Text.isInfixOf` rendered) ("diagnostic names implicit meta after binder: " ++ Text.unpack rendered)
                    assert ("Expected: Int  |  Actual: Maybe ?a" `Text.isInfixOf` rendered) ("compact type mismatch prints side by side: " ++ Text.unpack rendered)
        Right _ -> assert False "Nothing :: Int should fail typechecking"
    longMismatch <- parseOrDie "(True :: (Int -> Int) -> (Int -> Int) -> (Int -> Int) -> Int)"
    case synthesize preludeContext longMismatch of
        Left diag ->
            let rendered = renderTypeDiagnostic Nothing Nothing diag
             in assert ("\n  Actual:   Bool" `Text.isInfixOf` rendered) ("long type mismatch aligns Expected and Actual on separate lines: " ++ Text.unpack rendered)
        Right _ -> assert False "long mismatch should fail typechecking"
    primExhaustive <- parseOrDie "case (1 :: Int) of { 1 -> 0 }"
    case synthesize preludeContext primExhaustive of
        Left diag ->
            let rendered = renderTypeDiagnostic Nothing Nothing diag
             in assert ("primitive type 'Int'" `Text.isInfixOf` rendered) ("primitive non-exhaustive match prints 'Int': " ++ Text.unpack rendered)
        Right _ -> assert False "non-exhaustive primitive case should fail"
    testHoleContextAndCaseSplit preludeContext
    testUniverseHint preludeContext
    pure preludeContext

testHoleContextAndCaseSplit :: Context -> IO ()
testHoleContextAndCaseSplit preludeContext = do
    eqHoleStmts <- orFail "eqHole parse" (parseProgram "eqHole :: Eq a => a -> a -> Bool\neqHole x y = ?h")
    (_, _, eqGoals) <- orFail "eqHole check" (checkStatements preludeContext eqHoleStmts)
    case eqGoals of
        [g] -> do
            let rendered = renderGoals [g]
            assert (not (null (goalConstraints g))) "hole collects local class constraints"
            assert ("{{Eq a}}" `Text.isInfixOf` rendered) ("hole renders {{Eq a}} constraint: " ++ Text.unpack rendered)
            assert (not ("_instance" `Text.isInfixOf` rendered)) ("hole hides raw _instance binder names: " ++ Text.unpack rendered)
        _ -> assert False "eqHole produces one goal"

    refHoleStmts <- orFail "refHole parse" (parseProgram "refHole :: Id a x y -> a\nrefHole Refl = ?hr")
    (_, _, refGoals) <- orFail "refHole check" (checkStatements preludeContext refHoleStmts)
    case refGoals of
        [g] -> do
            let rendered = renderGoals [g]
            assert (not (null (goalRefinements g))) "hole collects Refl index refinements"
            assert ("(= " `Text.isInfixOf` rendered) ("hole renders index refinements: " ++ Text.unpack rendered)
        _ -> assert False "refHole produces one goal"

    splitCtx <-
        defineOrDie preludeContext $
            Text.unlines
                [ "data Vec (a :: Type) :: Nat -> Type where"
                , "  VNil :: Vec a Zero"
                , "  VCons :: {k :: Nat} -> a -> Vec a k -> Vec a (Succ k)"
                , "data Fin :: Nat -> Type where"
                , "  FZ :: {n :: Nat} -> Fin (Succ n)"
                , "  FS :: {n :: Nat} -> Fin n -> Fin (Succ n)"
                ]

    let checkSplit label code varName checkFn = do
            stmts <- orFail (label ++ " parse") (parseProgram code)
            (_, _, gs) <- orFail (label ++ " check") (checkStatements splitCtx stmts)
            case gs of
                [g] -> do
                    linesOut <- orFail (label ++ " split") (caseSplitGoal splitCtx g (Identifier varName))
                    let joined = Text.unlines linesOut
                    assert (checkFn linesOut joined) (label ++ " unexpected split output: " ++ Text.unpack joined)
                _ -> assert False (label ++ " expected 1 goal")

    checkSplit "split Bool" "not2 :: Bool -> Bool\nnot2 b = ?h" "b" $ \ls joined ->
        length ls == 3 && "False -> ?" `Text.isInfixOf` joined && "True -> ?" `Text.isInfixOf` joined
    checkSplit "split List" "lenH :: List a -> Int\nlenH xs = ?h" "xs" $ \_ joined ->
        "[] -> ?" `Text.isInfixOf` joined && " : " `Text.isInfixOf` joined
    checkSplit "split Vec (Succ n)" "vh :: Vec a (Succ n) -> a\nvh xs = ?h" "xs" $ \_ joined ->
        "VCons" `Text.isInfixOf` joined && not ("VNil" `Text.isInfixOf` joined)
    checkSplit "split Fin Zero" "fz :: Fin Zero -> Int\nfz x = ?h" "x" $ \ls _ ->
        ls == ["case x of {}"]
    checkSplit "split Id" "idH :: Id a x y -> a\nidH prf = ?h" "prf" $ \_ joined ->
        "Refl -> ?" `Text.isInfixOf` joined

    badVecStmts <-
        orFail
            "badVec parse"
            (parseProgram "badVec :: {a :: Type} -> (x :: Nat) -> (y :: Nat) -> Vec a (addition x y) -> Vec a Zero\nbadVec x y v = v")
    case checkStatements splitCtx badVecStmts of
        Left diag ->
            let rendered = renderTypeDiagnostic Nothing Nothing diag
             in do
                    assert ("addition x y" `Text.isInfixOf` rendered) ("glued type mismatch keeps addition folded: " ++ Text.unpack rendered)
                    assert (not ("case " `Text.isInfixOf` rendered)) ("glued type mismatch does not unfold addition into case: " ++ Text.unpack rendered)
        Right _ -> assert False "badVec should fail typechecking"

    ioCtx <-
        defineOrDie preludeContext $
            Text.unlines
                [ "ioAction :: IO Int"
                , "ioAction = do"
                , "  let base = 40"
                , "  n <- (pure 2 :: IO Int)"
                , "  pure (base + n)"
                ]
    (elabIO, _, ioGoals) <- orFail "synthesize ioAction" (synthesize ioCtx (Variable (Identifier "ioAction")))
    assert (null ioGoals) "ioAction leaves no goals"
    ioResult <- executeIO (evaluate (contextRuntimeEnv ioCtx) elabIO)
    assert (ioResult == VLit (LitInt 42)) "executeIO runs suspended IO do-block to Int 42"

    testBatch2Soundness preludeContext

testBatch2Soundness :: Context -> IO ()
testBatch2Soundness preludeContext = do
    nestedEscapeStmts <-
        orFail "nestedEscape parse"
            $ parseProgram
            $ Text.unlines
                [ "mkList :: {t :: Type} -> List t"
                , "mkList = []"
                , "withInner :: {m :: Type} -> ((a :: Type) -> a -> Pair m m) -> Unit"
                , "withInner _ = unit"
                , "escapeNested :: Unit"
                , "escapeNested = withInner (\\a x -> Pair mkList [x])"
                ]
    case checkStatements preludeContext nestedEscapeStmts of
        Left _ -> pure ()
        Right _ -> assert False "nested meta scope escape should fail"

    twoBranchEscapeStmts <-
        orFail "twoBranchEscape parse"
            $ parseProgram
            $ Text.unlines
                [ "mkList :: {t :: Type} -> List t"
                , "mkList = []"
                , "withTwo :: {m :: Type} -> ((a :: Type) -> a -> m) -> ((b :: Type) -> b -> m) -> Unit"
                , "withTwo _ _ = unit"
                , "escapeTwo :: Unit"
                , "escapeTwo = withTwo (\\a x -> mkList) (\\b y -> [y])"
                ]
    case checkStatements preludeContext twoBranchEscapeStmts of
        Left _ -> pure ()
        Right _ -> assert False "two-branch nested meta scope escape should fail"

    let aliasedCtorCtx =
            preludeContext
                { contextAliases = Map.insert (Identifier "P.Pair") (Identifier "Pair") (contextAliases preludeContext)
                , contextTypes = Map.insert (Identifier "P.Pair") (Map.findWithDefault VoidType (Identifier "Pair") (contextTypes preludeContext)) (contextTypes preludeContext)
                , contextValues = Map.insert (Identifier "P.Pair") (Map.findWithDefault VoidType (Identifier "Pair") (contextValues preludeContext)) (contextValues preludeContext)
                , contextEnv = insertVar (Identifier "P.Pair") (maybe (VCon (Identifier "Unit") []) id (environmentLookup (Identifier "Pair") (contextEnv preludeContext))) (contextEnv preludeContext)
                , contextRuntimeEnv = insertVar (Identifier "P.Pair") (maybe (VCon (Identifier "Unit") []) id (environmentLookup (Identifier "Pair") (contextRuntimeEnv preludeContext))) (contextRuntimeEnv preludeContext)
                , contextHidden = Set.insert (Identifier "Pair") (contextHidden preludeContext)
                }
    aliasedTyExpr <- parseOrDie "(P.Pair Nat Bool :: Type)"
    case synthesize aliasedCtorCtx aliasedTyExpr of
        Right _ -> pure ()
        Left diag -> assert False ("qualified constructor-named type resolves through alias: " ++ Text.unpack (renderTypeDiagnostic Nothing Nothing diag))

    letInstStmts <-
        orFail "letInst parse"
            $ parseProgram
            $ Text.unlines
                [ "g :: {{Eq Int}} -> Int -> Int -> Bool"
                , "g = let dummy = 1 in (==)"
                ]
    (letInstCtx, _, letInstGoals) <- orFail "letInst check" (checkStatements preludeContext letInstStmts)
    assert (null letInstGoals) "let-wrapped Instance leaves no unsolved goals"
    letInstVal <- evalOrDie letInstCtx "g 5 5"
    assert (letInstVal == VCon (Identifier "True") []) "let-wrapped Instance evaluates cleanly"

-- | a mismatch between two type universes carries the note that universes are
-- not cumulative, and a mismatch with the proposition sort does not.
testUniverseHint :: Context -> IO ()
testUniverseHint preludeContext = do
    up <- renderedFailure "up :: Type 1\nup = Nat"
    assert ("Expected: Type 1  |  Actual: Type" `Text.isInfixOf` up) ("the mismatch names both universes: " ++ Text.unpack up)
    assert ("Universes are not cumulative" `Text.isInfixOf` up) ("the mismatch of two universes carries the hint: " ++ Text.unpack up)
    assert (not ("ULift" `Text.isInfixOf` up)) "the hint names nothing that cannot be imported yet"
    proposition <- renderedFailure "holder :: Prop\nholder = Nat"
    assert (not ("Universes are not cumulative" `Text.isInfixOf` proposition)) ("a mismatch with the proposition sort has no universe hint: " ++ Text.unpack proposition)
  where
    renderedFailure source = do
        statements <- orFail ("hint source " ++ Text.unpack source) (parseProgram source)
        case checkStatements preludeContext statements of
            Left diagnostic -> pure (renderTypeDiagnostic Nothing Nothing diagnostic)
            Right _ -> assert False (Text.unpack source ++ " should be rejected") >> pure Text.empty
