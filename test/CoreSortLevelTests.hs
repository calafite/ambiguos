{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-26

module CoreSortLevelTests
    ( testSortLevels
    , testS
    , testP
    , testE
    , testIrrelevanceAttack
    , testDeclAttack
    , testMotiveAttack
    , testFieldAttack
    , testFieldFit
    , testGroupSort
    , testGroupFit
    , testBuiltinSort
    , testLowerLevels
    , testJQuotLevels
    , testClosedLevels
    , testPassLevels
    , testGateLevels
    , testErrorLevels
    ) where

import AST (Identifier (..), Literal (..), PrimType (..), UniverseLevel (..), Visibility (..))
import qualified AST
import Core.BuiltinData (builtinDeclaration)
import Core.Check (check, convertible, convertibleIn, infer, weakHeadNormalize, whnfIn)
import Core.Check.Case (CaseOps (..), validatePropElimination)
import Core.DatatypeGroup (GroupFault (..), groupFaults)
import Core.Dictionary (analysedDefinitions)
import Core.Error (CoreError (..))
import Core.Explain (explainCoreError, explainLowerError, explainValidationError)
import Core.Finding (CoreFinding (..), coreErrorFinding, explainUnread, lowerFinding, renderFinding, validationFinding)
import Core.Gate (verifyExpression, verifyModuleContext)
import Core.Level (Level (..))
import Core.Lift (liftedDefinitions, localGroup)
import Core.Lower (LowerError (..), coreToSurface, lowerCheckedTermIn, lowerTerm)
import Core.Syntax (CaseAlt (..), DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), emptyGlobalEnv, typeAt, typeSort)
import Core.Term (applyMany, freeIndices, isClosedCore, shift, substituteTop)
import Core.Validate (ValidationError (..), collectGlobalEnvErrors, validateGlobalEnv)
import Data.Either (isLeft, isRight)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import Parser (parseProgram)
import StandardData (standardDataOrder)
import Support (assert, orFail)
import TypeChecker (Context (..), checkStatements, emptyContext)
import TypeChecker.Types (extendContextType)

-- | run all core universe level tests.
testSortLevels :: IO ()
testSortLevels = do
    testS
    testP
    testE
    testIrrelevanceAttack
    testDeclAttack
    testMotiveAttack
    testFieldAttack
    testFieldFit
    testGroupSort
    testGroupFit
    testBuiltinSort
    testLowerLevels
    testJQuotLevels
    testClosedLevels
    testPassLevels
    testGateLevels
    testErrorLevels

-- | construct a symbolic level parameter.
paramLevel :: Text -> Level
paramLevel = LevelParameter . Identifier

-- | construct the closed level one.
oneLevel :: Level
oneLevel = LevelSucc LevelZero

-- | construct a level with the given number of independent guard parameters.
guardsLevel :: Int -> Level
guardsLevel count =
    LevelIMax
        LevelZero
        (foldr LevelMax LevelZero [LevelParameter (Identifier ("guard" <> Text.pack (show n))) | n <- [1 .. count]])

-- | construct a sort whose comparison against one exceeds the decision limit.
exhaustedSort :: Term
exhaustedSort = Sort (LevelMax oneLevel (guardsLevel 13))

-- | apply a head term explicitly to a list of arguments.
applied :: Term -> [Term] -> Term
applied headTerm arguments = applyMany headTerm [(Explicit, argument) | argument <- arguments]

-- | build a J elimination whose endpoints compare one against thirteen guards.
jExhausted :: Term -> Term -> Term -> Term
jExhausted resultType base proof =
    applied
        J
        [ Sort (LevelSucc oneLevel)
        , Sort oneLevel
        , Lambda Explicit (Sort (LevelSucc oneLevel)) (Lambda Explicit (applied Identity [Sort (LevelSucc oneLevel), Sort oneLevel, Bound 0]) resultType)
        , base
        , exhaustedSort
        , proof
        ]

-- | build a case operations record for an environment.
caseOps :: GlobalEnv -> CaseOps
caseOps env =
    CaseOps
        { caseInfer = infer env
        , caseCheck = check env
        , caseWhnf = whnfIn env
        , caseConvertible = convertibleIn env
        }

-- | check that a term checks with a proposition elimination refusal for a datatype.
assertPropForbidden :: String -> GlobalEnv -> Term -> Term -> Identifier -> IO ()
assertPropForbidden label env term expected name =
    assert (check env [] term expected == Left (PropEliminationForbidden name)) (label ++ ": expected PropEliminationForbidden for " ++ show name ++ ", got " ++ show (check env [] term expected))

-- | check universe sort formation, fixed ranks, negative bounds, and type-in-type rejection.
testS :: IO ()
testS = do
    let u = paramLevel "u"
    assert (infer emptyGlobalEnv [] Prop == Right typeSort) "Prop has sort Type"
    assert (infer emptyGlobalEnv [] (Sort u) == Right (Sort (LevelSucc u))) "Sort u has sort Sort (u + 1)"
    assert (infer emptyGlobalEnv [] (typeAt 0) == Right (typeAt 1)) "Type 0 has sort Type 1"
    assert (infer emptyGlobalEnv [] (typeAt 1) == Right (typeAt 2)) "Type 1 has sort Type 2"
    assert (infer emptyGlobalEnv [] (typeAt 99999999) == Right (typeAt 100000000)) "large Type rank has successor sort"
    assert (infer emptyGlobalEnv [] (typeAt (-1)) == Left (UnboundBound (-1))) "negative Type rank fails with unbound index"
    assert (case check emptyGlobalEnv [] (Sort u) (Sort u) of Left (TypeMismatch _ _) -> True; _ -> False) "Sort u is not of type Sort u"
    assert (case check emptyGlobalEnv [] Prop Prop of Left (TypeMismatch _ _) -> True; _ -> False) "Prop is not of type Prop"
    assert (case check emptyGlobalEnv [] typeSort typeSort of Left (TypeMismatch _ _) -> True; _ -> False) "Type is not of type Type"

-- | check impredicative product sort rules and guard operand order.
testP :: IO ()
testP = do
    let u = paramLevel "u"
        v = paramLevel "v"
        selfPi = Pi Explicit (Sort u) (Bound 0)
        expectedSelf = Sort (LevelIMax (LevelSucc u) u)
    case infer emptyGlobalEnv [] selfPi of
        Right inferred -> assert (convertible emptyGlobalEnv inferred expectedSelf == Right True) "self product has imax (u + 1) u"
        Left err -> assert False ("self product inference failed: " ++ show err)
    let generalLocals = [Sort u, Sort v]
        generalPi = Pi Explicit (Bound 0) (Bound 2)
    case infer emptyGlobalEnv generalLocals generalPi of
        Right inferred -> assert (convertibleIn emptyGlobalEnv generalLocals inferred (Sort (LevelIMax u v)) == Right True) "general product has imax u v"
        Left err -> assert False ("general product inference failed: " ++ show err)
    let propLocals = [Sort u, Prop]
        propPi = Pi Explicit (Bound 0) (Bound 2)
    case infer emptyGlobalEnv propLocals propPi of
        Right inferred -> assert (convertibleIn emptyGlobalEnv propLocals inferred Prop == Right True) "product into Prop is impredicative"
        Left err -> assert False ("impredicative product failed: " ++ show err)
    let rigidLocals = [typeSort, Sort u]
        rigidPi = Pi Explicit (Bound 0) (Bound 2)
    case infer emptyGlobalEnv rigidLocals rigidPi of
        Right inferred -> do
            assert (convertibleIn emptyGlobalEnv rigidLocals inferred (Sort (LevelIMax oneLevel u)) == Right True) "rigid product uses imax 1 u"
            assert (convertibleIn emptyGlobalEnv rigidLocals inferred (Sort (LevelMax oneLevel u)) == Right False) "rigid product distinguishes imax from max"
            assert (convertibleIn emptyGlobalEnv rigidLocals inferred (Sort (LevelIMax u oneLevel)) == Right False) "rigid product preserves imax argument order"
        Left err -> assert False ("rigid product failed: " ++ show err)

-- | check semantic level conversion, structural nesting, and decision-limit propagation.
testE :: IO ()
testE = do
    let u = paramLevel "u"
        leftSort = Sort (LevelMax LevelZero u)
        rightSort = Sort u
        succSort = Sort (LevelSucc u)
        aliasA = Identifier "aliasA"
        aliasB = Identifier "aliasB"
        alias13A = Identifier "alias13A"
        alias13B = Identifier "alias13B"
        proof13 = Identifier "proof13"
        env =
            emptyGlobalEnv
                { globalTypes =
                    Map.fromList
                        [ (aliasA, Sort (LevelSucc u))
                        , (aliasB, Sort (LevelSucc u))
                        , (alias13A, Sort (LevelSucc oneLevel))
                        , (alias13B, Sort (LevelSucc (LevelMax oneLevel (guardsLevel 13))))
                        , (proof13, applied Identity [Sort (LevelSucc oneLevel), Sort oneLevel, exhaustedSort])
                        ]
                , globalDefinitions =
                    Map.fromList
                        [ (aliasA, leftSort)
                        , (aliasB, rightSort)
                        , (alias13A, Sort oneLevel)
                        , (alias13B, exhaustedSort)
                        ]
                }
    assert (convertible env leftSort rightSort == Right True) "max 0 u converts with u"
    assert (convertible env (Pi Explicit leftSort (Bound 0)) (Pi Explicit rightSort (Bound 0)) == Right True) "equivalent sorts convert under Pi"
    assert (convertible env (Lambda Explicit leftSort (Bound 0)) (Lambda Explicit rightSort (Bound 0)) == Right True) "equivalent sorts convert under Lambda"
    assert (convertible env (Let (Sort (LevelSucc u)) leftSort (Bound 0)) (Let (Sort (LevelSucc u)) rightSort (Bound 0)) == Right True) "equivalent sorts convert in Let"
    assert (convertible env (Lambda Explicit typeSort (Let (Sort (LevelSucc u)) leftSort (Bound 0))) (Lambda Explicit typeSort (Let (Sort (LevelSucc u)) rightSort (Bound 0))) == Right True) "equivalent sorts convert in nested Let"
    assert (convertible env (Global (DefinitionRef aliasA)) (Global (DefinitionRef aliasB)) == Right True) "equivalent sorts convert behind aliases"
    assert (convertible env rightSort succSort == Right False) "u does not convert with u + 1"
    assert (convertible env (Pi Explicit rightSort (Bound 0)) (Pi Explicit succSort (Bound 0)) == Right False) "distinct sorts reject under Pi"
    assert (convertible env (Lambda Explicit rightSort (Bound 0)) (Lambda Explicit succSort (Bound 0)) == Right False) "distinct sorts reject under Lambda"
    assert (convertible env (Sort oneLevel) exhaustedSort == Left LevelComparisonExhausted) "13-guard comparison fails at top level"
    assert (convertible env (Pi Explicit (Sort oneLevel) (Bound 0)) (Pi Explicit exhaustedSort (Bound 0)) == Left LevelComparisonExhausted) "13-guard comparison fails under Pi"
    assert (convertible env (Lambda Explicit (Sort oneLevel) (Bound 0)) (Lambda Explicit exhaustedSort (Bound 0)) == Left LevelComparisonExhausted) "13-guard comparison fails under Lambda"
    assert (convertible env (Let (Sort (LevelSucc oneLevel)) (Sort oneLevel) (Bound 0)) (Let (Sort (LevelSucc (LevelMax oneLevel (guardsLevel 13)))) exhaustedSort (Bound 0)) == Left LevelComparisonExhausted) "13-guard comparison fails under Let"
    assert (convertible env (Global (DefinitionRef alias13A)) (Global (DefinitionRef alias13B)) == Left LevelComparisonExhausted) "13-guard comparison fails behind aliases"
    assert (weakHeadNormalize env (jExhausted (typeAt 1) typeSort (Global (DefinitionRef proof13))) == Left LevelComparisonExhausted) "13-guard comparison propagates from J endpoint reduction"
    let caseMotive = Lambda Explicit (Sort (LevelSucc oneLevel)) (Lambda Explicit (applied Identity [Sort (LevelSucc oneLevel), Sort oneLevel, Bound 0]) typeSort)
        reflCase = Case (Global (DefinitionRef proof13)) caseMotive [ReflAlt typeSort]
    assert (weakHeadNormalize env reflCase == Left LevelComparisonExhausted) "13-guard comparison propagates from Case Refl endpoint reduction"
    let letValueExhausted = Let (Sort (LevelSucc oneLevel)) exhaustedSort (Bound 0)
        letBodyExhausted = Let (Pi Explicit (Sort (LevelSucc oneLevel)) (typeAt 1)) (Lambda Explicit (Sort (LevelSucc oneLevel)) typeSort) (Application Explicit (Bound 0) exhaustedSort)
    assert (infer env [] letValueExhausted == Left LevelComparisonExhausted) "13-guard comparison in Let value is not swallowed"
    assert (infer env [] letBodyExhausted == Left LevelComparisonExhausted) "13-guard comparison in Let body is not swallowed"
    let deadGuard n = LevelIMax (LevelParameter (Identifier ("deadGuard" <> Text.pack (show n)))) LevelZero
        dummyGuards indices = LevelIMax LevelZero (foldr LevelMax LevelZero [deadGuard n | n <- indices])
        annotation12 = Sort (LevelSucc (LevelMax oneLevel (dummyGuards ([1 .. 12] :: [Int]))))
        expected1 = Sort (LevelSucc (LevelMax oneLevel (dummyGuards ([13] :: [Int]))))
        letOpaqueExhausted = Let annotation12 typeSort (Application Explicit (Lambda Explicit expected1 (Bound 0)) (Bound 0))
    assert (infer env [] letOpaqueExhausted == Left LevelComparisonExhausted) "13-guard comparison in opaque Let body is not retried"
    let twelveA = Sort (LevelMax oneLevel (guardsLevel 12))
        twelveB = Sort (LevelMax (guardsLevel 12) oneLevel)
    assert (convertible env twelveA twelveB == Right True) "12-guard equivalent sorts succeed"
    assert (convertible env exhaustedSort exhaustedSort == Right True) "structurally identical 13-guard sorts succeed"

-- | check proof irrelevance restrictions for symbolic sorts and limit propagation.
testIrrelevanceAttack :: IO ()
testIrrelevanceAttack = do
    let u = paramLevel "u"
        numberName = Identifier "Number"
        zeroName = Identifier "Zero"
        succName = Identifier "Succ"
        number = Global (DataRef numberName)
        zero = Global (ConstructorRef numberName zeroName)
        successor = Application Explicit (Global (ConstructorRef numberName succName)) zero
        decl = DataDecl (Sort u) 0 (Map.fromList [(zeroName, number), (succName, Pi Explicit number number)])
        env = emptyGlobalEnv{globalDataDeclarations = Map.singleton numberName decl}
    assert (validateGlobalEnv env == Right ()) "Number environment validates"
    assert (case check env [] (applied Reflexivity [number, zero]) (applied Identity [number, zero, successor]) of Left (TypeMismatch _ _) -> True; _ -> False) "rigid Number does not identify Zero and Succ Zero"
    let genericProof sortTerm =
            Lambda Explicit sortTerm (Lambda Explicit (Bound 0) (Lambda Explicit (Bound 1) (applied Reflexivity [Bound 2, Bound 1])))
        genericType sortTerm =
            Pi Explicit sortTerm (Pi Explicit (Bound 0) (Pi Explicit (Bound 1) (applied Identity [Bound 2, Bound 1, Bound 0])))
    assert (case check emptyGlobalEnv [] (genericProof (Sort u)) (genericType (Sort u)) of Left (TypeMismatch _ _) -> True; _ -> False) "generic A4 proof fails for Sort u"
    assert (check emptyGlobalEnv [] (genericProof Prop) (genericType Prop) == Right ()) "generic proof succeeds for Prop"
    assert (check emptyGlobalEnv [] (genericProof (Sort (LevelIMax u LevelZero))) (genericType (Sort (LevelIMax u LevelZero))) == Right ()) "generic proof succeeds for Sort (imax u 0)"
    let scope sort = [Bound 1, Bound 0, Sort sort]
    assert (convertibleIn emptyGlobalEnv (scope (LevelIMax u LevelZero)) (Bound 0) (Bound 1) == Right True) "Sort (imax u 0) grants irrelevance"
    assert (convertibleIn emptyGlobalEnv (scope u) (Bound 0) (Bound 1) == Right False) "Sort u refuses irrelevance"
    let ty13 = Application Explicit (Lambda Explicit (Sort (LevelSucc oneLevel)) (Bound 0)) exhaustedSort
    assert (convertibleIn emptyGlobalEnv [ty13, ty13] (Bound 0) (Bound 1) == Left LevelComparisonExhausted) "13-guard exhaustion in sortIsProposition propagates instead of returning False"

-- | check declaration-level elimination guards against Void, extraction, and two-constructor attacks.
testDeclAttack :: IO ()
testDeclAttack = do
    let u = paramLevel "u"
        unitName = Identifier "Unit"
        mkUnitName = Identifier "MkUnit"
        twoName = Identifier "Two"
        aName = Identifier "A"
        bName = Identifier "B"
        fooName = Identifier "Foo"
        mkFooName = Identifier "MkFoo"
        twoPropName = Identifier "TwoProp"
        paName = Identifier "PA"
        pbName = Identifier "PB"
        twoPosName = Identifier "TwoPos"
        aPosName = Identifier "APos"
        bPosName = Identifier "BPos"
        fooPosName = Identifier "FooPos"
        mkFooPosName = Identifier "MkFooPos"
        unitTy = Global (DataRef unitName)
        mkUnit = Global (ConstructorRef unitName mkUnitName)
        twoTy = Global (DataRef twoName)
        aCon = Global (ConstructorRef twoName aName)
        bCon = Global (ConstructorRef twoName bName)
        fooTy arg = Application Explicit (Global (DataRef fooName)) arg
        twoPropTy = Global (DataRef twoPropName)
        twoPosTy = Global (DataRef twoPosName)
        aPosCon = Global (ConstructorRef twoPosName aPosName)
        bPosCon = Global (ConstructorRef twoPosName bPosName)
        fooPosTy arg = Application Explicit (Global (DataRef fooPosName)) arg
        env =
            emptyGlobalEnv
                { globalDataDeclarations =
                    Map.fromList
                        [ (unitName, DataDecl typeSort 0 (Map.singleton mkUnitName unitTy))
                        , (twoName, DataDecl (Sort u) 0 (Map.fromList [(aName, twoTy), (bName, twoTy)]))
                        , (fooName, DataDecl (Pi Explicit (Sort u) (Sort u)) 1 (Map.singleton mkFooName (Pi Explicit (Sort u) (Pi Explicit (Bound 0) (fooTy (Bound 1))))))
                        , (twoPropName, DataDecl Prop 0 (Map.fromList [(paName, twoPropTy), (pbName, twoPropTy)]))
                        , (twoPosName, DataDecl (Sort (LevelSucc u)) 0 (Map.fromList [(aPosName, twoPosTy), (bPosName, twoPosTy)]))
                        , (fooPosName, DataDecl (Pi Explicit (Sort u) (Sort (LevelSucc u))) 1 (Map.singleton mkFooPosName (Pi Explicit (Sort u) (Pi Explicit (Bound 0) (fooPosTy (Bound 1))))))
                        ]
                }
    assert (validateGlobalEnv env == Right ()) "DECL exploit environment validates"
    let disc =
            Lambda Explicit twoTy $
                Case (Bound 0) (Lambda Explicit twoTy typeSort)
                    [ ConstructorAlt (ConstructorRef twoName aName) 0 unitTy
                    , ConstructorAlt (ConstructorRef twoName bName) 0 Void
                    ]
        boom =
            Lambda Explicit (applied Identity [twoTy, aCon, bCon]) $
                applied J [twoTy, aCon, Lambda Explicit twoTy (Lambda Explicit (applied Identity [twoTy, aCon, Bound 0]) (Case (Bound 1) (Lambda Explicit twoTy typeSort) [ConstructorAlt (ConstructorRef twoName aName) 0 unitTy, ConstructorAlt (ConstructorRef twoName bName) 0 Void])), mkUnit, bCon, Bound 0]
        extract =
            Lambda Explicit (fooTy twoTy) $
                Case (Bound 0) (Lambda Explicit (fooTy twoTy) twoTy)
                    [ConstructorAlt (ConstructorRef fooName mkFooName) 1 (Bound 0)]
        discProp =
            Lambda Explicit twoPropTy $
                Case (Bound 0) (Lambda Explicit twoPropTy typeSort)
                    [ ConstructorAlt (ConstructorRef twoPropName paName) 0 unitTy
                    , ConstructorAlt (ConstructorRef twoPropName pbName) 0 Void
                    ]
    assertPropForbidden "DECL Void route disc" env disc (Pi Explicit twoTy typeSort) twoName
    assertPropForbidden "DECL Void route boom" env boom (Pi Explicit (applied Identity [twoTy, aCon, bCon]) Void) twoName
    assertPropForbidden "DECL A2 extract" env extract (Pi Explicit (fooTy twoTy) twoTy) fooName
    assertPropForbidden "DECL TwoProp discProp" env discProp (Pi Explicit twoPropTy typeSort) twoPropName
    let discPos =
            Lambda Explicit twoPosTy $
                Case (Bound 0) (Lambda Explicit twoPosTy typeSort)
                    [ ConstructorAlt (ConstructorRef twoPosName aPosName) 0 unitTy
                    , ConstructorAlt (ConstructorRef twoPosName bPosName) 0 Void
                    ]
        boomPos =
            Lambda Explicit (applied Identity [twoPosTy, aPosCon, bPosCon]) $
                applied J [twoPosTy, aPosCon, Lambda Explicit twoPosTy (Lambda Explicit (applied Identity [twoPosTy, aPosCon, Bound 0]) (Case (Bound 1) (Lambda Explicit twoPosTy typeSort) [ConstructorAlt (ConstructorRef twoPosName aPosName) 0 unitTy, ConstructorAlt (ConstructorRef twoPosName bPosName) 0 Void])), mkUnit, bPosCon, Bound 0]
        extractPos =
            Lambda Explicit (fooPosTy twoTy) $
                Case (Bound 0) (Lambda Explicit (fooPosTy twoTy) twoTy)
                    [ConstructorAlt (ConstructorRef fooPosName mkFooPosName) 1 (Bound 0)]
    assert (check env [] discPos (Pi Explicit twoPosTy typeSort) == Right ()) "positive control discPos succeeds"
    assert (check env [] boomPos (Pi Explicit (applied Identity [twoPosTy, aPosCon, bPosCon]) Void) == Right ()) "positive control boomPos succeeds"
    assert (check env [] extractPos (Pi Explicit (fooPosTy twoTy) twoTy) == Right ()) "positive control extractPos succeeds"

-- | check motive-level elimination guards against large elimination into rigid symbolic sorts.
testMotiveAttack :: IO ()
testMotiveAttack = do
    let u = paramLevel "u"
        v = paramLevel "v"
        twoName = Identifier "Two"
        aName = Identifier "A"
        bName = Identifier "B"
        emptyVName = Identifier "EmptyV"
        unitVName = Identifier "UnitV"
        mkUnitVName = Identifier "MkUnitV"
        boolVName = Identifier "BoolV"
        tvName = Identifier "TV"
        fvName = Identifier "FV"
        oneZName = Identifier "OneZ"
        mkOneZName = Identifier "MkOneZ"
        listName = Identifier "List"
        twoTy = Global (DataRef twoName)
        aCon = Global (ConstructorRef twoName aName)
        bCon = Global (ConstructorRef twoName bName)
        emptyVTy = Global (DataRef emptyVName)
        unitVTy = Global (DataRef unitVName)
        mkUnitV = Global (ConstructorRef unitVName mkUnitVName)
        boolVTy = Global (DataRef boolVName)
        tvCon = Global (ConstructorRef boolVName tvName)
        fvCon = Global (ConstructorRef boolVName fvName)
        oneZTy = Global (DataRef oneZName)
        mkOneZ = Global (ConstructorRef oneZName mkOneZName)
        listDecl = maybe (DataDecl typeSort 0 Map.empty) snd (builtinDeclaration listName)
        env =
            emptyGlobalEnv
                { globalDataConstructorOrder = standardDataOrder
                , globalDataDeclarations =
                    Map.fromList
                        [ (twoName, DataDecl Prop 0 (Map.fromList [(aName, twoTy), (bName, twoTy)]))
                        , (emptyVName, DataDecl (Sort v) 0 Map.empty)
                        , (unitVName, DataDecl (Sort v) 0 (Map.singleton mkUnitVName unitVTy))
                        , (boolVName, DataDecl (Sort v) 0 (Map.fromList [(tvName, boolVTy), (fvName, boolVTy)]))
                        , (oneZName, DataDecl (Sort (LevelIMax u LevelZero)) 0 (Map.singleton mkOneZName oneZTy))
                        , (listName, listDecl)
                        ]
                }
    assert (validateGlobalEnv env == Right ()) "MOTIVE exploit environment validates"
    assert (check env [] (applied Reflexivity [twoTy, aCon]) (applied Identity [twoTy, aCon, bCon]) == Right ()) "proof irrelevance prerequisite holds for Two"
    let disc =
            Lambda Explicit twoTy $
                Case (Bound 0) (Lambda Explicit twoTy (Sort v))
                    [ ConstructorAlt (ConstructorRef twoName aName) 0 unitVTy
                    , ConstructorAlt (ConstructorRef twoName bName) 0 emptyVTy
                    ]
        boom =
            applied
                J
                [ twoTy
                , aCon
                , Lambda Explicit twoTy (Lambda Explicit (applied Identity [twoTy, aCon, Bound 0]) (Case (Bound 1) (Lambda Explicit twoTy (Sort v)) [ConstructorAlt (ConstructorRef twoName aName) 0 unitVTy, ConstructorAlt (ConstructorRef twoName bName) 0 emptyVTy]))
                , mkUnitV
                , bCon
                , applied Reflexivity [twoTy, aCon]
                ]
    assertPropForbidden "MOTIVE A3 disc" env disc (Pi Explicit twoTy (Sort v)) twoName
    assertPropForbidden "MOTIVE A3 boom" env boom emptyVTy twoName
    let valueCase scrut =
            Case scrut (Lambda Explicit twoTy boolVTy)
                [ ConstructorAlt (ConstructorRef twoName aName) 0 tvCon
                , ConstructorAlt (ConstructorRef twoName bName) 0 fvCon
                ]
        valueDisc = Lambda Explicit twoTy (valueCase (Bound 0))
        valueBoom =
            applied
                J
                [ twoTy
                , aCon
                , Lambda Explicit twoTy (Lambda Explicit (applied Identity [twoTy, aCon, Bound 0]) (applied Identity [boolVTy, tvCon, valueCase (Bound 1)]))
                , applied Reflexivity [boolVTy, tvCon]
                , bCon
                , applied Reflexivity [twoTy, aCon]
                ]
        elimValue =
            Lambda Explicit twoTy $
                Case (Bound 0) (Lambda Explicit twoTy unitVTy)
                    [ ConstructorAlt (ConstructorRef twoName aName) 0 mkUnitV
                    , ConstructorAlt (ConstructorRef twoName bName) 0 mkUnitV
                    ]
    assertPropForbidden "MOTIVE A3 valueBoom" env valueBoom (applied Identity [boolVTy, tvCon, fvCon]) twoName
    assertPropForbidden "MOTIVE A3 valueDisc" env valueDisc (Pi Explicit twoTy boolVTy) twoName
    assertPropForbidden "MOTIVE A3 elimValue" env elimValue (Pi Explicit twoTy unitVTy) twoName
    let elimZero =
            Lambda Explicit twoTy $
                Case (Bound 0) (Lambda Explicit twoTy oneZTy)
                    [ ConstructorAlt (ConstructorRef twoName aName) 0 mkOneZ
                    , ConstructorAlt (ConstructorRef twoName bName) 0 mkOneZ
                    ]
    assert (check env [] elimZero (Pi Explicit twoTy oneZTy) == Right ()) "motive into Sort (imax u 0) succeeds"
    let defaultOnly = Case aCon (Lambda Explicit twoTy unitVTy) [DefaultAlt mkUnitV]
        charListTy = Application Explicit (Global (DataRef listName)) (PrimitiveType PTChar)
        litRigid = Case (Literal (LitString "a")) (Lambda Explicit charListTy unitVTy) [LiteralAlt (LitString "a") mkUnitV, DefaultAlt mkUnitV]
        litZero = Case (Literal (LitString "a")) (Lambda Explicit charListTy oneZTy) [LiteralAlt (LitString "a") mkOneZ, DefaultAlt mkOneZ]
    assert (check env [] defaultOnly unitVTy == Right ()) "DefaultAlt-only case on Prop succeeds into Sort v"
    assert (check env [] litRigid unitVTy == Right ()) "LiteralAlt plus DefaultAlt succeeds into Sort v"
    assert (check env [] litZero oneZTy == Right ()) "LiteralAlt plus DefaultAlt succeeds into Sort (imax u 0)"

-- | check field-level elimination guards on singletons with non-zero fields and positive controls.
testFieldAttack :: IO ()
testFieldAttack = do
    let u = paramLevel "u"
        twoName = Identifier "Two"
        tName = Identifier "T"
        fName = Identifier "F"
        boxName = Identifier "Box"
        mkBoxName = Identifier "MkBox"
        boxPName = Identifier "BoxP"
        mkBoxPName = Identifier "MkBoxP"
        oneZName = Identifier "OneZ"
        mkOneZName = Identifier "MkOneZ"
        eqIdxName = Identifier "EqIdx"
        mkEqIdxName = Identifier "MkEqIdx"
        twoTy = Global (DataRef twoName)
        tCon = Global (ConstructorRef twoName tName)
        fCon = Global (ConstructorRef twoName fName)
        boxApp arg = Application Explicit (Global (DataRef boxName)) arg
        mkBox arg val = applied (Global (ConstructorRef boxName mkBoxName)) [arg, val]
        boxPApp arg = Application Explicit (Global (DataRef boxPName)) arg
        oneZTy = Global (DataRef oneZName)
        eqIdxApp ty val = applied (Global (DataRef eqIdxName)) [ty, val]
        env =
            emptyGlobalEnv
                { globalDataDeclarations =
                    Map.fromList
                        [ (twoName, DataDecl (Sort u) 0 (Map.fromList [(tName, twoTy), (fName, twoTy)]))
                        , (boxName, DataDecl (Pi Explicit (Sort u) Prop) 1 (Map.singleton mkBoxName (Pi Explicit (Sort u) (Pi Explicit (Bound 0) (boxApp (Bound 1))))))
                        , (boxPName, DataDecl (Pi Explicit (Sort (LevelIMax u LevelZero)) Prop) 1 (Map.singleton mkBoxPName (Pi Explicit (Sort (LevelIMax u LevelZero)) (Pi Explicit (Bound 0) (boxPApp (Bound 1))))))
                        , (oneZName, DataDecl (Sort (LevelIMax u LevelZero)) 0 (Map.singleton mkOneZName oneZTy))
                        , (eqIdxName, DataDecl (Pi Explicit (Sort u) (Pi Explicit (Bound 0) Prop)) 1 (Map.singleton mkEqIdxName (Pi Explicit (Sort u) (Pi Explicit (Bound 0) (eqIdxApp (Bound 1) (Bound 0))))))
                        ]
                }
    assert (validateGlobalEnv env == Right ()) "FIELD exploit environment validates"
    assert (check env [] (applied Reflexivity [boxApp twoTy, mkBox twoTy tCon]) (applied Identity [boxApp twoTy, mkBox twoTy tCon, mkBox twoTy fCon]) == Right ()) "proof irrelevance prerequisite holds for Box Two"
    let unbox =
            Lambda Explicit (boxApp twoTy) $
                Case (Bound 0) (Lambda Explicit (boxApp twoTy) twoTy)
                    [ConstructorAlt (ConstructorRef boxName mkBoxName) 1 (Bound 0)]
        unboxTerm scrut =
            Case scrut (Lambda Explicit (boxApp twoTy) twoTy)
                [ConstructorAlt (ConstructorRef boxName mkBoxName) 1 (Bound 0)]
        falseEq =
            applied
                J
                [ boxApp twoTy
                , mkBox twoTy tCon
                , Lambda Explicit (boxApp twoTy) (Lambda Explicit (applied Identity [boxApp twoTy, mkBox twoTy tCon, Bound 0]) (applied Identity [twoTy, tCon, unboxTerm (Bound 1)]))
                , applied Reflexivity [twoTy, tCon]
                , mkBox twoTy fCon
                , applied Reflexivity [boxApp twoTy, mkBox twoTy tCon]
                ]
    assertPropForbidden "FIELD unbox" env unbox (Pi Explicit (boxApp twoTy) twoTy) boxName
    assertPropForbidden "FIELD falseEq" env falseEq (applied Identity [twoTy, tCon, fCon]) boxName
    let unboxP =
            Lambda Explicit (boxPApp oneZTy) $
                Case (Bound 0) (Lambda Explicit (boxPApp oneZTy) oneZTy)
                    [ConstructorAlt (ConstructorRef boxPName mkBoxPName) 1 (Bound 0)]
    assert (check env [] unboxP (Pi Explicit (boxPApp oneZTy) oneZTy) == Right ()) "identically Prop field allows singleton unboxing"
    assert (validatePropElimination (caseOps env) env [] boxPName == Right ()) "BoxP passes prop elimination validation"
    let extractIdx =
            Lambda Explicit twoTy $
                Lambda Explicit (eqIdxApp twoTy (Bound 0)) $
                    Case (Bound 0) (Lambda Explicit twoTy (Lambda Explicit (eqIdxApp twoTy (Bound 0)) twoTy))
                        [ConstructorAlt (ConstructorRef eqIdxName mkEqIdxName) 1 (Bound 0)]
        extractIdxType = Pi Explicit twoTy (Pi Explicit (eqIdxApp twoTy (Bound 0)) twoTy)
    assert (check env [] extractIdx extractIdxType == Right ()) "field matching result index is permitted"

-- | check constructor field universe fit, Prop exemptions, and 13-guard failures.
testFieldFit :: IO ()
testFieldFit = do
    let u = paramLevel "u"
        v = paramLevel "v"
        fieldName = Identifier "F"
        dataName = Identifier "D"
        fieldTy = Global (DataRef fieldName)
        dataTy = Global (DataRef dataName)
        mkD = Identifier "MkD"
        tooLargeEnv =
            emptyGlobalEnv
                { globalDataDeclarations =
                    Map.fromList
                        [ (fieldName, DataDecl (Sort (LevelSucc u)) 0 Map.empty)
                        , (dataName, DataDecl (Sort u) 0 (Map.singleton mkD (Pi Explicit fieldTy dataTy)))
                        ]
                }
        maxEnv =
            emptyGlobalEnv
                { globalDataDeclarations =
                    Map.fromList
                        [ (fieldName, DataDecl (Sort u) 0 Map.empty)
                        , (dataName, DataDecl (Sort (LevelMax u v)) 0 (Map.singleton mkD (Pi Explicit fieldTy dataTy)))
                        ]
                }
        propExemptEnv propLevel =
            let f13 = Identifier "F13"
                mkD2 = Identifier "MkD2"
             in emptyGlobalEnv
                    { globalDataDeclarations =
                        Map.fromList
                            [ (fieldName, DataDecl (Sort (LevelSucc u)) 0 Map.empty)
                            , (f13, DataDecl exhaustedSort 0 Map.empty)
                            , (dataName, DataDecl (Sort propLevel) 0 (Map.fromList [(mkD, Pi Explicit fieldTy dataTy), (mkD2, Pi Explicit (Global (DataRef f13)) dataTy)]))
                            ]
                    }
        nonProp13Env =
            emptyGlobalEnv
                { globalDataDeclarations =
                    Map.fromList
                        [ (fieldName, DataDecl exhaustedSort 0 Map.empty)
                        , (dataName, DataDecl typeSort 0 (Map.singleton mkD (Pi Explicit fieldTy dataTy)))
                        ]
                }
    assert (validateGlobalEnv tooLargeEnv == Left (ConstructorFieldUniverseTooLarge dataName mkD (LevelSucc u) u)) "field at u + 1 rejected in datatype at u"
    assert (validateGlobalEnv maxEnv == Right ()) "field at u accepted in datatype at max u v"
    assert (validateGlobalEnv (propExemptEnv LevelZero) == Right ()) "Prop datatype accepts u + 1 and 13-guard fields"
    assert (validateGlobalEnv (propExemptEnv (LevelIMax u LevelZero)) == Right ()) "Sort (imax u 0) datatype accepts u + 1 and 13-guard fields"
    assert (validateGlobalEnv nonProp13Env == Left (InvalidConstructorType dataName mkD LevelComparisonExhausted)) "13-guard field in non-Prop datatype propagates LevelComparisonExhausted"

-- | check mutual datatype group sort comparison, mismatches, and 13-guard failures.
testGroupSort :: IO ()
testGroupSort = do
    let u = paramLevel "u"
        first = Identifier "First"
        second = Identifier "Second"
        mkFirst = Identifier "MkFirst"
        mkSecond = Identifier "MkSecond"
        firstTy = Global (DataRef first)
        secondTy = Global (DataRef second)
        mutualEnv sortA sortB =
            emptyGlobalEnv
                { globalDataDeclarations =
                    Map.fromList
                        [ (first, DataDecl sortA 0 (Map.singleton mkFirst (Pi Explicit secondTy firstTy)))
                        , (second, DataDecl sortB 0 (Map.singleton mkSecond (Pi Explicit firstTy secondTy)))
                        ]
                }
        equivEnv = mutualEnv (Sort u) (Sort (LevelMax u LevelZero))
        mismatchEnv = mutualEnv (Sort (LevelSucc u)) Prop
        directMismatchEnv = mutualEnv (Sort u) (Sort (LevelSucc u))
        limitGroupEnv = mutualEnv (Sort oneLevel) exhaustedSort
        limitKindEnv = mutualEnv (jExhausted (typeAt 1) typeSort (Bound 0)) (Sort oneLevel)
    assert (groupFaults equivEnv [first, second] == Right []) "equivalent mutual group sorts succeed in groupFaults"
    assert (validateGlobalEnv equivEnv == Right ()) "equivalent mutual group sorts pass validateGlobalEnv"
    assert (groupFaults directMismatchEnv [first, second] == Right [GroupSortsDiffer first (Sort u) second (Sort (LevelSucc u))]) "distinct mutual sorts report GroupSortsDiffer"
    assert (validateGlobalEnv mismatchEnv == Left (UnevenDatatypeGroup (GroupSortsDiffer first (Sort (LevelSucc u)) second Prop))) "validateGlobalEnv reports UnevenDatatypeGroup for differing sorts"
    assert (groupFaults limitGroupEnv [first, second] == Left (second, LevelComparisonExhausted)) "13-guard group sort comparison fails with second member"
    assert (isLeft (validateGlobalEnv limitGroupEnv)) "validateGlobalEnv rejects 13-guard mutual group"
    assert (groupFaults limitKindEnv [first, second] == Left (first, LevelComparisonExhausted)) "13-guard kind reduction in groupFaults names offending member"
    assert (validateGlobalEnv limitKindEnv == Left (InvalidDataType first LevelComparisonExhausted)) "validateGlobalEnv reports InvalidDataType LevelComparisonExhausted"

-- | check mutual group non-fixed index universe fit and 13-guard failures.
testGroupFit :: IO ()
testGroupFit = do
    let u = paramLevel "u"
        v = paramLevel "v"
        name = Identifier "Nest"
        step = Identifier "Step"
        family = Global (DataRef name)
        at arg = Application Explicit family arg
        domain = Sort (LevelSucc u)
        resultSort = Sort (LevelSucc u)
        changed = Pi Explicit (Bound 0) (Bound 1)
        badDecl = DataDecl (Pi Explicit domain resultSort) 1 (Map.singleton step (Pi Explicit domain (Pi Explicit (at changed) (at (Bound 1)))))
        badEnv = emptyGlobalEnv{globalDataDeclarations = Map.singleton name badDecl}
        expectedFault = GroupIndexTooLarge name 0 (Sort (LevelSucc (LevelSucc u))) resultSort
    assert (groupFaults badEnv [name] == Right [expectedFault]) "non-fixed index at u + 2 in u + 1 reports GroupIndexTooLarge"
    assert (validateGlobalEnv badEnv == Left (UnevenDatatypeGroup expectedFault)) "validateGlobalEnv reports GroupIndexTooLarge"
    let tagName = Identifier "Tag"
        cName = Identifier "C"
        tagTy = Global (DataRef tagName)
        cCon = Global (ConstructorRef tagName cName)
        fitEnv tagLevel dataLevel =
            emptyGlobalEnv
                { globalDataDeclarations =
                    Map.fromList
                        [ (tagName, DataDecl (Sort tagLevel) 0 (Map.singleton cName tagTy))
                        , (name, DataDecl (Pi Explicit tagTy (Sort dataLevel)) 1 (Map.singleton step (Pi Explicit tagTy (Pi Explicit (at cCon) (at (Bound 1))))))
                        ]
                }
        controlMax = fitEnv u (LevelMax u v)
        controlProp = fitEnv (LevelMax oneLevel (guardsLevel 13)) (LevelIMax u LevelZero)
        limitIndex = fitEnv (LevelMax oneLevel (guardsLevel 13)) oneLevel
    assert (groupFaults controlMax [name] == Right []) "non-fixed index at u fits in max u v"
    assert (groupFaults controlProp [name] == Right []) "non-fixed 13-guard index fits in Sort (imax u 0)"
    assert (groupFaults limitIndex [name] == Left (name, LevelComparisonExhausted)) "13-guard non-fixed index fails in groupFaults"
    assert (validateGlobalEnv limitIndex == Left (InvalidDataType name LevelComparisonExhausted)) "13-guard non-fixed index fails in validateGlobalEnv"
    let proof13 = Identifier "proof13"
        prefix13Decl =
            DataDecl
                (Pi Explicit (Sort (LevelSucc oneLevel)) typeSort)
                1
                (Map.singleton step (Pi Explicit (Sort (LevelSucc oneLevel)) (Pi Explicit (at (jExhausted (typeAt 2) (Sort (LevelSucc oneLevel)) (Global (DefinitionRef proof13)))) (at (Bound 1)))))
        prefix13Env =
            emptyGlobalEnv
                { globalTypes = Map.singleton proof13 (applied Identity [Sort (LevelSucc oneLevel), Sort oneLevel, exhaustedSort])
                , globalDataDeclarations = Map.singleton name prefix13Decl
                }
    assert (groupFaults prefix13Env [name] == Left (name, LevelComparisonExhausted)) "13-guard comparison in commonPrefix propagates LevelComparisonExhausted"

-- | check trusted builtin datatype shapes and sort comparisons.
testBuiltinSort :: IO ()
testBuiltinSort = do
    let listName = Identifier "List"
        maybeName = Identifier "Maybe"
        literal = Literal (LitString "x")
    case (builtinDeclaration listName, builtinDeclaration maybeName) of
        (Just (_, listDecl), Just (_, maybeDecl)) -> do
            let equivSort = Pi Explicit (Sort (LevelMax oneLevel LevelZero)) (Sort oneLevel)
                equivEnv =
                    emptyGlobalEnv
                        { globalDataConstructorOrder = standardDataOrder
                        , globalDataDeclarations =
                            Map.fromList
                                [ (listName, listDecl{coreDataType = equivSort})
                                , (maybeName, maybeDecl{coreDataType = equivSort})
                                ]
                        }
                reversedList = equivEnv{globalDataConstructorOrder = Map.adjust reverse listName standardDataOrder}
                forgedEmpty = equivEnv{globalDataDeclarations = Map.insert listName listDecl{coreDataConstructors = Map.empty} (globalDataDeclarations equivEnv)}
                forgedNilType =
                    equivEnv
                        { globalDataDeclarations =
                            Map.insert
                                listName
                                listDecl{coreDataConstructors = Map.insert (Identifier "[]") (Pi Implicit Prop (Application Explicit (Global (DataRef listName)) (Bound 0))) (coreDataConstructors listDecl)}
                                (globalDataDeclarations equivEnv)
                        }
                wrongListSort sort = equivEnv{globalDataDeclarations = Map.insert listName listDecl{coreDataType = Pi Explicit typeSort sort} (globalDataDeclarations equivEnv)}
                wrongMaybeSort = equivEnv{globalDataDeclarations = Map.insert maybeName maybeDecl{coreDataType = Pi Explicit typeSort Prop} (globalDataDeclarations equivEnv)}
                exhaustedList = equivEnv{globalDataDeclarations = Map.insert listName listDecl{coreDataType = Pi Explicit (Sort (LevelMax oneLevel (guardsLevel 13))) (Sort oneLevel)} (globalDataDeclarations equivEnv)}
            assert (isRight (infer equivEnv [] literal)) "equivalent List sort accepts string literal"
            assert (isRight (infer equivEnv [] (PrimitiveOp AST.StringIndex))) "equivalent List and Maybe sorts accept StringIndex"
            assert (infer reversedList [] literal == Left (NonstandardData listName)) "List with reversed constructors rejected"
            assert (infer forgedEmpty [] literal == Left (NonstandardData listName)) "forged List with empty constructors rejected"
            assert (infer forgedNilType [] literal == Left (NonstandardData listName)) "forged List constructor type rejected"
            assert (infer (wrongListSort Prop) [] literal == Left (NonstandardData listName)) "List in Prop rejected"
            assert (infer (wrongListSort (typeAt 1)) [] literal == Left (NonstandardData listName)) "List in Type 1 rejected"
            assert (infer wrongMaybeSort [] (PrimitiveOp AST.StringIndex) == Left (NonstandardData maybeName)) "Maybe in Prop rejected"
            assert (infer exhaustedList [] literal == Left LevelComparisonExhausted) "13-guard List sort propagates LevelComparisonExhausted"
        _ -> assert False "missing builtin List or Maybe declaration"

-- | check universe lowering, core-to-surface conversion, symbolic sort refusal, and limit propagation.
testLowerLevels :: IO ()
testLowerLevels = do
    let u = paramLevel "u"
    assert (lowerTerm [] (AST.Universe PropLevel) == Right Prop) "PropLevel lowers to Prop"
    assert (lowerTerm [] (AST.Universe TypeLevel) == Right typeSort) "TypeLevel lowers to Type 0"
    assert (lowerTerm [] (AST.Universe (UFixed 2)) == Right (typeAt 1)) "UFixed 2 lowers to Type 1"
    assert (lowerTerm [] (AST.Universe (UFixed 100000001)) == Right (typeAt 100000000)) "UFixed 100000001 lowers to Type 100000000"
    assert (coreToSurface Set.empty [] Prop == AST.Hole (Just (Identifier "Prop"))) "Prop reverses to Prop hole"
    assert (coreToSurface Set.empty [] typeSort == AST.Universe (UFixed 1)) "Type 0 reverses to UFixed 1"
    assert (coreToSurface Set.empty [] (typeAt 1) == AST.Universe (UFixed 2)) "Type 1 reverses to UFixed 2"
    assert (coreToSurface Set.empty [] (typeAt 100000000) == AST.Universe (UFixed 100000001)) "Type 100000000 reverses to UFixed 100000001"
    let badUniverses = [UFixed (-1), UVar 0, UMax (UFixed 1) (UFixed 2), USucc (UFixed 1)]
    assert (all (\lvl -> case lowerTerm [] (AST.Universe lvl) of Left (UnsupportedUniverse _) -> True; _ -> False) badUniverses) "negative and symbolic surface universes fail lowering"
    let unitName = Identifier "Unit"
        tagName = Identifier "Tag"
        mkTagName = Identifier "MkTag"
        xName = Identifier "x"
    statements <- orFail "lower test parse" (parseProgram "data Unit :: Type where\n    Unit :: Unit\n\ndata Tag :: Type -> Type where\n    MkTag :: Tag Unit\n")
    (ctxBase, _, _) <- orFail "lower test check" (checkStatements emptyContext statements)
    let symName = Identifier "sym"
        tName = Identifier "t"
        yName = Identifier "y"
        arg13Name = Identifier "arg13"
        stuck13Name = Identifier "stuck13"
        proof13Name = Identifier "proof13"
        ctxWithMatch = extendContextType xName (AST.Application Explicit (AST.Variable tagName) (AST.Variable unitName)) ctxBase
        ctxWithDepMatch =
            extendContextType xName (AST.Application Explicit (AST.Variable tagName) (AST.Variable tName))
                (extendContextType tName (AST.Universe TypeLevel) ctxBase)
        ctxWithSym =
            extendContextType symName (AST.Universe TypeLevel)
                (extendContextType arg13Name (AST.Universe TypeLevel) ctxBase)
        coreEnv =
            emptyGlobalEnv
                { globalTypes =
                    Map.fromList
                        [ (symName, Sort u)
                        , (arg13Name, exhaustedSort)
                        , (proof13Name, applied Identity [Sort (LevelSucc oneLevel), Sort oneLevel, exhaustedSort])
                        , (stuck13Name, typeSort)
                        ]
                , globalDefinitions =
                    Map.fromList
                        [ (stuck13Name, jExhausted (typeAt 1) typeSort (Global (DefinitionRef proof13Name)))
                        ]
                , globalDataDeclarations =
                    Map.fromList
                        [ (unitName, DataDecl (Sort u) 0 (Map.singleton unitName (Global (DataRef unitName))))
                        , (tagName, DataDecl (Pi Explicit (Sort u) typeSort) 0 (Map.singleton mkTagName (Application Explicit (Global (DataRef tagName)) (Global (DataRef unitName)))))
                        ]
                }
    assert (lowerCheckedTermIn coreEnv ctxBase [] (Just (Sort u)) (AST.Variable unitName) == Right (Global (DataRef unitName))) "Sort u expected selects TypeMode for ambiguous Unit"
    assert (lowerCheckedTermIn coreEnv ctxBase [] (Just (Global (DataRef unitName))) (AST.Variable unitName) == Right (Global (ConstructorRef unitName unitName))) "DataRef expected selects ValueMode for ambiguous Unit"
    let tagCase = AST.Case (AST.Variable xName) Nothing [AST.CaseBranch (AST.PatCon mkTagName []) [AST.GuardedRhs [] (AST.Variable unitName)] []]
        expectedCase = Case (Bound 0) (Lambda Explicit (Sort u) (Lambda Explicit (Application Explicit (Global (DataRef tagName)) (Bound 0)) (Global (DataRef unitName)))) [ConstructorAlt (ConstructorRef tagName mkTagName) 0 (Global (ConstructorRef unitName unitName))]
        depTagCase = AST.Case (AST.Variable xName) Nothing [AST.CaseBranch (AST.PatCon mkTagName []) [AST.GuardedRhs [] (AST.Lambda Explicit yName Nothing (AST.Variable yName))] []]
        expectedDepCase =
            Case
                (Bound 0)
                (Lambda Explicit (Sort u) (Lambda Explicit (Application Explicit (Global (DataRef tagName)) (Bound 0)) (Pi Explicit (Bound 1) (Bound 2))))
                [ConstructorAlt (ConstructorRef tagName mkTagName) 0 (Lambda Explicit (Global (DataRef unitName)) (Bound 0))]
    assert (lowerCheckedTermIn coreEnv ctxWithMatch [xName] (Just (Global (DataRef unitName))) tagCase == Right expectedCase) "dependent match with Sort u index lowers index in TypeMode"
    assert (lowerCheckedTermIn coreEnv ctxWithDepMatch [xName, tName] (Just (Pi Explicit (Bound 1) (Bound 2))) depTagCase == Right expectedDepCase) "dependent match with Sort u index lowers branch expectation in TypeMode"
    let untypedLam = AST.Lambda Explicit xName Nothing (AST.Variable xName)
        untypedLet = AST.Let (Identifier "y") Nothing (AST.Variable symName) (AST.Variable (Identifier "y"))
    assert (lowerCheckedTermIn coreEnv ctxBase [] (Just (Pi Explicit (Sort u) (Sort u))) untypedLam == Left (UnsupportedCoreSort u)) "untyped lambda refuses symbolic Sort u"
    assert (lowerCheckedTermIn coreEnv ctxWithSym [] Nothing untypedLet == Left (UnsupportedCoreSort u)) "untyped let refuses symbolic Sort u"
    assert (lowerCheckedTermIn coreEnv ctxBase [] (Just (Global (DefinitionRef stuck13Name))) (AST.Variable unitName) == Left CoreLevelComparisonExhausted) "whnfChecked propagates 13-guard limit"
    let let13 = AST.Let xName Nothing (AST.Application Explicit (AST.Lambda Explicit (Identifier "z") (Just (AST.Universe (UFixed 2))) (AST.Variable unitName)) (AST.Variable arg13Name)) (AST.Variable xName)
    assert (lowerCheckedTermIn coreEnv ctxWithSym [] Nothing let13 == Left CoreLevelComparisonExhausted) "inferCoreChecked propagates 13-guard limit"
    let inPlace13 =
            AST.Application
                Explicit
                (AST.Lambda Explicit xName (Just (AST.Variable unitName))
                    (AST.Case (AST.Variable xName) Nothing
                        [AST.CaseBranch (AST.PatCon unitName [])
                            [AST.GuardedRhs [] (AST.Application Explicit (AST.Lambda Explicit (Identifier "z") (Just (AST.Universe (UFixed 2))) (AST.Variable unitName)) (AST.Variable arg13Name))]
                            []]))
                (AST.Variable unitName)
    assert (lowerCheckedTermIn coreEnv ctxWithSym [] (Just (Global (DataRef unitName))) inPlace13 == Left CoreLevelComparisonExhausted) "needsIndexEquationChecked propagates 13-guard limit"
    assert (lowerCheckedTermIn coreEnv ctxBase [] (Just (Pi Explicit typeSort typeSort)) untypedLam == Right (Lambda Explicit typeSort (Bound 0))) "closed untyped lambda lowers cleanly"

-- | check J and QuotientLift across target universes and limit propagation in motiveResultSort.
testJQuotLevels :: IO ()
testJQuotLevels = do
    let u = paramLevel "u"
        v = paramLevel "v"
        aName = Identifier "A"
        xName = Identifier "x"
        pName = Identifier "P"
        pProofName = Identifier "pProof"
        unitName = Identifier "Unit"
        mkUnitName = Identifier "MkUnit"
        valVName = Identifier "ValV"
        valVConName = Identifier "valV"
        m13Name = Identifier "m13"
        m13CodomainName = Identifier "m13Codomain"
        motiveTy13Name = Identifier "motiveTy13"
        proof13Name = Identifier "proof13"
        aTy = Global (DataRef aName)
        xVal = Global (DefinitionRef xName)
        pProp = Global (DataRef pName)
        pProof = Global (DefinitionRef pProofName)
        unitTy = Global (DataRef unitName)
        mkUnit = Global (ConstructorRef unitName mkUnitName)
        valVTy = Global (DataRef valVName)
        valV = Global (DefinitionRef valVConName)
        env =
            emptyGlobalEnv
                { globalTypes =
                    Map.fromList
                        [ (xName, aTy)
                        , (pProofName, pProp)
                        , (valVConName, valVTy)
                        , (proof13Name, applied Identity [Sort (LevelSucc oneLevel), Sort oneLevel, exhaustedSort])
                        , (m13Name, Global (DefinitionRef motiveTy13Name))
                        , (m13CodomainName, Pi Explicit unitTy (Pi Explicit (applied Identity [unitTy, mkUnit, Bound 0]) (jExhausted (typeAt 1) typeSort (Global (DefinitionRef proof13Name)))))
                        , (motiveTy13Name, typeSort)
                        ]
                , globalDefinitions =
                    Map.fromList
                        [ (motiveTy13Name, jExhausted (typeAt 1) typeSort (Global (DefinitionRef proof13Name)))
                        ]
                , globalDataDeclarations =
                    Map.fromList
                        [ (aName, DataDecl (Sort u) 0 Map.empty)
                        , (pName, DataDecl Prop 0 Map.empty)
                        , (unitName, DataDecl typeSort 0 (Map.singleton mkUnitName unitTy))
                        , (valVName, DataDecl (Sort v) 0 Map.empty)
                        ]
                }
        jWithMotive target base =
            applied J [aTy, xVal, Lambda Explicit aTy (Lambda Explicit (applied Identity [aTy, xVal, Bound 0]) target), base, xVal, applied Reflexivity [aTy, xVal]]
    assert (check env [] (jWithMotive pProp pProof) pProp == Right ()) "J eliminates into Prop"
    assert (check env [] (jWithMotive unitTy mkUnit) unitTy == Right ()) "J eliminates into Type"
    assert (check env [] (jWithMotive valVTy valV) valVTy == Right ()) "J eliminates into Sort v"
    let badMotiveJ = applied J [aTy, xVal, Lambda Explicit unitTy (Lambda Explicit (applied Identity [aTy, xVal, xVal]) unitTy), mkUnit, xVal, applied Reflexivity [aTy, xVal]]
    assert (case infer env [] badMotiveJ of Left (TypeMismatch _ _) -> True; _ -> False) "J rejects mismatched motive domain"
    let rel = Lambda Explicit aTy (Lambda Explicit aTy pProp)
        elemQ = applied (Quotient AST.QuotientMake) [aTy, rel, xVal]
        liftInto target base =
            let func = Lambda Explicit aTy base
                resp = Lambda Explicit aTy (Lambda Explicit aTy (Lambda Explicit (applied rel [Bound 1, Bound 0]) (applied Reflexivity [target, base])))
             in applied (Quotient AST.QuotientLift) [aTy, rel, target, func, resp, elemQ]
    assert (infer env [] (liftInto pProp pProof) == Right pProp) "QuotientLift targets Prop"
    assert (infer env [] (liftInto unitTy mkUnit) == Right unitTy) "QuotientLift targets Type"
    assert (infer env [] (liftInto valVTy valV) == Right valVTy) "QuotientLift targets Sort v"
    let badTargetLift = applied (Quotient AST.QuotientLift) [aTy, rel, xVal]
    assert (case infer env [] badTargetLift of Left (ExpectedSort _) -> True; _ -> False) "QuotientLift rejects non-sort target"
    assert (infer env [] (applied J [aTy, xVal, Global (DefinitionRef m13Name)]) == Left LevelComparisonExhausted) "motiveResultSort propagates 13-guard exhaustion"
    assert (infer env [] (applied J [aTy, xVal, Global (DefinitionRef m13CodomainName)]) == Left LevelComparisonExhausted) "motiveResultSort propagates 13-guard exhaustion before domain mismatch"

-- | check closedness of core terms and run-fact validation with 13-guard exhaustion.
testClosedLevels :: IO ()
testClosedLevels = do
    let u = paramLevel "u"
        boolName = Identifier "Bool"
        trueName = Identifier "True"
        falseName = Identifier "False"
        boolTy = Global (DataRef boolName)
        trueTerm = Global (ConstructorRef boolName trueName)
        boolDecl = DataDecl typeSort 0 (Map.fromList [(falseName, boolTy), (trueName, boolTy)])
        baseEnv = emptyGlobalEnv{globalDataConstructorOrder = standardDataOrder, globalDataDeclarations = Map.singleton boolName boolDecl}
        goodFactName = Identifier "goodFact"
        goodEnv = baseEnv{globalRunFacts = Map.singleton goodFactName trueTerm}
    assert (isClosedCore trueTerm) "Bool True is closed core"
    assert (infer goodEnv [] (ByRun trueTerm) == Right (applied Identity [boolTy, trueTerm, trueTerm])) "closed ByRun infers identity"
    assert (validateGlobalEnv goodEnv == Right ()) "valid closed run fact validates"
    let sortFact = Application Explicit (Lambda Explicit (Sort u) trueTerm) (Sort u)
        sortFactEnv = baseEnv{globalRunFacts = Map.singleton (Identifier "badFact") sortFact}
    assert (Set.null (freeIndices sortFact)) "embedded Sort u has zero free term indices"
    assert (not (isClosedCore sortFact)) "embedded Sort u is not closed core"
    assert (infer baseEnv [] (ByRun sortFact) == Left (ByRunNotClosed sortFact)) "ByRun rejects embedded Sort u"
    assert (validateGlobalEnv sortFactEnv == Left (InvalidRunFact (Identifier "badFact") (ByRunNotClosed sortFact))) "validateGlobalEnv rejects run fact with Sort u"
    let openConcrete = Lambda Explicit Prop (Bound 1)
    assert (not (Set.null (freeIndices openConcrete))) "open term has non-empty free indices"
    assert (not (isClosedCore openConcrete)) "open term with concrete sort is not closed core"
    let boom13Name = Identifier "boom13"
        proof13Name = Identifier "proof13"
        fact13Name = Identifier "fact13"
        loopName = Identifier "loop"
        factLoopName = Identifier "factLoop"
        boomRef = Global (DefinitionRef boom13Name)
        env13 =
            baseEnv
                { globalTypes =
                    Map.fromList
                        [ (boom13Name, boolTy)
                        , (proof13Name, applied Identity [Sort (LevelSucc oneLevel), Sort oneLevel, exhaustedSort])
                        ]
                , globalDefinitions = Map.singleton boom13Name (jExhausted boolTy trueTerm (Global (DefinitionRef proof13Name)))
                , globalRunFacts = Map.singleton fact13Name boomRef
                }
        envLoop =
            baseEnv
                { globalTypes = Map.singleton loopName boolTy
                , globalDefinitions = Map.singleton loopName (Global (DefinitionRef loopName))
                , globalRunFacts = Map.singleton factLoopName (Global (DefinitionRef loopName))
                }
    assert (isClosedCore boomRef) "global reference to 13-guard definition is syntactically closed"
    assert (InvalidRunFact fact13Name LevelComparisonExhausted `elem` collectGlobalEnvErrors env13) "runFactErrors reports LevelComparisonExhausted"
    assert (isLeft (validateGlobalEnv env13)) "validateGlobalEnv refuses 13-guard run fact"
    assert (null [err | err@InvalidRunFact{} <- collectGlobalEnvErrors envLoop]) "runFactErrors still tolerates ConversionFuelExhausted"

-- | check that term passes, lifting, and dictionary rewriting preserve Sort u verbatim.
testPassLevels :: IO ()
testPassLevels = do
    let u = paramLevel "u"
        v = paramLevel "v"
        sortU = Sort u
        sortV = Sort v
        nested =
            Let sortU (Bound 0) $
                Pi Explicit sortU $
                    Lambda Explicit sortU $
                        Case (Bound 0) (Lambda Explicit sortU sortU) [DefaultAlt (Bound 3)]
        expectedShifted =
            Let sortU (Bound 2) $
                Pi Explicit sortU $
                    Lambda Explicit sortU $
                        Case (Bound 0) (Lambda Explicit sortU sortU) [DefaultAlt (Bound 5)]
        expectedSubst =
            Let sortU typeSort $
                Pi Explicit sortU $
                    Lambda Explicit sortU $
                        Case (Bound 0) (Lambda Explicit sortU sortU) [DefaultAlt typeSort]
    assert (shift 2 0 nested == expectedShifted) "shift preserves Sort u in Let, Pi, Lambda, Case"
    assert (substituteTop typeSort nested == expectedSubst) "substituteTop preserves Sort u in Let, Pi, Lambda, Case"
    let scopeFor sort = [Just (Pi Explicit sort sort)]
        memberTypeFor sort = Pi Explicit sort sort
        memberBodyFor sort = Lambda Explicit sort (Application Explicit (Bound 1) (Application Explicit (Bound 2) (Bound 0)))
        goName = Identifier "go"
    case (localGroup (scopeFor sortU) [(memberTypeFor sortU, memberBodyFor sortU)], localGroup (scopeFor sortV) [(memberTypeFor sortV, memberBodyFor sortV)]) of
        (Just (captured, groupU), Just (_, groupV)) -> do
            assert (captured == [0]) "localGroup captures outer variable"
            assert (groupU == groupU && groupU /= groupV) "LocalGroup equality distinguishes Sort u and Sort v"
            let expectedLiftedType = Pi Explicit (Pi Explicit sortU sortU) (Pi Explicit sortU sortU)
                expectedLiftedBody = Lambda Explicit (Pi Explicit sortU sortU) (Lambda Explicit sortU (Application Explicit (Application Explicit (Global (DefinitionRef goName)) (Bound 1)) (Application Explicit (Bound 1) (Bound 0))))
            assert (liftedDefinitions [goName] groupU == [(goName, expectedLiftedType, expectedLiftedBody)]) "liftedDefinitions retains exact Sort u"
        _ -> assert False "localGroup unexpectedly failed"
    let dictName = Identifier "Dict"
        mkDictName = Identifier "MkDict"
        projName = Identifier "proj"
        instName = Identifier "inst"
        useName = Identifier "useInst"
        dictApp arg = Application Explicit (Global (DataRef dictName)) arg
        dictDecl = DataDecl (Pi Explicit sortU typeSort) 1 (Map.singleton mkDictName (Pi Explicit sortU (Pi Explicit (Pi Explicit (Bound 0) (Bound 1)) (dictApp (Bound 1)))))
        projDef = Lambda Explicit sortU (Lambda Explicit (dictApp (Bound 0)) (Case (Bound 0) (Lambda Explicit (dictApp (Bound 1)) (Pi Explicit (Bound 2) (Bound 3))) [ConstructorAlt (ConstructorRef dictName mkDictName) 1 (Bound 0)]))
        instDef = Lambda Explicit sortU (applied (Global (ConstructorRef dictName mkDictName)) [Bound 0, Lambda Explicit (Bound 0) (Bound 0)])
        useDef = Lambda Explicit sortU (applied (Global (DefinitionRef projName)) [Bound 0, Application Explicit (Global (DefinitionRef instName)) (Bound 0)])
        dictEnv =
            emptyGlobalEnv
                { globalDataDeclarations = Map.singleton dictName dictDecl
                , globalDefinitions = Map.fromList [(projName, projDef), (instName, instDef), (useName, useDef)]
                }
        analysed = analysedDefinitions dictEnv
        liftedFieldName = Identifier "inst#field0"
    assert (Map.lookup liftedFieldName analysed == Just (Lambda Explicit sortU (Lambda Explicit (Bound 0) (Bound 0)))) "analysedDefinitions retains Sort u on lifted dictionary field"
    assert (Map.lookup useName analysed == Just (Lambda Explicit sortU (Application Explicit (Global (DefinitionRef liftedFieldName)) (Bound 0)))) "analysedDefinitions rewrites projection while retaining Sort u"

-- | check gate enforcement on surface contexts and CoreFinding classification of decision limits.
testGateLevels :: IO ()
testGateLevels = do
    statements <- orFail "gate parse" (parseProgram "uHold :: Type 1\nuHold = Type\n")
    (ctx, _, _) <- orFail "gate check" (checkStatements emptyContext statements)
    assert (verifyModuleContext [] ctx == Right ()) "valid no-Prop universe definition passes gate"
    assert (verifyExpression [] ctx (AST.Universe TypeLevel) (AST.Universe (UFixed 2)) == Right ()) "valid universe expression passes gate"
    let wrongCtx = ctx{contextTypes = Map.insert (Identifier "uHold") (AST.Universe TypeLevel) (contextTypes ctx)}
    assert (isLeft (verifyModuleContext [] wrongCtx)) "wrong sort in contextTypes fails gate"
    assert (isLeft (verifyExpression [] ctx (AST.Universe TypeLevel) (AST.Universe TypeLevel))) "wrong sort in verifyExpression fails gate"
    let natName = Identifier "Nat"
        zero = Global (ConstructorRef natName (Identifier "Zero"))
        successor = Global (ConstructorRef natName (Identifier "Succ"))
        rightEndpoint = Application Explicit successor zero
        natType = Global (DataRef natName)
        equalProofType = applied Identity [natType, zero, zero]
        openProofType = applied Identity [natType, zero, rightEndpoint]
        openName = Identifier "OpenSort"
        openResult =
            Case
                (Bound 0)
                (Lambda Explicit natType (Lambda Explicit (applied Identity [natType, zero, Bound 0]) (Sort LevelZero)))
                [ReflAlt (Sort LevelZero)]
        openDeclaration = DataDecl (Pi Explicit openProofType openResult) 1 Map.empty
        natDeclaration = maybe (DataDecl typeSort 0 Map.empty) snd (builtinDeclaration natName)
        openEnvironment =
            emptyGlobalEnv
                { globalDataDeclarations = Map.fromList [(natName, natDeclaration), (openName, openDeclaration)]
                }
    assert
        (validatePropElimination (caseOps openEnvironment) openEnvironment [equalProofType] openName == Left (ExpectedSort openResult))
        "the prop guard does not renormalize an opened result sort in the outer scope"
    let fName = Identifier "f"
        lowerLimitFinding = lowerFinding (Set.fromList [0 .. 10]) (Just fName) CoreLevelComparisonExhausted
        renderedLimit = renderFinding lowerLimitFinding
    assert (not (findingIsGoal lowerLimitFinding)) "CoreLevelComparisonExhausted is never a reported goal"
    assert ("decision limit" `Text.isInfixOf` renderedLimit) "rendered CoreLevelComparisonExhausted mentions decision limit"
    assert (not ("cannot read" `Text.isInfixOf` renderedLimit)) "rendered CoreLevelComparisonExhausted does not say cannot read"
    let limitValidations =
            [ InvalidGlobalType fName LevelComparisonExhausted
            , InvalidGlobalDefinition fName LevelComparisonExhausted
            , InvalidDataType fName LevelComparisonExhausted
            , InvalidConstructorType fName fName LevelComparisonExhausted
            , InvalidPartialWitness fName LevelComparisonExhausted
            , InvalidPartialBody fName LevelComparisonExhausted
            , InvalidRunFact fName LevelComparisonExhausted
            ]
    assert (all (not . findingIsGoal . validationFinding) limitValidations) "all 7 ValidationError wrappers with LevelComparisonExhausted stop the gate"
    assert (not (findingIsGoal (coreErrorFinding LevelComparisonExhausted))) "coreErrorFinding LevelComparisonExhausted stops the gate"
    let helperName = Identifier "helper"
        limitErr = InvalidGlobalDefinition fName LevelComparisonExhausted
        unreadExplained = explainUnread (Set.singleton helperName) limitErr (validationFinding limitErr)
    assert (not ("cannot read" `Text.isInfixOf` findingMessage unreadExplained)) "explainUnread does not label level decision limit as unread"

-- | check human-readable error explanations for universe level errors and limits.
testErrorLevels :: IO ()
testErrorLevels = do
    let u = paramLevel "u"
        v = paramLevel "v"
        fName = Identifier "f"
        coreLimitText = explainCoreError LevelComparisonExhausted
        fuelText = explainCoreError ConversionFuelExhausted
        mismatchText = explainCoreError (TypeMismatch (Sort u) (Sort (LevelSucc u)))
    assert ("decision limit" `Text.isInfixOf` coreLimitText) "explainCoreError LevelComparisonExhausted mentions decision limit"
    assert (coreLimitText /= fuelText) "LevelComparisonExhausted explanation differs from ConversionFuelExhausted"
    assert (coreLimitText /= mismatchText) "LevelComparisonExhausted explanation differs from TypeMismatch"
    assert (not ("LevelComparisonExhausted" `Text.isInfixOf` coreLimitText || "LevelDecisionLimit" `Text.isInfixOf` coreLimitText)) "explainCoreError hides internal constructor names"
    let valLimitText = explainValidationError (InvalidGlobalDefinition fName LevelComparisonExhausted)
        valFuelText = explainValidationError (InvalidGlobalDefinition fName ConversionFuelExhausted)
    assert ("could not finish checking" `Text.isInfixOf` valLimitText && "the definition 'f'" `Text.isInfixOf` valLimitText && "decision limit" `Text.isInfixOf` valLimitText) "explainValidationError names definition and decision limit"
    assert (valLimitText /= valFuelText) "validation level limit differs from conversion fuel limit"
    let lowerLimitText = explainLowerError CoreLevelComparisonExhausted
    assert ("decision limit" `Text.isInfixOf` lowerLimitText && not ("cannot read" `Text.isInfixOf` lowerLimitText)) "explainLowerError CoreLevelComparisonExhausted mentions decision limit without cannot read"
    let fieldTooLargeText = explainValidationError (ConstructorFieldUniverseTooLarge (Identifier "D") (Identifier "MkD") (LevelSucc u) u)
    assert ("Sort (u + 1)" `Text.isInfixOf` fieldTooLargeText && "Sort u" `Text.isInfixOf` fieldTooLargeText) "ConstructorFieldUniverseTooLarge formats sorts"
    assert (not (any (`Text.isInfixOf` fieldTooLargeText) ["Prop", "LevelParameter", "Identifier"])) "ConstructorFieldUniverseTooLarge hides internal names and Prop"
    let unsupSortText = explainLowerError (UnsupportedCoreSort (LevelMax u v))
    assert ("Sort (max u v)" `Text.isInfixOf` unsupSortText) "UnsupportedCoreSort formats Sort (max u v)"
    assert (not ("LevelMax" `Text.isInfixOf` unsupSortText || "Identifier" `Text.isInfixOf` unsupSortText)) "UnsupportedCoreSort hides internal names"
    assert ("Sort u" `Text.isInfixOf` mismatchText && "Sort (u + 1)" `Text.isInfixOf` mismatchText) "TypeMismatch formats Sort u and Sort (u + 1)"
