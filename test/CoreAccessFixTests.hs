{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-26
-- modified: 2026-12-26
module CoreAccessFixTests (testCoreAccessFix) where

import AST (AccessConstant (..), Identifier (..), Visibility (..))
import Core.Check (check, convertibleIn, infer, shift)
import Core.Error (CoreError (..))
import Core.Syntax (DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), emptyGlobalEnv, typeSort)
import Data.Either (isLeft, isRight)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import Support (assert)

{- | kernel rules for accessibility recursion and its unfolding equation:
signatures, dependent and higher-order uses, proof irrelevance, stuckness,
standard datatype validation, universe checks, and argument order.
-}
testCoreAccessFix :: IO ()
testCoreAccessFix = do
    testSignature
    testAcceptedUses
    testStandardAccCheck
    testSortChecks
    testEquationArgumentOrder

-- | the bare constants have the expected curried signatures over standard Acc and equal themselves.
testSignature :: IO ()
testSignature = do
    assert (isRight (infer env [] (Access AccessFix))) "Acc.fix is a typed constant"
    assert (infer env [] (Access AccessFix) == Right accessFixSignature) "Acc.fix has the expected curried signature"
    assert (isRight (infer env [] (Access AccessFixEq))) "Acc.fixEq is a typed constant"
    assert (infer env [] (Access AccessFixEq) == Right accessFixEqSignature) "Acc.fixEq has the expected curried signature"
    assert (convertibleIn env [] (Access AccessFix) (Access AccessFix) == Right True) "Acc.fix equals itself"
    assert (convertibleIn env [] (Access AccessFixEq) (Access AccessFixEq) == Right True) "Acc.fixEq equals itself"

-- | valid applications under binders, dependent motives, function motives, proof irrelevance, and stuckness.
testAcceptedUses :: IO ()
testAcceptedUses = do
    assert (infer env binderLocals (applyAll (Access AccessFix) [Bound 6, Bound 5, Bound 4, Bound 3, Bound 2, Bound 1]) == Right (apply (Bound 4) (Bound 2))) "Acc.fix infers under a binder"
    assert (infer env binderLocals (applyAll (Access AccessFixEq) [Bound 6, Bound 5, Bound 4, Bound 3, Bound 2, Bound 1, Bound 0]) == Right binderEqResult) "Acc.fixEq infers under a binder"
    assert (infer env [accNatZero] (applyAll (Access AccessFix) [natType, relTerm, famTerm, stepFamTerm, zero, Bound 0]) == Right (apply famTerm zero)) "Acc.fix supports a dependent result family"
    assert (infer env [kNatZeroTy, accNatZero] (applyAll (Access AccessFixEq) [natType, relTerm, famTerm, stepFamTerm, zero, Bound 1, Bound 0]) == Right famEqResult) "Acc.fixEq supports a dependent result family"
    assert (isRight (infer env [] (applyAll (Access AccessFix) [natType]))) "Acc.fix supports 1 partial argument"
    assert (isRight (infer env [] (applyAll (Access AccessFix) [natType, relTerm, funFamily]))) "Acc.fix supports 3 partial arguments"
    assert (isRight (infer env [] (applyAll (Access AccessFix) [natType, relTerm, funFamily, stepFun, zero]))) "Acc.fix supports 5 partial arguments"
    assert (check env [accNatZero] (applyAll (Access AccessFix) [natType, relTerm, funFamily, stepFun, zero, Bound 0]) (Pi Explicit natType natType) == Right ()) "Acc.fix with 6 arguments returns a function"
    assert (infer env [accNatZero] (apply (applyAll (Access AccessFix) [natType, relTerm, funFamily, stepFun, zero, Bound 0]) zero) == Right natType) "Acc.fix applied to 7 arguments applies the returned function"
    assert (convertibleIn env [accNatZero, accNatZero] (fixWith (Bound 0)) (fixWith (Bound 1)) == Right True) "Acc.fix is proof-irrelevant between distinct variables"
    assert (convertibleIn env [kNatZeroTy, accNatZero] (fixWith (Bound 1)) (fixWith introZero) == Right True) "Acc.fix is proof-irrelevant between a variable and AccIntro"
    assert (convertibleIn env [kNatZeroTy] (fixWith introZero) expandedZero == Right False) "Acc.fix never unfolds in conversion on AccIntro"
    assert (isRight (infer env [kNatZeroTy, accNatZero] eqCast)) "a cast along Acc.fixEq is well typed"
    assert (convertibleIn env [kNatZeroTy, accNatZero] eqCast zero == Right False) "Acc.fixEq does not contract a J cast when ends differ"
  where
    aTy = typeSort
    rTy = Pi Explicit (Bound 0) (Pi Explicit (Bound 1) Prop)
    cTy = Pi Explicit (Bound 1) typeSort
    fTy =
        Pi Explicit (Bound 2)
            $ Pi Explicit
                ( Pi Explicit (Bound 3)
                    $ Pi Explicit (apply (apply (Bound 3) (Bound 0)) (Bound 1))
                    $ apply (Bound 3) (Bound 1)
                )
            $ apply (Bound 2) (Bound 1)
    xTy = Bound 3
    hTy = accOf (Bound 4) (Bound 3) (Bound 0)
    kTy = Pi Explicit (Bound 5) (Pi Explicit (apply (apply (Bound 5) (Bound 0)) (Bound 2)) (accOf (Bound 7) (Bound 6) (Bound 1)))
    binderLocals = [kTy, hTy, xTy, fTy, cTy, rTy, aTy]
    binderEqResult = accessFixEqBody
    accNatZero = accOf natType relTerm zero
    kNatZeroTy = Pi Explicit natType (Pi Explicit (apply (apply relTerm (Bound 0)) zero) (accOf natType relTerm (Bound 1)))
    famEqResult =
        identityOf
            (apply famTerm zero)
            (applyAll (Access AccessFix) [natType, relTerm, famTerm, stepFamTerm, zero, Bound 1])
            ( apply
                (apply stepFamTerm zero)
                ( Lambda Explicit natType
                    $ Lambda Explicit (apply (apply relTerm (Bound 0)) zero)
                    $ applyAll (Access AccessFix) [natType, relTerm, famTerm, stepFamTerm, Bound 1, apply (apply (Bound 2) (Bound 1)) (Bound 0)]
                )
            )
    fixWith proofTerm = applyAll (Access AccessFix) [natType, relTerm, constNat, stepConstNat, zero, proofTerm]
    introZero =
        Application Explicit
            (Application Explicit (Application Implicit (Application Implicit accIntro natType) relTerm) zero)
            (Bound 0)
    expandedZero =
        apply
            (apply stepConstNat zero)
            ( Lambda Explicit natType
                $ Lambda Explicit (apply (apply relTerm (Bound 0)) zero)
                $ applyAll (Access AccessFix) [natType, relTerm, constNat, stepConstNat, Bound 1, apply (apply (Bound 2) (Bound 1)) (Bound 0)]
            )
    lhsCast = applyAll (Access AccessFix) [natType, relTerm, constNat, stepConstNat, zero, Bound 1]
    rhsCast =
        apply
            (apply stepConstNat zero)
            ( Lambda Explicit natType
                $ Lambda Explicit (apply (apply relTerm (Bound 0)) zero)
                $ applyAll (Access AccessFix) [natType, relTerm, constNat, stepConstNat, Bound 1, apply (apply (Bound 2) (Bound 1)) (Bound 0)]
            )
    eqProof = applyAll (Access AccessFixEq) [natType, relTerm, constNat, stepConstNat, zero, Bound 1, Bound 0]
    motiveCast = Lambda Explicit natType (Lambda Explicit (identityOf natType (shift 1 0 lhsCast) (Bound 0)) natType)
    eqCast = applyAll J [natType, lhsCast, motiveCast, zero, rhsCast, eqProof]

-- | both constants check Acc against its standard declaration and fail cleanly on any deviation.
testStandardAccCheck :: IO ()
testStandardAccCheck = do
    assert (isRight (infer env [] (Access AccessFix))) "control: standard Acc succeeds for Acc.fix"
    assert (isRight (infer env [] (Access AccessFixEq))) "control: standard Acc succeeds for Acc.fixEq"
    mapM_ checkBoth [noAccEnv, wrongParamCount, wrongParamType, missingRecField, reversedRelField, reversedFields, wrongOrder, extraConstructor, dataUniverse]
  where
    checkBoth (label, badEnv, expected) = do
        assert (infer badEnv [] (Access AccessFix) == Left expected) ("Acc.fix refuses " ++ label)
        assert (infer badEnv [] (Access AccessFixEq) == Left expected) ("Acc.fixEq refuses " ++ label)
    withAcc decl order =
        env
            { globalDataDeclarations = Map.insert (ident "Acc") decl (globalDataDeclarations env)
            , globalDataConstructorOrder = Map.insert (ident "Acc") order (globalDataConstructorOrder env)
            }
    noAccEnv =
        ( "missing Acc"
        , env
            { globalDataDeclarations = Map.delete (ident "Acc") (globalDataDeclarations env)
            , globalDataConstructorOrder = Map.delete (ident "Acc") (globalDataConstructorOrder env)
            }
        , UnboundGlobal (DataRef (ident "Acc"))
        )
    wrongParamCount =
        ( "wrong parameter count"
        , withAcc (accDecl{coreDataParameterCount = 1}) [ident "AccIntro"]
        , NonstandardData (ident "Acc")
        )
    wrongParamType =
        ( "wrong parameter type"
        , withAcc
            ( DataDecl
                (Pi Explicit typeSort (Pi Explicit (Pi Explicit (Bound 0) (Pi Explicit (Bound 1) typeSort)) (Pi Explicit (Bound 1) Prop)))
                2
                ( Map.singleton
                    (ident "AccIntro")
                    ( Pi Implicit typeSort
                        $ Pi Implicit (Pi Explicit (Bound 0) (Pi Explicit (Bound 1) typeSort))
                        $ Pi Explicit (Bound 1)
                        $ Pi Explicit
                            ( Pi Explicit (Bound 2)
                                $ Pi Explicit (apply (apply (Bound 2) (Bound 0)) (Bound 1))
                                $ accOf (Bound 4) (Bound 3) (Bound 1)
                            )
                        $ accOf (Bound 3) (Bound 2) (Bound 1)
                    )
                )
            )
            [ident "AccIntro"]
        , NonstandardData (ident "Acc")
        )
    missingRecField =
        ( "missing recursive field in AccIntro"
        , withAcc
            ( accDecl
                { coreDataConstructors =
                    Map.singleton
                        (ident "AccIntro")
                        ( Pi Implicit typeSort
                            $ Pi Implicit (Pi Explicit (Bound 0) (Pi Explicit (Bound 1) Prop))
                            $ Pi Explicit (Bound 1)
                            $ accOf (Bound 2) (Bound 1) (Bound 0)
                        )
                }
            )
            [ident "AccIntro"]
        , NonstandardData (ident "Acc")
        )
    reversedRelField =
        ( "reversed relation in AccIntro"
        , withAcc
            ( accDecl
                { coreDataConstructors =
                    Map.singleton
                        (ident "AccIntro")
                        ( Pi Implicit typeSort
                            $ Pi Implicit (Pi Explicit (Bound 0) (Pi Explicit (Bound 1) Prop))
                            $ Pi Explicit (Bound 1)
                            $ Pi Explicit
                                ( Pi Explicit (Bound 2)
                                    $ Pi Explicit (apply (apply (Bound 2) (Bound 1)) (Bound 0))
                                    $ accOf (Bound 4) (Bound 3) (Bound 1)
                                )
                            $ accOf (Bound 3) (Bound 2) (Bound 1)
                        )
                }
            )
            [ident "AccIntro"]
        , NonstandardData (ident "Acc")
        )
    reversedFields =
        ( "reversed field order in AccIntro"
        , withAcc
            ( accDecl
                { coreDataConstructors =
                    Map.singleton
                        (ident "AccIntro")
                        ( Pi Implicit typeSort
                            $ Pi Implicit (Pi Explicit (Bound 0) (Pi Explicit (Bound 1) Prop))
                            $ Pi Explicit
                                ( Pi Explicit (Bound 1)
                                    $ Pi Explicit (Bound 2)
                                    $ Pi Explicit (apply (apply (Bound 2) (Bound 1)) (Bound 0))
                                    $ accOf (Bound 4) (Bound 3) (Bound 2)
                                )
                            $ Pi Explicit (Bound 2)
                            $ accOf (Bound 3) (Bound 2) (Bound 0)
                        )
                }
            )
            [ident "AccIntro"]
        , NonstandardData (ident "Acc")
        )
    wrongOrder =
        ( "wrong constructor order"
        , withAcc accDecl []
        , NonstandardData (ident "Acc")
        )
    extraConstructor =
        ( "second constructor"
        , withAcc
            ( accDecl
                { coreDataConstructors =
                    Map.insert
                        (ident "Fake")
                        ( Pi Implicit typeSort
                            $ Pi Implicit (Pi Explicit (Bound 0) (Pi Explicit (Bound 1) Prop))
                            $ Pi Explicit (Bound 1)
                            $ accOf (Bound 2) (Bound 1) (Bound 0)
                        )
                        (coreDataConstructors accDecl)
                }
            )
            [ident "AccIntro", ident "Fake"]
        , NonstandardData (ident "Acc")
        )
    dataUniverse =
        ( "Acc declared in Type instead of Prop"
        , withAcc
            ( accDecl
                { coreDataType = Pi Explicit typeSort (Pi Explicit (Pi Explicit (Bound 0) (Pi Explicit (Bound 1) Prop)) (Pi Explicit (Bound 1) typeSort))
                }
            )
            [ident "AccIntro"]
        , NonstandardData (ident "Acc")
        )

-- | carrier and result family must live in the lowest Type universe, not Prop or Type 1.
testSortChecks :: IO ()
testSortChecks = do
    assert (isRight (infer env [] (applyAll (Access AccessFix) [natType, relTerm, constNat]))) "control: Nat and constant Nat family succeed for Acc.fix"
    assert (isRight (infer env [] (applyAll (Access AccessFixEq) [natType, relTerm, constNat]))) "control: Nat and constant Nat family succeed for Acc.fixEq"
    let propTerm = identityOf natType zero zero
        propFamily = Lambda Explicit natType propTerm
        type1Family = Lambda Explicit natType typeSort
    assert (isTypeMismatch (infer env [] (apply (Access AccessFix) propTerm))) "Acc.fix refuses a proposition as carrier"
    assert (isTypeMismatch (infer env [] (apply (Access AccessFixEq) propTerm))) "Acc.fixEq refuses a proposition as carrier"
    assert (isTypeMismatch (infer env [] (apply (Access AccessFix) typeSort))) "Acc.fix refuses Type 1 as carrier"
    assert (isTypeMismatch (infer env [] (apply (Access AccessFixEq) typeSort))) "Acc.fixEq refuses Type 1 as carrier"
    assert (isTypeMismatch (infer env [] (applyAll (Access AccessFix) [natType, relTerm, propFamily]))) "Acc.fix refuses a proposition family as motive"
    assert (isTypeMismatch (infer env [] (applyAll (Access AccessFixEq) [natType, relTerm, propFamily]))) "Acc.fixEq refuses a proposition family as motive"
    assert (isTypeMismatch (infer env [] (applyAll (Access AccessFix) [natType, relTerm, type1Family]))) "Acc.fix refuses a Type 1 family as motive"
    assert (isTypeMismatch (infer env [] (applyAll (Access AccessFixEq) [natType, relTerm, type1Family]))) "Acc.fixEq refuses a Type 1 family as motive"
  where
    isTypeMismatch result = case result of
        Left (TypeMismatch _ _) -> True
        _ -> False

-- | Acc.fixEq enforces the argument order of k, (h, k), and the sides of Id.
testEquationArgumentOrder :: IO ()
testEquationArgumentOrder = do
    let accNatZero = accOf natType relTerm zero
        kGoodTy = Pi Explicit natType (Pi Explicit (apply (apply relTerm (Bound 0)) zero) (accOf natType relTerm (Bound 1)))
        kSwappedTy = Pi Explicit natType (Pi Explicit (apply (apply relTerm zero) (Bound 0)) (accOf natType relTerm (Bound 1)))
        lhs = applyAll (Access AccessFix) [natType, relTerm, constNat, stepConstNat, zero, Bound 1]
        rhs =
            apply
                (apply stepConstNat zero)
                ( Lambda Explicit natType
                    $ Lambda Explicit (apply (apply relTerm (Bound 0)) zero)
                    $ applyAll (Access AccessFix) [natType, relTerm, constNat, stepConstNat, Bound 1, apply (apply (Bound 2) (Bound 1)) (Bound 0)]
                )
        goodEq = applyAll (Access AccessFixEq) [natType, relTerm, constNat, stepConstNat, zero, Bound 1, Bound 0]
        swappedHK = applyAll (Access AccessFixEq) [natType, relTerm, constNat, stepConstNat, zero, Bound 0, Bound 1]
    assert (check env [kGoodTy, accNatZero] goodEq (identityOf natType lhs rhs) == Right ()) "control: Acc.fixEq checks with correct order"
    assert (isLeft (infer env [kSwappedTy, accNatZero] goodEq)) "Acc.fixEq refuses k with swapped relation arguments"
    assert (isLeft (infer env [kGoodTy, accNatZero] swappedHK)) "Acc.fixEq refuses swapped h and k arguments"
    assert (isLeft (check env [kGoodTy, accNatZero] goodEq (identityOf natType rhs lhs))) "Acc.fixEq refuses reversed Id sides without symmetry"

-- | environment containing Nat, standard Acc, and abstract family/relation constants.
env :: GlobalEnv
env =
    emptyGlobalEnv
        { globalTypes =
            Map.fromList
                [ (ident "Rel", Pi Explicit natType (Pi Explicit natType Prop))
                , (ident "Fam", Pi Explicit natType typeSort)
                , (ident "stepFam", stepFamType)
                ]
        , globalDataDeclarations =
            Map.fromList
                [ (ident "Nat", natDecl)
                , (ident "Acc", accDecl)
                ]
        , globalDataConstructorOrder =
            Map.fromList
                [ (ident "Nat", [ident "Zero", ident "Succ"])
                , (ident "Acc", [ident "AccIntro"])
                ]
        }
  where
    stepFamType =
        Pi Explicit natType
            $ Pi Explicit
                ( Pi Explicit natType
                    $ Pi Explicit (apply (apply relTerm (Bound 0)) (Bound 1))
                    $ apply famTerm (Bound 1)
                )
            $ apply famTerm (Bound 1)

-- | standard natural numbers declaration.
natDecl :: DataDecl
natDecl =
    DataDecl
        typeSort
        0
        ( Map.fromList
            [ (ident "Zero", natType)
            , (ident "Succ", Pi Explicit natType natType)
            ]
        )

-- | standard accessibility declaration matching prelude.amb.
accDecl :: DataDecl
accDecl =
    DataDecl
        (Pi Explicit typeSort (Pi Explicit (Pi Explicit (Bound 0) (Pi Explicit (Bound 1) Prop)) (Pi Explicit (Bound 1) Prop)))
        2
        (Map.singleton (ident "AccIntro") accIntroType)

-- | type of the standard AccIntro constructor.
accIntroType :: Term
accIntroType =
    Pi Implicit typeSort
        $ Pi Implicit (Pi Explicit (Bound 0) (Pi Explicit (Bound 1) Prop))
        $ Pi Explicit (Bound 1)
        $ Pi Explicit
            ( Pi Explicit (Bound 2)
                $ Pi Explicit (apply (apply (Bound 2) (Bound 0)) (Bound 1))
                $ accOf (Bound 4) (Bound 3) (Bound 1)
            )
        $ accOf (Bound 3) (Bound 2) (Bound 1)

-- | build an identifier from a string.
ident :: String -> Identifier
ident = Identifier . Text.pack

-- | explicit application of one argument.
apply :: Term -> Term -> Term
apply = Application Explicit

-- | explicit application of a list of arguments.
applyAll :: Term -> [Term] -> Term
applyAll = foldl apply

-- | the Nat datatype term.
natType :: Term
natType = Global (DataRef (ident "Nat"))

-- | the Zero constructor term.
zero :: Term
zero = Global (ConstructorRef (ident "Nat") (ident "Zero"))

-- | the Acc datatype term.
accType :: Term
accType = Global (DataRef (ident "Acc"))

-- | Acc applied to carrier, relation, and element.
accOf :: Term -> Term -> Term -> Term
accOf carrier relation element = applyAll accType [carrier, relation, element]

-- | the AccIntro constructor term.
accIntro :: Term
accIntro = Global (ConstructorRef (ident "Acc") (ident "AccIntro"))

-- | abstract relation on Nat.
relTerm :: Term
relTerm = Global (DefinitionRef (ident "Rel"))

-- | abstract dependent family on Nat.
famTerm :: Term
famTerm = Global (DefinitionRef (ident "Fam"))

-- | abstract step function for Fam.
stepFamTerm :: Term
stepFamTerm = Global (DefinitionRef (ident "stepFam"))

-- | constant Nat family over Nat.
constNat :: Term
constNat = Lambda Explicit natType natType

-- | step function returning Zero over the constant Nat family.
stepConstNat :: Term
stepConstNat =
    Lambda Explicit natType
        $ Lambda Explicit (Pi Explicit natType (Pi Explicit (apply (apply relTerm (Bound 0)) (Bound 1)) natType))
        $ zero

-- | function family over Nat returning Nat -> Nat.
funFamily :: Term
funFamily = Lambda Explicit natType (Pi Explicit natType natType)

-- | step function returning the identity function on Nat.
stepFun :: Term
stepFun =
    Lambda Explicit natType
        $ Lambda Explicit (Pi Explicit natType (Pi Explicit (apply (apply relTerm (Bound 0)) (Bound 1)) (Pi Explicit natType natType)))
        $ Lambda Explicit natType (Bound 0)

-- | the identity type at a domain between two ends.
identityOf :: Term -> Term -> Term -> Term
identityOf domain left right = applyAll Identity [domain, left, right]

-- | expected curried signature of Acc.fix.
accessFixSignature :: Term
accessFixSignature =
    Pi Explicit typeSort
        $ Pi Explicit (Pi Explicit (Bound 0) (Pi Explicit (Bound 1) Prop))
        $ Pi Explicit (Pi Explicit (Bound 1) typeSort)
        $ Pi Explicit
            ( Pi Explicit (Bound 2)
                $ Pi Explicit
                    ( Pi Explicit (Bound 3)
                        $ Pi Explicit (apply (apply (Bound 3) (Bound 0)) (Bound 1))
                        $ apply (Bound 3) (Bound 1)
                    )
                $ apply (Bound 2) (Bound 1)
            )
        $ Pi Explicit (Bound 3)
        $ Pi Explicit (accOf (Bound 4) (Bound 3) (Bound 0))
        $ apply (Bound 3) (Bound 1)

-- | expected curried signature of Acc.fixEq.
accessFixEqSignature :: Term
accessFixEqSignature =
    Pi Explicit typeSort
        $ Pi Explicit (Pi Explicit (Bound 0) (Pi Explicit (Bound 1) Prop))
        $ Pi Explicit (Pi Explicit (Bound 1) typeSort)
        $ Pi Explicit
            ( Pi Explicit (Bound 2)
                $ Pi Explicit
                    ( Pi Explicit (Bound 3)
                        $ Pi Explicit (apply (apply (Bound 3) (Bound 0)) (Bound 1))
                        $ apply (Bound 3) (Bound 1)
                    )
                $ apply (Bound 2) (Bound 1)
            )
        $ Pi Explicit (Bound 3)
        $ Pi Explicit (accOf (Bound 4) (Bound 3) (Bound 0))
        $ Pi Explicit
            ( Pi Explicit (Bound 5)
                $ Pi Explicit (apply (apply (Bound 5) (Bound 0)) (Bound 2))
                $ accOf (Bound 7) (Bound 6) (Bound 1)
            )
        $ accessFixEqBody

-- | body of the Acc.fixEq signature under its seven binders.
accessFixEqBody :: Term
accessFixEqBody =
    identityOf
        (apply (Bound 4) (Bound 2))
        (applyAll (Access AccessFix) [Bound 6, Bound 5, Bound 4, Bound 3, Bound 2, Bound 1])
        ( apply
            (apply (Bound 3) (Bound 2))
            ( Lambda Explicit (Bound 6)
                $ Lambda Explicit (apply (apply (Bound 6) (Bound 0)) (Bound 3))
                $ applyAll
                    (Access AccessFix)
                    [Bound 8, Bound 7, Bound 6, Bound 5, Bound 1, apply (apply (Bound 2) (Bound 1)) (Bound 0)]
            )
        )
