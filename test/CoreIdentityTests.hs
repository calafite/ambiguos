{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-26
module CoreIdentityTests (testCoreIdentity) where

import AST (Identifier (..), Visibility (..))
import Core.Check (check, convertibleIn, infer, shift, weakHeadNormalize)
import Core.Error (CoreError (..))
import Core.Syntax (CaseAlt (..), DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), emptyGlobalEnv, typeAt, typeSort)
import Core.Validate (validateGlobalEnv)
import Data.Either (isLeft, isRight)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import Support (assert)

-- | the identity type lives in the proposition sort, its proofs are unique, and the path eliminator reduces on any proof whose ends agree.
testCoreIdentity :: IO ()
testCoreIdentity = do
    assert (validateGlobalEnv env == Right ()) "the identity fixture is a valid global environment"
    testIdentityIsProposition
    testUniqueProofs
    testEliminationUniverses
    testKLikeReduction
    testOpenCastsStayStuck
    testEmptyElimination
    testBudgetBoundsNestedReduction

-- | an identity type is a proposition at every sort its domain can have, and no longer a type.
testIdentityIsProposition :: IO ()
testIdentityIsProposition = do
    assert (infer env [] (identityOf natType zero zero) == Right Prop) "identity over numbers is a proposition"
    assert (infer env [] (identityOf typeSort natType natType) == Right Prop) "identity over a type universe is a proposition"
    assert (infer env [] (identityOf (typeAt 1) typeSort typeSort) == Right Prop) "identity over a higher universe is a proposition"
    assert (infer env [Bound 1, Bound 0, Prop] (identityOf (Bound 2) (Bound 1) (Bound 0)) == Right Prop) "identity over a proposition is a proposition"
    assert (infer env [] (Pi Explicit natType (identityOf natType (Bound 0) (Bound 0))) == Right Prop) "a product into an identity type is a proposition"
    assert (isLeft (check env [] (identityOf natType zero zero) typeSort)) "an identity type is not a type"
    assert (check env [] (identityOf natType zero zero) Prop == Right ()) "an identity type is a proposition"
    assert (check env [] (reflOf natType zero) (identityOf natType zero zero) == Right ()) "reflexivity proves an identity at numbers"
    assert (check env [] (reflOf typeSort natType) (identityOf typeSort natType natType) == Right ()) "reflexivity proves an identity at a universe"
    assert (isLeft (check env [] (reflOf natType zero) (identityOf natType zero (succ' zero)))) "reflexivity does not prove distinct numbers equal"
    assert (isLeft (infer env [] (Application Implicit Identity natType))) "the domain of the identity type is explicit"
    assert (isLeft (infer env [] (Application Explicit Identity zero))) "the first argument of the identity type is a type"

-- | any two proofs of one identity are definitionally equal, and proofs of different identities are not.
testUniqueProofs :: IO ()
testUniqueProofs = do
    let sameEnds = identityOf natType zero zero
        otherEnds = identityOf natType zero (succ' zero)
    assert (convertibleIn env [sameEnds, sameEnds] (Bound 0) (Bound 1) == Right True) "two stuck proofs of one identity are equal"
    assert (convertibleIn env [sameEnds] (Bound 0) (reflOf natType zero) == Right True) "a stuck proof equals reflexivity"
    assert (convertibleIn env [otherEnds, sameEnds] (Bound 0) (Bound 1) == Right False) "proofs of different identities are not equal"
    assert (convertibleIn env [sameEnds, sameEnds] (opaqueOf (Bound 0)) (opaqueOf (Bound 1)) == Right True) "an application ignores which identity proof it receives"

-- | the eliminator and the match on reflexivity produce a type, a proposition or a higher universe.
testEliminationUniverses :: IO ()
testEliminationUniverses = do
    let proof = Bound 0
        locals = [identityOf natType zero zero]
        intoType = pathJ natType zero (motiveOver natType zero natType) zero zero proof
        intoProposition = pathJ natType zero (motiveOver natType zero (identityOf natType zero (Bound 1))) (reflOf natType zero) zero proof
        intoHigher = pathJ natType zero (motiveOver natType zero typeSort) natType zero proof
        intoHighest = pathJ natType zero (motiveOver natType zero (typeAt 1)) typeSort zero proof
    assert (isRight (infer env locals intoType)) "the eliminator returns a type"
    assert (isRight (infer env locals intoProposition)) "the eliminator returns a proposition"
    assert (check env locals intoHigher typeSort == Right ()) "the eliminator returns a type of types"
    assert (check env locals intoHighest (typeAt 1) == Right ()) "the eliminator returns a type of a higher universe"
    assert (isLeft (infer env locals (pathJ natType zero (motiveOver natType zero natType) natType zero proof))) "the eliminator still checks its base case"
    assert (weakHeadNormalize env (pathJ natType zero (motiveOver natType zero typeSort) natType zero (reflOf natType zero)) == Right natType) "the eliminator reduces on reflexivity"
    let overUniverse = pathJ typeSort natType (Lambda Explicit typeSort (Lambda Explicit (identityOf typeSort natType (Bound 0)) (Bound 1))) zero unitType (Bound 0)
    assert (check env [identityOf typeSort natType unitType] overUniverse unitType == Right ()) "the eliminator moves a value along an identity between types"
    let matchOnProof = Case (Bound 0) (Lambda Explicit natType (Lambda Explicit (identityOf natType zero (Bound 0)) (typeAt 1))) [ReflAlt typeSort]
    assert (check env locals matchOnProof (typeAt 1) == Right ()) "a match on reflexivity returns a higher universe"

-- | a proof that is not reflexivity still reduces the eliminator and the match when its two ends agree.
testKLikeReduction :: IO ()
testKLikeReduction = do
    let five = succ' (succ' (succ' (succ' (succ' zero))))
        sameLocals = [identityOf natType (Bound 0) (Bound 0), natType]
        eliminator x y proof = pathJ natType x (Lambda Explicit natType (Lambda Explicit (identityOf natType (shift 1 0 x) (Bound 0)) natType)) five y proof
        matcherAt x = Case (Bound 0) (Lambda Explicit natType (Lambda Explicit (identityOf natType (shift 1 0 x) (Bound 0)) natType)) [ReflAlt five]
        differentLocals = [identityOf natType (Bound 1) (Bound 0), natType, natType]
    assert (convertibleIn env sameLocals (eliminator (Bound 1) (Bound 1) (Bound 0)) five == Right True) "a variable proof of a reflexive identity reduces the eliminator"
    assert (convertibleIn env sameLocals (matcherAt (Bound 1)) five == Right True) "a variable proof of a reflexive identity reduces the match"
    assert (convertibleIn env differentLocals (eliminator (Bound 2) (Bound 1) (Bound 0)) five == Right False) "a proof between two different variables does not reduce the eliminator"
    assert (convertibleIn env differentLocals (matcherAt (Bound 2)) five == Right False) "a proof between two different variables does not reduce the match"
    let beta = apply (Lambda Explicit natType (Bound 0)) (Bound 1)
    assert (convertibleIn env sameLocals (eliminator beta (Bound 1) (Bound 0)) five == Right True) "ends that agree after reduction reduce the eliminator"
    assert (isRight (infer env sameLocals (eliminator (Bound 1) (Bound 1) (Bound 0)))) "the reflexive eliminator is well typed"
    assert (check env sameLocals (reflOf natType five) (identityOf natType (eliminator (Bound 1) (Bound 1) (Bound 0)) five) == Right ()) "a term that reduces by the extra rule is checked at its reduct"

-- | an identity between two different types, or a different ends, never lets a value change type.
testOpenCastsStayStuck :: IO ()
testOpenCastsStayStuck = do
    let hypothesis = identityOf typeSort natType unitType
        cast = pathJ typeSort natType (Lambda Explicit typeSort (Lambda Explicit (identityOf typeSort natType (Bound 0)) (Bound 1))) zero unitType (Bound 0)
    assert (check env [hypothesis] cast unitType == Right ()) "a cast along an assumed identity has the target type"
    assert (isLeft (check env [hypothesis] cast natType)) "a cast along an assumed identity is not of the source type"
    assert (convertibleIn env [hypothesis] cast zero == Right False) "a cast along an assumed identity does not compute"
    assert (convertibleIn env [hypothesis] cast cast == Right True) "a cast equals itself"
    assert (convertibleIn env [hypothesis] (weakHeadOf cast) cast == Right True) "a cast stays in normal form"
  where
    weakHeadOf term = either (const term) id (weakHeadNormalize env term)

-- | the empty eliminator returns a value of any type, including a proof, and still needs a proof of the empty type.
testEmptyElimination :: IO ()
testEmptyElimination = do
    let claim = identityOf natType zero (succ' zero)
    assert (infer env [Void] (apply (apply Abort natType) (Bound 0)) == Right natType) "the empty eliminator returns a number"
    assert (infer env [Void] (apply (apply Abort claim) (Bound 0)) == Right claim) "the empty eliminator returns a proof"
    assert (isLeft (infer env [natType] (apply (apply Abort claim) (Bound 0)))) "the empty eliminator needs a proof of the empty type"
    assert (isLeft (infer env [Void] (apply (apply Abort zero) (Bound 0)))) "the empty eliminator needs a type, not a value"

-- | bounded conversion is used for stuck matches, and path elimination checks its motive before comparing ends.
testBudgetBoundsNestedReduction :: IO ()
testBudgetBoundsNestedReduction = do
    let selfApplied domain = apply (Lambda Explicit domain (apply (Bound 0) (Bound 0))) (Lambda Explicit domain (apply (Bound 0) (Bound 0)))
        omega = selfApplied natType
        otherOmega = selfApplied unitType
        locals = [identityOf natType omega otherOmega]
        eliminatorTo right = pathJ natType omega (Lambda Explicit natType (Lambda Explicit (identityOf natType omega (Bound 0)) natType)) zero right (Bound 0)
        eliminator = eliminatorTo otherOmega
        matcher = Case (Bound 0) (Lambda Explicit natType (Lambda Explicit (identityOf natType omega (Bound 0)) natType)) [ReflAlt zero]
    let localProofType = identityOf natType zero zero
        localCaseType = Case (Bound 0) (Lambda Explicit localProofType natType) [ReflAlt natType]
        localTypes = [localCaseType, localProofType]
        localNatCase =
            Case
                (Bound 0)
                (Lambda Explicit natType natType)
                [ ConstructorAlt (ConstructorRef (ident "Nat") (ident "Zero")) 0 zero
                , ConstructorAlt (ConstructorRef (ident "Nat") (ident "Succ")) 1 zero
                ]
    let scopedResultType = Application Explicit (Lambda Explicit natType natType) (Bound 0)
        scopedCaseResult = infer env localTypes localNatCase
    assert (scopedCaseResult == Right scopedResultType) ("case scrutinee types normalize with their local proof scope: " ++ show scopedCaseResult)
    let divergentResult = convertibleIn env locals eliminator zero
    assert (divergentResult == Right False) ("an unreadable motive leaves the eliminator stuck: " ++ show divergentResult)
    let equalMotive = Lambda Explicit natType (Lambda Explicit (identityOf natType zero (Bound 0)) natType)
        equalEliminator = pathJ natType zero equalMotive zero zero (Bound 0)
        unequalEliminator = pathJ natType zero equalMotive zero (succ' zero) (Bound 0)
    assert (convertibleIn env [identityOf natType zero zero] equalEliminator zero == Right True) "equal ends contract the eliminator with a well-typed motive"
    assert
        (convertibleIn env [identityOf natType zero (succ' zero)] unequalEliminator zero == Right False)
        "different ends leave the eliminator stuck"
    assert (convertibleIn env locals matcher zero == Left ConversionFuelExhausted) "ends that never reduce stop the match with the budget error"
    assert (weakHeadNormalize env eliminator == Right eliminator) "weak head normalization leaves an unreadable motive stuck"
    let chainDefinitions prefix terminal =
            let names = map (ident . (prefix ++) . show) [0 :: Int .. 60]
                links = zip names (map (Global . DefinitionRef) (drop 1 names))
                terminalName = ident (prefix ++ "60")
             in (ident (prefix ++ "0"), names, Map.fromList (links ++ [(terminalName, terminal)]))
        (leftName, leftNames, leftDefinitions) = chainDefinitions "left" zero
        (rightName, rightNames, rightDefinitions) = chainDefinitions "right" (succ' zero)
        leftEnd = Global (DefinitionRef leftName)
        rightEnd = Global (DefinitionRef rightName)
        longMotive = Lambda Explicit natType (Lambda Explicit (identityOf natType leftEnd (Bound 0)) natType)
        longEliminator = pathJ natType leftEnd longMotive zero rightEnd (Bound 0)
        longProofType = identityOf natType leftEnd rightEnd
        chainTypes = Map.fromList [(name, natType) | name <- leftNames ++ rightNames]
        longEnv =
            env
                { globalTypes = Map.union chainTypes (globalTypes env)
                , globalDefinitions = Map.union (Map.union leftDefinitions rightDefinitions) (globalDefinitions env)
                , globalReductionBudget = 40
                }
    assert
        (convertibleIn longEnv [longProofType] longEliminator zero == Left ConversionFuelExhausted)
        "well-typed path comparison propagates exhaustion while reducing its ends"
    let tight = env{globalReductionBudget = 40}
    assert (convertibleIn tight [identityOf natType zero zero] (Bound 0) (reflOf natType zero) == Right True) "a small budget still decides small comparisons"
    assert (convertibleIn tight locals eliminator zero == Right False) "an unreadable motive stays stuck with a small budget"

-- | the fixture: natural numbers and a unit type.
env :: GlobalEnv
env =
    emptyGlobalEnv
        { globalDataDeclarations = Map.fromList [(ident "Nat", natDecl), (ident "Unit", unitDecl)]
        , globalTypes = Map.singleton (ident "opaque") (Pi Explicit (identityOf natType zero zero) natType)
        }

-- | build an identifier from a fixture label.
ident :: String -> Identifier
ident = Identifier . Text.pack

-- | apply a term with explicit visibility.
apply :: Term -> Term -> Term
apply = Application Explicit


-- | the natural number type.
natType :: Term
natType = Global (DataRef (ident "Nat"))

-- | the unit type.
unitType :: Term
unitType = Global (DataRef (ident "Unit"))

-- | zero.
zero :: Term
zero = Global (ConstructorRef (ident "Nat") (ident "Zero"))

-- | successor of a number.
succ' :: Term -> Term
succ' = apply (Global (ConstructorRef (ident "Nat") (ident "Succ")))

-- | an opaque function from a proof of an identity to a number.
opaqueOf :: Term -> Term
opaqueOf = apply (Global (DefinitionRef (ident "opaque")))

-- | the identity type at a domain between two ends.
identityOf :: Term -> Term -> Term -> Term
identityOf domain left right = apply (apply (apply Identity domain) left) right

-- | reflexivity at a domain and an end.
reflOf :: Term -> Term -> Term
reflOf domain end = apply (apply Reflexivity domain) end

-- | the path eliminator with all six arguments.
pathJ :: Term -> Term -> Term -> Term -> Term -> Term -> Term
pathJ domain left motive base right proof =
    foldl apply J [domain, left, motive, base, right, proof]

-- | a motive over a domain and a closed left end. its result is written under the two binders it adds.
motiveOver :: Term -> Term -> Term -> Term
motiveOver domain left = Lambda Explicit domain . Lambda Explicit (identityOf domain left (Bound 0))

-- | natural numbers with zero and successor.
natDecl :: DataDecl
natDecl = DataDecl typeSort 0 (Map.fromList [(ident "Zero", natType), (ident "Succ", Pi Explicit natType natType)])

-- | a unit type with one member.
unitDecl :: DataDecl
unitDecl = DataDecl typeSort 0 (Map.singleton (ident "Star") unitType)
