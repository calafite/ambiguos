{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-23
module CoreQuotientTests (testCoreQuotients) where

import AST (Identifier (..), QuotientConstant (..), Visibility (..))
import Core.Check (check, convertibleIn, infer, weakHeadNormalize)
import Core.Syntax (CaseAlt (..), DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), emptyGlobalEnv)
import Core.Validate (validateGlobalEnv)
import Data.Either (isLeft, isRight)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import Support (assert)

-- | the kernel rules of quotients: their signatures, quotients of propositions, the one computation rule, proof irrelevance of the respect proof and the stuck cast along soundness.
testCoreQuotients :: IO ()
testCoreQuotients = do
    testQuotientTypes
    testConstructorAndLift
    testLiftComputation
    testRespectProofs
    testInduction
    testSoundness
    testStuckTransport
    testPropositionCarriers
    testRejectedForms

-- | the type former lives in the universe of its carrier, which may be a proposition.
testQuotientTypes :: IO ()
testQuotientTypes = do
    assert (infer env [] quotTotal == Right typeSort) "a quotient of numbers is a type"
    assert (infer env [] (quotOf typeSort (Lambda Explicit typeSort (Lambda Explicit typeSort (identityOf (Sort 0) (Bound 1) (Bound 0))))) == Right (Sort 0)) "a quotient of a universe lives one universe up"
    assert (infer env [] (quotOf (Pi Explicit natType natType) functionRelation) == Right typeSort) "a quotient of functions is a type"
    assert (infer env [] (Quotient QuotientType) == Right (quotientTypeSignature typeSort)) "the bare type former has the signature over the lowest sort"
    assert (infer env [] (quotOf (identityOf natType zero zero) propositionRelation) == Right Prop) "a quotient of a proposition is a proposition"
    assert (infer env [] (apply (Quotient QuotientType) (identityOf natType zero zero)) == Right (Pi Explicit (Pi Explicit (identityOf natType zero zero) (Pi Explicit (identityOf natType zero zero) Prop)) Prop)) "the type former over a proposition returns a proposition"
    assert (isLeft (infer env [] (quotOf natType (Lambda Explicit natType (Lambda Explicit natType natType))))) "a relation must return propositions"
    assert (isLeft (infer env [] (Application Implicit (Quotient QuotientType) natType))) "the carrier of a quotient is explicit"
    assert (isLeft (infer env [] (apply (Quotient QuotientType) zero))) "the first argument of a quotient is a type"

-- | a class is typed in its quotient, and a lift needs a function, a respect proof and a class.
testConstructorAndLift :: IO ()
testConstructorAndLift = do
    assert (infer env [] (makeIn totalRelation zero) == Right quotTotal) "the class of a number is in the quotient"
    assert (isLeft (infer env [] (makeIn totalRelation unitStar))) "the class of an element of another type is refused"
    assert (infer env [] (equalLift (makeIn equalityRelation zero)) == Right natType) "a lift returns the target"
    assert (infer env [quotEq] (equalLift (Bound 0)) == Right natType) "a lift on a variable class has the target type"
    assert (isLeft (infer env [] (equalLift zero))) "a lift needs a class and not an element"
    assert (isLeft (infer env [] (foldl apply (Quotient QuotientLift) [natType, equalityRelation, natType, identityFunction, makeIn equalityRelation zero]))) "a lift needs the respect proof"
    assert (isRight (infer env [] (foldl apply (Quotient QuotientLift) [natType, equalityRelation, typeSort, Lambda Explicit natType natType, Lambda Explicit natType (Lambda Explicit natType (Lambda Explicit (identityOf natType (Bound 1) (Bound 0)) (reflOf typeSort natType))), makeIn equalityRelation zero]))) "a lift into a type of types"
    assert (isRight (infer env [] (foldl apply (Quotient QuotientLift) [natType, equalityRelation, identityOf natType zero zero, Lambda Explicit natType (reflOf natType zero), Lambda Explicit natType (Lambda Explicit natType (Lambda Explicit (identityOf natType (Bound 1) (Bound 0)) (reflOf (identityOf natType zero zero) (reflOf natType zero)))), makeIn equalityRelation zero]))) "a lift into a proposition"

-- | the one computation rule: a lift on a built class applies its function to the element.
testLiftComputation :: IO ()
testLiftComputation = do
    let five = succ' (succ' (succ' (succ' (succ' zero))))
        stuckClass = pathJ quotTotal (makeIn totalRelation zero) (motiveOver quotTotal (makeIn totalRelation zero) quotTotal) (makeIn totalRelation zero) (makeIn totalRelation (succ' zero)) soundBetween
    assert (weakHeadNormalize env (equalLift (makeIn equalityRelation five)) == Right five) "a lift on a class gives the function applied to the element"
    assert (convertibleIn env [] (equalLift (makeIn equalityRelation five)) five == Right True) "a lift on a class is convertible with the application"
    assert (isLeft (infer env [] (liftIn equalityRelation natType identityFunction wrongRespect (makeIn equalityRelation five)))) "a respect proof that proves the wrong statement is refused"
    assert (convertibleIn env [quotEq] (equalLift (Bound 0)) five == Right False) "a lift on a variable class does not compute"
    assert (convertibleIn env [quotEq] (equalLift (Bound 0)) (equalLift (Bound 0)) == Right True) "a lift on a variable class equals itself"
    assert (convertibleIn env [quotEq, quotEq] (equalLift (Bound 0)) (equalLift (Bound 1)) == Right False) "lifts on different variable classes differ"
    assert (convertibleIn env [] (constantLift stuckClass) zero == Right False) "a lift on a class moved along soundness does not compute"
    assert (convertibleIn env [] (constantLift stuckClass) (constantLift stuckClass) == Right True) "a lift on a class moved along soundness equals itself"
    assert (convertibleIn env [] (equalLift (makeIn equalityRelation (apply (Lambda Explicit natType (Bound 0)) five))) five == Right True) "the element is reduced when the lift is compared"
    assert (convertibleIn env [] (constantLift (makeIn totalRelation five)) zero == Right True) "a lift on a class of the total relation computes"

-- | the respect proof is a proof, so two different ones give equal lifts, and a respect proof is never run.
testRespectProofs :: IO ()
testRespectProofs = do
    let respectType = Pi Explicit natType (Pi Explicit natType (Pi Explicit (identityOf natType (Bound 1) (Bound 0)) (identityOf natType (Bound 2) (Bound 1))))
        lifted proof = liftIn equalityRelation natType identityFunction proof (Bound 2)
    assert (convertibleIn env [respectType, respectType, quotEq] (lifted (Bound 0)) (lifted (Bound 1)) == Right True) "two respect proofs give equal lifts"
    assert (convertibleIn env [respectType, respectType, quotEq] (lifted (Bound 0)) (lifted respectEquality) == Right True) "a respect proof equals the written one"
    assert (isLeft (infer env [quotEq] (liftIn equalityRelation natType identityFunction (Lambda Explicit natType zero) (Bound 0)))) "a respect proof must have the respect type"

-- | induction proves a statement about every class and its motive returns propositions only.
testInduction :: IO ()
testInduction = do
    let motive = Lambda Explicit quotTotal (identityOf quotTotal (Bound 0) (Bound 0))
        caseFor = Lambda Explicit natType (reflOf quotTotal (makeIn totalRelation (Bound 0)))
        induction = foldl apply (Quotient QuotientInduction) [natType, totalRelation, motive, caseFor, Bound 0]
        dataMotive = Lambda Explicit quotTotal natType
    assert (isRight (infer env [quotTotal] induction)) "induction proves a statement about a variable class"
    assert (check env [quotTotal] induction (identityOf quotTotal (Bound 0) (Bound 0)) == Right ()) "induction has the type of the motive at the class"
    assert (isLeft (infer env [quotTotal] (foldl apply (Quotient QuotientInduction) [natType, totalRelation, dataMotive, Lambda Explicit natType zero, Bound 0]))) "induction cannot return data"
    assert (isLeft (infer env [quotTotal] (foldl apply (Quotient QuotientInduction) [natType, totalRelation, motive, Lambda Explicit natType zero, Bound 0]))) "induction needs a proof for each element"
    assert (convertibleIn env [quotTotal] induction (reflOf quotTotal (Bound 0)) == Right True) "a proof built by induction equals reflexivity"

-- | soundness identifies the classes of related elements, and only of related ones.
testSoundness :: IO ()
testSoundness = do
    assert (infer env [] soundBetween == Right (identityOf quotTotal (makeIn totalRelation zero) (makeIn totalRelation (succ' zero)))) "soundness identifies the classes of related elements"
    assert (check env [] soundBetween (identityOf quotTotal (makeIn totalRelation zero) (makeIn totalRelation (succ' zero))) == Right ()) "soundness has the identity type of the classes"
    assert (isLeft (infer env [] (foldl apply (Quotient QuotientSound) [natType, equalityRelation, zero, succ' zero, reflOf natType zero]))) "soundness needs related elements"
    assert (isLeft (check env [] soundBetween (identityOf quotTotal (makeIn totalRelation zero) (makeIn totalRelation (succ' (succ' zero)))))) "soundness does not identify other classes"
    assert (isLeft (check env [] (reflOf quotTotal (makeIn totalRelation zero)) (identityOf quotTotal (makeIn totalRelation zero) (makeIn totalRelation (succ' zero))))) "reflexivity does not identify two classes"
    assert (convertibleIn env [] (makeIn totalRelation zero) (makeIn totalRelation (succ' zero)) == Right False) "two classes of different elements are not definitionally equal"

-- | an elimination of the identity type along soundness never reduces, as the reference kernel does.
testStuckTransport :: IO ()
testStuckTransport = do
    let motive = motiveOver quotTotal (makeIn totalRelation zero) natType
        cast = pathJ quotTotal (makeIn totalRelation zero) motive zero (makeIn totalRelation (succ' zero)) soundBetween
        classCast = pathJ quotTotal (makeIn totalRelation zero) (motiveOver quotTotal (makeIn totalRelation zero) quotTotal) (makeIn totalRelation zero) (makeIn totalRelation (succ' zero)) soundBetween
        reflexiveSound = foldl apply (Quotient QuotientSound) [natType, totalRelation, zero, zero, reflOf natType zero]
        reflexiveCast = pathJ quotTotal (makeIn totalRelation zero) motive zero (makeIn totalRelation zero) reflexiveSound
    assert (isRight (infer env [] cast)) "a cast along soundness is well typed"
    assert (convertibleIn env [] cast zero == Right False) "a cast along soundness does not compute"
    assert (convertibleIn env [] cast cast == Right True) "a cast along soundness equals itself"
    assert (convertibleIn env [] classCast (makeIn totalRelation zero) == Right False) "a class moved along soundness is not the first class"
    assert (convertibleIn env [] classCast (makeIn totalRelation (succ' zero)) == Right False) "a class moved along soundness is not the second class"
    assert (convertibleIn env [] reflexiveCast zero == Right True) "soundness between equal classes reduces the eliminator"

-- | a quotient of a proposition is a proposition, its classes are proofs, and a lift out of it reads the proof only through its function, as in Lean.
testPropositionCarriers :: IO ()
testPropositionCarriers = do
    let carrier = identityOf natType zero zero
        quotient = quotOf carrier propositionRelation
        classOfProof proof = foldl apply (Quotient QuotientMake) [carrier, propositionRelation, proof]
        constantTarget = Lambda Explicit carrier (succ' zero)
        respect = Lambda Explicit carrier (Lambda Explicit carrier (Lambda Explicit carrier (reflOf natType (succ' zero))))
        liftOut quotientTerm = foldl apply (Quotient QuotientLift) [carrier, propositionRelation, natType, constantTarget, respect, quotientTerm]
        soundness = foldl apply (Quotient QuotientSound) [carrier, propositionRelation, Bound 1, Bound 0, Bound 0]
        inductionOver = foldl apply (Quotient QuotientInduction) [carrier, propositionRelation, Lambda Explicit quotient (identityOf quotient (Bound 0) (Bound 0)), Lambda Explicit carrier (reflOf quotient (classOfProof (Bound 0))), Bound 0]
    assert (infer env [carrier] (classOfProof (Bound 0)) == Right quotient) "the class of a proof is in the quotient"
    assert (infer env [carrier] (liftOut (classOfProof (Bound 0))) == Right natType) "a lift out of a quotient of a proposition returns data"
    assert (weakHeadNormalize env (liftOut (classOfProof (Bound 0))) == Right (succ' zero)) "a lift on the class of a proof computes"
    assert (infer env [carrier, carrier] soundness == Right (identityOf quotient (classOfProof (Bound 1)) (classOfProof (Bound 0)))) "soundness holds over a proposition"
    assert (isRight (infer env [quotient] inductionOver)) "induction holds over a proposition"
    assert (convertibleIn env [carrier, carrier] (classOfProof (Bound 0)) (classOfProof (Bound 1)) == Right True) "the classes of two proofs are definitionally equal"
    assert (convertibleIn env [quotient, quotient] (Bound 0) (Bound 1) == Right True) "two members of a quotient of a proposition are definitionally equal"
    assert (convertibleIn env [carrier, carrier] (liftOut (classOfProof (Bound 0))) (liftOut (classOfProof (Bound 1))) == Right True) "a lift gives one result for any proof"
    assert (convertibleIn env [quotTotal, quotTotal] (Bound 0) (Bound 1) == Right False) "two members of a quotient of data stay different"

-- | forms the kernel has no rule for: a match on a class and a datatype that stores a quotient of itself.
testRejectedForms :: IO ()
testRejectedForms = do
    let matched = Case (Bound 0) (Lambda Explicit quotTotal natType) [ConstructorAlt (ConstructorRef (ident "Nat") (ident "Zero")) 0 zero]
        matchedAnything = Case (Bound 0) (Lambda Explicit quotTotal natType) [DefaultAlt zero]
    assert (isLeft (infer env [quotTotal] matched)) "a match cannot take a class apart"
    assert (isRight (infer env [quotTotal] matchedAnything)) "a catch-all match on a class reads nothing"
    assert (validateGlobalEnv (selfQuotientEnv (Pi Explicit (quotOf selfType selfRelation) selfType)) /= Right ()) "a datatype cannot store a quotient of itself"
    assert (validateGlobalEnv (selfQuotientEnv selfType) == Right ()) "the same datatype without the quotient is valid"

-- | the fixture: natural numbers, a unit type and the same environment with a datatype that tries to store a quotient of itself.
env :: GlobalEnv
env =
    emptyGlobalEnv
        { globalDataDeclarations = Map.fromList [(ident "Nat", natDecl), (ident "Unit", unitDecl)]
        }

-- | the fixture with a datatype whose only constructor has the given type.
selfQuotientEnv :: Term -> GlobalEnv
selfQuotientEnv constructorType =
    emptyGlobalEnv
        { globalDataDeclarations = Map.singleton (ident "Self") (DataDecl typeSort 0 (Map.singleton (ident "MkSelf") constructorType))
        }

-- | build an identifier from a fixture label.
ident :: String -> Identifier
ident = Identifier . Text.pack

-- | apply a term with explicit visibility.
apply :: Term -> Term -> Term
apply = Application Explicit

-- | the lowest numeric type universe.
typeSort :: Term
typeSort = Sort (-1)

-- | the natural number type.
natType :: Term
natType = Global (DataRef (ident "Nat"))

-- | the unit type.
unitType :: Term
unitType = Global (DataRef (ident "Unit"))

-- | the datatype of the fixture that may store a quotient of itself.
selfType :: Term
selfType = Global (DataRef (ident "Self"))

-- | zero.
zero :: Term
zero = Global (ConstructorRef (ident "Nat") (ident "Zero"))

-- | successor of a number.
succ' :: Term -> Term
succ' = apply (Global (ConstructorRef (ident "Nat") (ident "Succ")))

-- | the only member of the unit type.
unitStar :: Term
unitStar = Global (ConstructorRef (ident "Unit") (ident "Star"))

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

-- | the quotient of a carrier by a relation.
quotOf :: Term -> Term -> Term
quotOf carrier relation = foldl apply (Quotient QuotientType) [carrier, relation]

-- | the quotient of the natural numbers by the relation that relates every pair.
quotTotal :: Term
quotTotal = quotOf natType totalRelation

-- | the quotient of the natural numbers by equality.
quotEq :: Term
quotEq = quotOf natType equalityRelation

-- | the relation on numbers that relates every pair.
totalRelation :: Term
totalRelation = Lambda Explicit natType (Lambda Explicit natType (identityOf natType zero zero))

-- | the relation on numbers that is equality.
equalityRelation :: Term
equalityRelation = Lambda Explicit natType (Lambda Explicit natType (identityOf natType (Bound 1) (Bound 0)))

-- | a relation on functions that compares their value at zero.
functionRelation :: Term
functionRelation =
    let functions = Pi Explicit natType natType
     in Lambda Explicit functions (Lambda Explicit functions (identityOf natType (apply (Bound 1) zero) (apply (Bound 0) zero)))

-- | a relation on proofs, which must not be allowed as a carrier.
propositionRelation :: Term
propositionRelation =
    let carrier = identityOf natType zero zero
     in Lambda Explicit carrier (Lambda Explicit carrier carrier)

-- | the relation on the fixture datatype that is equality.
selfRelation :: Term
selfRelation = Lambda Explicit selfType (Lambda Explicit selfType (identityOf selfType (Bound 1) (Bound 0)))

-- | the class of an element in the quotient of the numbers by a relation.
makeIn :: Term -> Term -> Term
makeIn relation element = foldl apply (Quotient QuotientMake) [natType, relation, element]

-- | a lift out of the quotient of the numbers by a relation, with its target, function, respect proof and class.
liftIn :: Term -> Term -> Term -> Term -> Term -> Term
liftIn relation target function respect quotient = foldl apply (Quotient QuotientLift) [natType, relation, target, function, respect, quotient]

-- | the identity function lifted out of the quotient by equality, which is respected.
equalLift :: Term -> Term
equalLift = liftIn equalityRelation natType identityFunction respectEquality

-- | the constant function lifted out of the quotient by the total relation, which is respected.
constantLift :: Term -> Term
constantLift = liftIn totalRelation natType constantFunction respectConstant

-- | the identity function on numbers.
identityFunction :: Term
identityFunction = Lambda Explicit natType (Bound 0)

-- | the function that returns zero.
constantFunction :: Term
constantFunction = Lambda Explicit natType zero

-- | a proof that equal numbers have equal images under the identity function.
respectEquality :: Term
respectEquality = Lambda Explicit natType (Lambda Explicit natType (Lambda Explicit (identityOf natType (Bound 1) (Bound 0)) (Bound 0)))

-- | a proof that the constant function returns equal results for any pair.
respectConstant :: Term
respectConstant = Lambda Explicit natType (Lambda Explicit natType (Lambda Explicit (identityOf natType zero zero) (reflOf natType zero)))

-- | a claimed respect proof that proves each number equal to itself, which is not the statement.
wrongRespect :: Term
wrongRespect = Lambda Explicit natType (Lambda Explicit natType (Lambda Explicit (identityOf natType (Bound 1) (Bound 0)) (reflOf natType (Bound 2))))

-- | soundness between the classes of zero and one, which the total relation relates.
soundBetween :: Term
soundBetween = foldl apply (Quotient QuotientSound) [natType, totalRelation, zero, succ' zero, reflOf natType zero]

-- | the signature of the type former over a carrier of the given sort, as the core states it.
quotientTypeSignature :: Term -> Term
quotientTypeSignature domainSort = Pi Explicit domainSort (Pi Explicit (Pi Explicit (Bound 0) (Pi Explicit (Bound 1) Prop)) domainSort)

-- | natural numbers with zero and successor.
natDecl :: DataDecl
natDecl = DataDecl typeSort 0 (Map.fromList [(ident "Zero", natType), (ident "Succ", Pi Explicit natType natType)])

-- | a unit type with one member.
unitDecl :: DataDecl
unitDecl = DataDecl typeSort 0 (Map.singleton (ident "Star") unitType)
