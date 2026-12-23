{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-23
module CoreIrrelevanceTests (testCoreIrrelevance) where

import AST (Identifier (..), Visibility (..))
import Core.Check (check, convertible, convertibleIn)
import Core.Syntax (CaseAlt (..), DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), emptyGlobalEnv)
import Core.Validate (validateGlobalEnv)
import Data.Either (isLeft)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import Support (assert)

-- | exercise definitional proof irrelevance in the core, both what it accepts and what it must refuse.
testCoreIrrelevance :: IO ()
testCoreIrrelevance = do
    assert (validateGlobalEnv env == Right ()) "the irrelevance fixture is a valid global environment"
    testProofsConvert
    testBinderScopes
    testDataStaysRelevant
    testFailsClosed
    testEliminatorsStayStrict
    testIndexedFamilies
    testSharedProofs
    testAlternativeScopes

-- | proofs of one proposition are interchangeable wherever the core compares terms.
testProofsConvert :: IO ()
testProofsConvert = do
    assert (convertible env (wrapOf first) (wrapOf second) == Right True) "two proofs of one proposition give convertible types"
    assert (check env [] (constructor "Wrap" "MkWrap") (wrapOf second) == Right ()) "a term built from one proof checks at a type built from another"
    assert (convertibleIn env [dataRef "Two", dataRef "Two"] (wrapOf (Bound 1)) (wrapOf (Bound 0)) == Right True) "two stuck proofs of one proposition are interchangeable"
    assert (convertible env (opaqueOf first) (opaqueOf second) == Right True) "an opaque application ignores which proof it receives"
    assert (convertible env (Lambda Explicit natType (wrapOf first)) (Lambda Explicit natType (wrapOf second)) == Right True) "proofs are interchangeable under a binder"
    assert (convertible env (Lambda Explicit natType first) (Lambda Explicit natType second) == Right True) "functions into a proposition are themselves proofs"
    assert (convertibleIn env [Pi Explicit natType (dataRef "Two"), Pi Explicit natType (dataRef "Two")] (Bound 0) (Bound 1) == Right True) "stuck proofs of an impredicative product are interchangeable"

-- | the types of binders met on the way down are tracked, so variables keep their own propositions.
testBinderScopes :: IO ()
testBinderScopes = do
    let underBinder = Lambda Explicit natType
        twoBinder = Lambda Explicit (dataRef "Two")
    assert (convertible env (twoBinder (wrapOf (Bound 0))) (twoBinder (wrapOf first)) == Right True) "a bound proof is interchangeable with a constructor under its own binder"
    assert (convertible env (underBinder (wrapOf (Bound 0))) (underBinder (wrapOf first)) == Right False) "a bound number is not a proof under its binder"
    assert (convertibleIn env [dataRef "Other", dataRef "Two"] (underBinder (wrapOf (Bound 2))) (underBinder (wrapOf first)) == Right True) "an outer proof keeps its type under a new binder"
    assert (convertibleIn env [dataRef "Other", dataRef "Two"] (underBinder (wrapOf (Bound 1))) (underBinder (wrapOf first)) == Right False) "a proof of another proposition keeps its type under a new binder"

-- | data in a type and the propositions themselves never become interchangeable.
testDataStaysRelevant :: IO ()
testDataStaysRelevant = do
    assert (convertible env zero (succ' zero) == Right False) "data in a type stays relevant"
    assert (convertible env (idxOf zero) (idxOf (succ' zero)) == Right False) "a type family over data still tells its indices apart"
    assert (convertibleIn env [natType, natType] (idxOf (Bound 0)) (idxOf (Bound 1)) == Right False) "two data variables are not interchangeable"
    assert (convertible env (dataRef "Two") (dataRef "Other") == Right False) "distinct propositions are not interchangeable"
    assert (convertible env (dataRef "Two") (dataRef "Two") == Right True) "a proposition still equals itself"
    assert (convertible env Prop typeSort == Right False) "the proposition sort is not a type universe"
    assert (convertible env (dataRef "Nat") (dataRef "Two") == Right False) "a type and a proposition are not interchangeable"

-- | irrelevance needs the proposition types to agree and a type the core derived itself.
testFailsClosed :: IO ()
testFailsClosed = do
    assert (convertible env first otherProof == Right False) "proofs of different propositions are not interchangeable"
    assert (convertible env (wrapOf first) (wrapOf otherProof) == Right False) "a proof of another proposition cannot index the family"
    assert (convertible env (wrapOf (Bound 0)) (wrapOf (Bound 1)) == Right False) "open terms with no supplied scope are compared as before"
    assert (convertibleIn env [] (wrapOf (Bound 0)) (wrapOf (Bound 1)) == Right False) "variables outside the scope are not proofs"
    assert (convertibleIn env [dataRef "Two", dataRef "Other"] (opaqueOf (Bound 0)) (opaqueOf (Bound 1)) == Right False) "variables of different propositions are not interchangeable"
    assert (convertibleIn env [Prop, Prop] (Bound 0) (Bound 1) == Right False) "two proposition variables are not proofs of anything"
    assert (isLeft (check env [] (Application Explicit (Application Explicit Reflexivity natType) zero) (identityOf natType zero (succ' zero)))) "equal proofs do not make distinct numbers equal"

-- | an eliminator keeps computing only on constructors and stays distinct on different branches.
testEliminatorsStayStrict :: IO ()
testEliminatorsStayStrict = do
    let choose scrutinee firstBody secondBody =
            Case
                scrutinee
                (Lambda Explicit (dataRef "Two") Prop)
                [ConstructorAlt (constructorRef "Two" "First") 0 firstBody, ConstructorAlt (constructorRef "Two" "Second") 0 secondBody]
    assert (convertible env (choose first (dataRef "Other") (dataRef "Two")) (dataRef "Other") == Right True) "an eliminator on a constructor still reduces"
    assert (convertible env (choose second (dataRef "Other") (dataRef "Two")) (dataRef "Two") == Right True) "an eliminator on the other constructor takes its own branch"
    assert (convertibleIn env [dataRef "Two"] (choose (Bound 0) (dataRef "Other") (dataRef "Two")) (dataRef "Other") == Right False) "an eliminator stuck on a proof does not pick a branch"
    assert (convertibleIn env [dataRef "Two"] (choose (Bound 0) (dataRef "Other") (dataRef "Two")) (dataRef "Two") == Right False) "an eliminator stuck on a proof does not pick the other branch"
    assert (convertibleIn env [dataRef "Two", dataRef "Two"] (choose (Bound 0) (dataRef "Other") (dataRef "Two")) (choose (Bound 1) (dataRef "Other") (dataRef "Two")) == Right True) "eliminators with equal branches on two proofs agree"
    assert (convertibleIn env [dataRef "Two", dataRef "Two"] (choose (Bound 0) (dataRef "Other") (dataRef "Two")) (choose (Bound 1) (dataRef "Two") (dataRef "Other")) == Right False) "eliminators with different branches stay apart"

-- | constructors of an indexed family stay distinct even though their indices became interchangeable.
testIndexedFamilies :: IO ()
testIndexedFamilies = do
    assert (check env [] (constructor "Fam" "FamFirst") (famOf second) == Right ()) "a family member checks at an index built from another proof"
    assert (convertible env (constructor "Fam" "FamFirst") (constructor "Fam" "FamSecond") == Right False) "constructors over equal indices stay distinct"
    assert (isLeft (check env [] (Application Explicit (Application Explicit Reflexivity (famOf first)) (constructor "Fam" "FamFirst")) (identityOf (famOf first) (constructor "Fam" "FamFirst") (constructor "Fam" "FamSecond")))) "distinct family members cannot be proved equal"
    assert (convertible env (famCase (constructor "Fam" "FamFirst")) zero == Right True) "a family eliminator on the first constructor takes the first branch"
    assert (convertible env (famCase (constructor "Fam" "FamSecond")) (succ' zero) == Right True) "a family eliminator on the second constructor takes the second branch"
    assert (convertible env (famCase (constructor "Fam" "FamFirst")) (succ' zero) == Right False) "a family eliminator never takes the other constructor's branch"
  where
    famCase scrutinee =
        Case
            scrutinee
            (Lambda Explicit (dataRef "Two") (Lambda Explicit (famOf (Bound 0)) natType))
            [ConstructorAlt (constructorRef "Fam" "FamFirst") 0 zero, ConstructorAlt (constructorRef "Fam" "FamSecond") 0 (succ' zero)]

-- | proofs built by sharing one definition twice per level are compared without unfolding them, while the same shape of data is still told apart.
testSharedProofs :: IO ()
testSharedProofs = do
    let depth = 40
        deep = chainEnv depth
    assert (validateGlobalEnv deep == Right ()) "the chain fixture is a valid global environment"
    assert (convertible deep (chainTerm "left" depth) (chainTerm "right" depth) == Right True) "large proofs of one proposition are interchangeable"
    assert (convertible deep (wrapOf (chainTerm "left" depth)) (wrapOf (chainTerm "right" depth)) == Right True) "large proofs index one family without unfolding"
    assert (check deep [] (constructor "Wrap" "MkWrap") (wrapOf (chainTerm "right" depth)) == Right ()) "a member of a family checks at a large proof"
    assert (convertible deep (idxOf (chainTerm "total" 3)) (idxOf (chainTerm "other" 3)) == Right False) "large data stays distinct"

-- | alternative bodies sit in a scope whose binders are not tracked, so only closed terms are proofs there.
testAlternativeScopes :: IO ()
testAlternativeScopes = do
    let natCase zeroBody succBody =
            Case
                (Bound 0)
                (Lambda Explicit natType typeSort)
                [ConstructorAlt (constructorRef "Nat" "Zero") 0 zeroBody, ConstructorAlt (constructorRef "Nat" "Succ") 1 succBody]
        stuck = [natType]
    assert (convertibleIn env stuck (natCase (wrapOf first) natType) (natCase (wrapOf second) natType) == Right True) "closed proofs inside alternatives are interchangeable"
    assert (convertibleIn env stuck (natCase (idxOf zero) natType) (natCase (idxOf (succ' zero)) natType) == Right False) "closed data inside alternatives stays distinct"
    assert (convertibleIn env stuck (natCase natType (wrapOf (Bound 0))) (natCase natType (wrapOf first)) == Right False) "a field bound by an alternative is not a known proof"
    assert (convertibleIn env stuck (natCase natType (wrapOf (Bound 0))) (natCase natType (wrapOf (Bound 0))) == Right True) "the same field compares equal to itself"

-- | the fixture environment extended by four chains of definitions of one depth.
-- each level applies an opaque function to the previous level twice, so full unfolding is exponential.
-- the left and right chains are proofs of the two constructor proposition, the total and other chains are numbers.
chainEnv :: Int -> GlobalEnv
chainEnv depth =
    env
        { globalTypes = Map.union (Map.fromList (opaqueTypes ++ chainTypes)) (globalTypes env)
        , globalDefinitions = Map.fromList chainBodies
        }
  where
    opaqueTypes =
        [ (ident "joinTwo", Pi Explicit (dataRef "Two") (Pi Explicit (dataRef "Two") (dataRef "Two")))
        , (ident "plusNat", Pi Explicit natType (Pi Explicit natType natType))
        ]
    chainTypes = [(chainName prefix level, chainType prefix) | level <- [0 .. depth], prefix <- chainPrefixes]
    chainBodies = [(chainName prefix level, chainBody prefix level) | level <- [0 .. depth], prefix <- chainPrefixes]

-- | the four chain prefixes: two chains of proofs and two chains of numbers.
chainPrefixes :: [String]
chainPrefixes = ["left", "right", "total", "other"]

-- | the type of every level of a chain.
chainType :: String -> Term
chainType prefix = if isProofChain prefix then dataRef "Two" else natType

-- | tell whether a chain holds proofs rather than numbers.
isProofChain :: String -> Bool
isProofChain prefix = prefix == "left" || prefix == "right"

-- | the body of one level: a fixed start, then the opaque function on the previous level twice.
chainBody :: String -> Int -> Term
chainBody prefix level
    | level == 0 = chainStart prefix
    | otherwise = apply (apply (Global (DefinitionRef (ident joiner))) previous) previous
  where
    joiner = if isProofChain prefix then "joinTwo" else "plusNat"
    previous = chainTerm prefix (level - 1)

-- | the first level of a chain, so that paired chains start at different values.
chainStart :: String -> Term
chainStart prefix = case prefix of
    "left" -> first
    "right" -> second
    "total" -> zero
    _ -> succ' zero

-- | the identifier of one level of a chain.
chainName :: String -> Int -> Identifier
chainName prefix level = ident (prefix ++ show level)

-- | refer to one level of a chain.
chainTerm :: String -> Int -> Term
chainTerm prefix level = Global (DefinitionRef (chainName prefix level))

-- | the fixture environment: numbers, two propositions, families over them and an opaque function.
env :: GlobalEnv
env =
    emptyGlobalEnv
        { globalTypes = Map.singleton (ident "opaque") (Pi Explicit (dataRef "Two") natType)
        , globalDataDeclarations =
            Map.fromList
                [ (ident "Nat", natDecl)
                , (ident "Two", twoDecl)
                , (ident "Other", otherDecl)
                , (ident "Wrap", wrapDecl)
                , (ident "Idx", idxDecl)
                , (ident "Fam", famDecl)
                ]
        }

-- | build an identifier from a fixture label.
ident :: String -> Identifier
ident = Identifier . Text.pack

-- | refer to a datatype by its fixture label.
dataRef :: String -> Term
dataRef name = Global (DataRef (ident name))

-- | refer to a constructor under its owning datatype.
constructorRef :: String -> String -> GlobalRef
constructorRef owner name = ConstructorRef (ident owner) (ident name)

-- | construct a global constructor term.
constructor :: String -> String -> Term
constructor owner name = Global (constructorRef owner name)

-- | apply a term with explicit visibility.
apply :: Term -> Term -> Term
apply = Application Explicit

-- | the lowest numeric type universe.
typeSort :: Term
typeSort = Sort (-1)

-- | the natural number type.
natType :: Term
natType = dataRef "Nat"

-- | zero.
zero :: Term
zero = constructor "Nat" "Zero"

-- | successor of a number.
succ' :: Term -> Term
succ' = apply (constructor "Nat" "Succ")

-- | the first proof of the two constructor proposition.
first :: Term
first = constructor "Two" "First"

-- | the second proof of the two constructor proposition.
second :: Term
second = constructor "Two" "Second"

-- | the only proof of the other proposition.
otherProof :: Term
otherProof = constructor "Other" "OtherProof"

-- | the family of types indexed by a proof.
wrapOf :: Term -> Term
wrapOf = apply (dataRef "Wrap")

-- | the family of types indexed by a number.
idxOf :: Term -> Term
idxOf = apply (dataRef "Idx")

-- | the family of data indexed by a proof.
famOf :: Term -> Term
famOf = apply (dataRef "Fam")

-- | an application of the opaque function to a proof.
opaqueOf :: Term -> Term
opaqueOf = apply (Global (DefinitionRef (ident "opaque")))

-- | the identity type at a domain between two endpoints.
identityOf :: Term -> Term -> Term -> Term
identityOf domain left right = apply (apply (apply Identity domain) left) right

-- | natural numbers with zero and successor.
natDecl :: DataDecl
natDecl =
    DataDecl
        typeSort
        0
        (Map.fromList [(ident "Zero", natType), (ident "Succ", Pi Explicit natType natType)])

-- | a proposition with two proofs.
twoDecl :: DataDecl
twoDecl = DataDecl Prop 0 (Map.fromList [(ident "First", dataRef "Two"), (ident "Second", dataRef "Two")])

-- | a second proposition with one proof.
otherDecl :: DataDecl
otherDecl = DataDecl Prop 0 (Map.singleton (ident "OtherProof") (dataRef "Other"))

-- | a type family indexed by the two constructor proposition, with one member.
wrapDecl :: DataDecl
wrapDecl = DataDecl (Pi Explicit (dataRef "Two") typeSort) 0 (Map.singleton (ident "MkWrap") (wrapOf first))

-- | a type family indexed by numbers, with one member at zero.
idxDecl :: DataDecl
idxDecl = DataDecl (Pi Explicit natType typeSort) 0 (Map.singleton (ident "MkIdx") (idxOf zero))

-- | a data family whose two members sit over the two proofs.
famDecl :: DataDecl
famDecl =
    DataDecl
        (Pi Explicit (dataRef "Two") typeSort)
        0
        (Map.fromList [(ident "FamFirst", famOf first), (ident "FamSecond", famOf second)])
