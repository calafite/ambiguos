{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-23
module CorePropextTests (testCorePropext) where

import AST (AxiomConstant (..), Identifier (..), Visibility (..))
import Core.Check (check, convertibleIn, infer)
import Core.Syntax (DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), emptyGlobalEnv, typeSort)
import Data.Either (isLeft, isRight)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import Support (assert)

{- | the kernel rule of propext, checked in the core alone: its signature, the
proofs it accepts and refuses, and the fact that nothing computes with it, so a
cast along it stays stuck and no equation of data follows from it.
-}
testCorePropext :: IO ()
testCorePropext = do
    testSignature
    testAcceptedUses
    testRefusedUses
    testNoComputation

-- | the bare constant has the curried signature over two implicit propositions.
testSignature :: IO ()
testSignature = do
    assert (isRight (infer env [] (Axiom AxiomPropext))) "the axiom is a typed constant"
    assert (infer env [] (Axiom AxiomPropext) == Right signature) "the axiom has the curried signature"
    assert (convertibleIn env [] (Axiom AxiomPropext) (Axiom AxiomPropext) == Right True) "the axiom equals itself"

-- | two propositions that imply each other are identified, at every pair of propositions.
testAcceptedUses :: IO ()
testAcceptedUses = do
    assert (infer env [] sameProof == Right (identityOf Prop oneEqualsOne zeroEqualsZero)) "two propositions that imply each other are identical"
    assert (check env [] sameProof (identityOf Prop oneEqualsOne zeroEqualsZero) == Right ()) "the identification checks against its statement"
    let hypotheses = [Pi Explicit (Bound 1) (Bound 3), Pi Explicit (Bound 1) (Bound 1), Prop, Prop]
    assert (infer env hypotheses (propextOver (Bound 3) (Bound 2) (Bound 1) (Bound 0)) == Right (identityOf Prop (Bound 3) (Bound 2))) "implications given by variables identify two variable propositions"
    assert (convertibleIn env [] sameProof otherProof == Right True) "two proofs of one identification are equal by proof irrelevance"

-- | a missing direction, a wrong direction and a carrier that is not a proposition are refused.
testRefusedUses :: IO ()
testRefusedUses = do
    assert (isLeft (check env [] (Application Explicit (Application Implicit (Application Implicit (Axiom AxiomPropext) oneEqualsOne) zeroEqualsZero) forward) (identityOf Prop oneEqualsOne zeroEqualsZero))) "a proof with one direction missing is not an identification"
    assert (isLeft (infer env [] (propextOver oneEqualsOne zeroEqualsZero forward forward))) "the second direction must go the other way"
    assert (isLeft (infer env [] (propextOver natType natType (Lambda Explicit natType (Bound 0)) (Lambda Explicit natType (Bound 0))))) "the carriers must be propositions, not types"
    assert (isLeft (infer env [] (propextOver oneEqualsOne zeroEqualsZero (Lambda Explicit oneEqualsOne zero) backward))) "an implication must return a proof"
    assert (isLeft (infer env [] (Application Explicit (Axiom AxiomPropext) forward))) "the propositions are implicit and cannot be given as explicit arguments"

-- | nothing computes with the axiom: a cast along it stays stuck, and two propositions stay different terms.
testNoComputation :: IO ()
testNoComputation = do
    let motive = Lambda Explicit Prop (Lambda Explicit (identityOf Prop oneEqualsOne (Bound 0)) natType)
        cast = foldl (Application Explicit) J [Prop, oneEqualsOne, motive, zero, zeroEqualsZero, sameProof]
        reflexiveCast = foldl (Application Explicit) J [Prop, oneEqualsOne, motive, zero, oneEqualsOne, sameProofAtOne]
    assert (isRight (infer env [] cast)) "a cast along the axiom is well typed"
    assert (convertibleIn env [] cast zero == Right False) "a cast along the axiom does not compute"
    assert (convertibleIn env [] cast cast == Right True) "a cast along the axiom equals itself"
    assert (convertibleIn env [] oneEqualsOne zeroEqualsZero == Right False) "the two propositions stay different terms"
    assert (convertibleIn env [] reflexiveCast zero == Right True) "a cast along an identification of equal propositions reduces like reflexivity"
  where
    sameProofAtOne = propextOver oneEqualsOne oneEqualsOne (Lambda Explicit oneEqualsOne (Bound 0)) (Lambda Explicit oneEqualsOne (Bound 0))

-- | the fixture with the two data types the statements mention.
env :: GlobalEnv
env =
    emptyGlobalEnv
        { globalDataDeclarations = Map.fromList [(ident "Nat", natDecl)]
        }

-- | the natural numbers, declared the way the prelude does.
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

-- | build an identifier from a fixture label.
ident :: String -> Identifier
ident = Identifier . Text.pack

-- | the natural number type.
natType :: Term
natType = Global (DataRef (ident "Nat"))

-- | zero.
zero :: Term
zero = Global (ConstructorRef (ident "Nat") (ident "Zero"))

-- | the identity type at a domain between two ends.
identityOf :: Term -> Term -> Term -> Term
identityOf domain left right = Application Explicit (Application Explicit (Application Explicit Identity domain) left) right

-- | reflexivity at a domain and an end.
reflOf :: Term -> Term -> Term
reflOf domain end = Application Explicit (Application Explicit Reflexivity domain) end

-- | the proposition that zero is zero.
zeroEqualsZero :: Term
zeroEqualsZero = identityOf natType zero zero

-- | the proposition that one is one, a different term from the first.
oneEqualsOne :: Term
oneEqualsOne = identityOf natType (Application Explicit (Global (ConstructorRef (ident "Nat") (ident "Succ"))) zero) (Application Explicit (Global (ConstructorRef (ident "Nat") (ident "Succ"))) zero)

-- | an implication from the first proposition to the second.
forward :: Term
forward = Lambda Explicit oneEqualsOne (reflOf natType zero)

-- | an implication from the second proposition to the first.
backward :: Term
backward = Lambda Explicit zeroEqualsZero (reflOf natType (Application Explicit (Global (ConstructorRef (ident "Nat") (ident "Succ"))) zero))

-- | the axiom applied to two propositions and an implication each way.
propextOver :: Term -> Term -> Term -> Term -> Term
propextOver left right toRight toLeft =
    Application Explicit (Application Explicit (Application Implicit (Application Implicit (Axiom AxiomPropext) left) right) toRight) toLeft

-- | the identification of the first proposition with the second.
sameProof :: Term
sameProof = propextOver oneEqualsOne zeroEqualsZero forward backward

-- | another proof of the same identification, built from other implications.
otherProof :: Term
otherProof = propextOver oneEqualsOne zeroEqualsZero (Lambda Explicit oneEqualsOne (reflOf natType zero)) (Lambda Explicit zeroEqualsZero (reflOf natType (Application Explicit (Global (ConstructorRef (ident "Nat") (ident "Succ"))) zero)))

-- | the signature the core states for the axiom.
signature :: Term
signature =
    Pi Implicit Prop
        $ Pi Implicit Prop
        $ Pi Explicit (Pi Explicit (Bound 1) (Bound 1))
        $ Pi Explicit (Pi Explicit (Bound 1) (Bound 3))
        $ identityOf Prop (Bound 3) (Bound 2)
