{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-24
-- modified: 2026-12-24

{- | the core alone against proofs whose reduction never ends.
the terms are built by hand, so no answer here depends on what the elaborator accepts. the looping
proof is the term of Abel and Coquand: a cast along an identification of two equal propositions that
contracts to itself. the budget turns a loop into an error, so every loop the core enters would fail
an assertion here and not hang the suite.
-}
module CoreProofConversionTests (testCoreProofConversion) where

import AST (AxiomConstant (..), Identifier (..), Visibility (..))
import Core.Check (CoreError (..), check, convertibleIn, infer)
import Core.Syntax (CaseAlt (..), DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), emptyGlobalEnv, typeSort)
import Data.Either (isRight)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import Support (assert)

-- | exercise the order of the questions the core asks about two terms.
testCoreProofConversion :: IO ()
testCoreProofConversion = do
    testLoopingProofs
    testLoopingScrutinees
    testFieldScopes
    testStillApart

-- | the looping proof equals every other proof of its proposition, wherever it stands.
testLoopingProofs :: IO ()
testLoopingProofs = do
    assert (isRight (infer env [] looping)) "the looping proof is well typed"
    accepted "the looping proof on the left" [] looping identity
    accepted "the looping proof on the right" [] identity looping
    accepted "a looping proof in a constructor" [] (box looping) (box identity)
    accepted "a looping proof below a lambda" [] (Lambda Explicit natType (box looping)) (Lambda Explicit natType (box identity))
    accepted "a looping proof that comes from a hypothesis" [extensional] (box (delta `apply` omegaFrom (Bound 0))) (box identity)
    accepted "a looping proof applied to its arguments" [] (apply (apply looping natIsNat) (reflOf natType zero)) (reflOf natType zero)

-- | an eliminator of identities looks at the ends and never reduces the proof it is given.
testLoopingScrutinees :: IO ()
testLoopingScrutinees = do
    let loopingAt right hypothesis = apply (apply looping (identityOf natType zero right)) hypothesis
        motive = Lambda Explicit natType (Lambda Explicit (identityOf natType zero (Bound 0)) natType)
        eliminator right proof = foldl apply J [natType, zero, motive, one, right, proof]
        matcher proof = Case proof motive [ReflAlt one]
        openLocals = [identityOf natType zero (Bound 0), natType]
    accepted "an eliminator with equal ends and a looping proof" [] (eliminator zero (loopingAt zero (reflOf natType zero))) one
    accepted "a match with equal ends and a looping proof" [] (matcher (loopingAt zero (reflOf natType zero))) one
    refused "an eliminator with different ends and a looping proof" openLocals (eliminator (Bound 1) (loopingAt (Bound 1) (Bound 0))) one
    refused "a match with different ends and a looping proof" openLocals (matcher (loopingAt (Bound 1) (Bound 0))) one

-- | the fields of an alternative have the types their declaration gives them, at the parameters of the scrutinee.
testFieldScopes :: IO ()
testFieldScopes = do
    let natCase body = Case (Bound 0) (Lambda Explicit natType (dataRef "Boxed")) [ConstructorAlt (constructorRef "Nat" "Zero") 0 (box identity), ConstructorAlt (constructorRef "Nat" "Succ") 1 (box body)]
        fieldEqualsField = identityOf natType (Bound 0) (Bound 0)
        aboutField = apply (apply (apply looping (Pi Explicit fieldEqualsField every)) (Lambda Explicit fieldEqualsField identity)) (reflOf natType (Bound 0))
        packCase body = Case (Bound 0) (Lambda Explicit (packOf every) (dataRef "Boxed")) [ConstructorAlt (constructorRef "Pack" "MkPack") 2 body]
        dataCase body = Case (Bound 0) (Lambda Explicit (packOf natType) natType) [ConstructorAlt (constructorRef "Pack" "MkPack") 2 body]
    accepted "a looping proof that mentions a field" [natType] (natCase aboutField) (natCase identity)
    accepted "two fields that are proofs of the parameter" [packOf every] (packCase (box (Bound 0))) (packCase (box (Bound 1)))
    refused "two fields that are data of the parameter" [packOf natType] (dataCase (Bound 0)) (dataCase (Bound 1))

-- | a looping proof makes nothing else equal, and a proof of another proposition is refused without a reduction.
testStillApart :: IO ()
testStillApart = do
    refused "a looping proof against a proof of another proposition" [] looping (reflOf natType zero)
    refused "different numbers next to a looping proof" [] (pack looping zero) (pack identity one)
    refused "two numbers" [] zero one
    assert (either (const True) (const False) (check env [] (reflOf natType zero) (identityOf natType zero one))) "zero is not one"
  where
    pack proof number = apply (apply (Global (DefinitionRef (Identifier "keep"))) proof) number

-- | two terms the core must find equal in the given scope.
accepted :: String -> [Term] -> Term -> Term -> IO ()
accepted label locals left right = assert (outcome == Right True) (label ++ ": " ++ show outcome)
  where
    outcome = convertibleIn env locals left right

-- | two terms the core must find different in the given scope, and not give up on.
refused :: String -> [Term] -> Term -> Term -> IO ()
refused label locals left right = assert (outcome == Right False) (label ++ ": " ++ show (outcome :: Either CoreError Bool))
  where
    outcome = convertibleIn env locals left right

-- | the fixture: numbers, a box for a proof, a pair of values of one parameter, and an opaque function of a proof and a number.
env :: GlobalEnv
env =
    emptyGlobalEnv
        { globalDataDeclarations =
            Map.fromList
                [ (Identifier "Nat", DataDecl typeSort 0 (Map.fromList [(Identifier "Zero", natType), (Identifier "Succ", Pi Explicit natType natType)]))
                , (Identifier "Boxed", DataDecl typeSort 0 (Map.singleton (Identifier "Box") (Pi Explicit every (dataRef "Boxed"))))
                , (Identifier "Pack", DataDecl (Pi Explicit Prop typeSort) 1 (Map.singleton (Identifier "MkPack") (Pi Explicit Prop (Pi Explicit (Bound 0) (Pi Explicit (Bound 1) (packOf (Bound 2)))))))
                ]
        , globalTypes = Map.singleton (Identifier "keep") (Pi Explicit every (Pi Explicit natType natType))
        }

-- | the proposition that every proposition implies itself.
every :: Term
every = Pi Explicit Prop (Pi Explicit (Bound 0) (Bound 1))

-- | the functions from that proposition to itself, also a proposition.
endo :: Term
endo = Pi Explicit every every

-- | the plain proof of the proposition.
identity :: Term
identity = Lambda Explicit Prop (Lambda Explicit (Bound 0) (Bound 0))

-- | the proof that applies its argument to itself.
delta :: Term
delta = Lambda Explicit every (apply (apply (apply (Bound 0) endo) (Lambda Explicit every (Bound 0))) (Bound 0))

-- | a cast of the self application to any proposition with a proof, along the identification the given term builds.
castOf :: Term -> Term
castOf identification = Lambda Explicit Prop (Lambda Explicit (Bound 0) (foldl apply J [Prop, endo, motive, delta, Bound 1, identification]))
  where
    motive = Lambda Explicit Prop (Lambda Explicit (identityOf Prop endo (Bound 0)) (Bound 1))

-- | the closed proof that contracts to itself for ever.
looping :: Term
looping = apply delta (castOf identified)
  where
    identified = apply (apply (Application Implicit (Application Implicit (Axiom AxiomPropext) endo) (Bound 1)) (Lambda Explicit endo (Bound 1))) (Lambda Explicit (Bound 1) delta)

-- | the hypothesis that two propositions with proofs are identical.
extensional :: Term
extensional = Pi Explicit Prop (Pi Explicit Prop (Pi Explicit (Bound 1) (Pi Explicit (Bound 1) (identityOf Prop (Bound 3) (Bound 2)))))

-- | the same cast, along an identification that a hypothesis gives.
omegaFrom :: Term -> Term
omegaFrom hypothesis = castOf (foldl apply (shiftTwice hypothesis) [endo, Bound 1, delta, Bound 0])
  where
    shiftTwice term = case term of
        Bound index -> Bound (index + 2)
        other -> other

-- | the proposition that zero is zero.
natIsNat :: Term
natIsNat = identityOf natType zero zero

-- | apply a term with explicit visibility.
apply :: Term -> Term -> Term
apply = Application Explicit

-- | put a proof in the box.
box :: Term -> Term
box = apply (Global (constructorRef "Boxed" "Box"))

-- | the pair of two values of one type.
packOf :: Term -> Term
packOf = apply (dataRef "Pack")

-- | refer to a datatype.
dataRef :: Text -> Term
dataRef = Global . DataRef . Identifier

-- | refer to a constructor under its datatype.
constructorRef :: Text -> Text -> GlobalRef
constructorRef owner constructor = ConstructorRef (Identifier owner) (Identifier constructor)

-- | the natural number type.
natType :: Term
natType = dataRef "Nat"

-- | zero.
zero :: Term
zero = Global (constructorRef "Nat" "Zero")

-- | one.
one :: Term
one = apply (Global (constructorRef "Nat" "Succ")) zero

-- | the identity type at a domain between two ends.
identityOf :: Term -> Term -> Term -> Term
identityOf domain left right = foldl apply Identity [domain, left, right]

-- | reflexivity at a domain and an end.
reflOf :: Term -> Term -> Term
reflOf domain end = foldl apply Reflexivity [domain, end]
