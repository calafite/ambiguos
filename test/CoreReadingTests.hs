{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-24
-- modified: 2026-12-25

{- | valid programs that the core once misread, and the near misses that it must still refuse.

every failure of the core on a definition it did read is an error, so a form the elaborator accepts
and the core misreads would stop a valid program. some of the programs here are read and checked by
both. in the others the lowering must say that it cannot read the match, instead of handing the core
a term that is wrong. the let rule and the reading of dictionaries with parameters are rules of the
core itself, so they are also tried on environments built by hand, where the elaborator has no say.
-}
module CoreReadingTests (testCoreReading) where

import qualified AST
import AST (Identifier (..), Visibility (..))
import Core.Check (infer)
import Core.Dictionary (analysedDefinitions)
import Core.Error (CoreError (..))
import Core.Gate (verifyModuleContext)
import Core.Lower (coreDefRefs, lowerCaseEnvironment, lowerCheckedContextCollecting, lowerCheckedTermWithType, lowerContextTerm)
import Core.Syntax (CaseAlt (..), DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), emptyGlobalEnv, typeAt, typeSort)
import Core.Validate (ValidationError (..), collectGlobalEnvErrors)
import Data.Either (isLeft)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import ProbeSupport (assertProbes, checkText)
import Support (assert, orFail)
import TypeChecker (Context)
import TypeChecker.Types (extendContextType)

-- | run every program over the prelude and a few indexed families, then the hand built terms.
testCoreReading :: Context -> IO ()
testCoreReading preludeContext = do
    base <- checkText "indexed families" preludeContext families
    assertProbes base (readPrograms ++ indexPrograms ++ identityPrograms) []
    testEliminatedIndex base
    mapM_ (testUnread base) (localPrograms ++ endlessPrograms)
    testLetRule
    testParameterizedDictionaries

-- | vectors, bounded numbers, and a family whose constructor returns a variable index.
families :: Text
families =
    Text.unlines
        [ "data Vec (a :: Type) :: Nat -> Type where"
        , "    VNil :: Vec a Zero"
        , "    VCons :: {n :: Nat} -> a -> Vec a n -> Vec a (Succ n)"
        , ""
        , "data Fin :: Nat -> Type where"
        , "    FZ :: {n :: Nat} -> Fin (Succ n)"
        , "    FS :: {n :: Nat} -> Fin n -> Fin (Succ n)"
        , ""
        , "data Sized :: Nat -> Type where"
        , "    MkSized :: (i :: Nat) -> Vec Nat i -> Sized i"
        , ""
        , "data At :: Pair Nat Nat -> Type where"
        , "    MkAt :: {i :: Nat} -> {j :: Nat} -> Fin i -> Fin j -> At (Pair i j)"
        ]

-- | programs that the core reads: a value that a later type needs, instances over instances, and matches that need no equation.
readPrograms :: [(String, Text)]
readPrograms =
    [ ("a let whose body needs the value", "w :: Type\nw = let t = Type in (\\(x :: t) -> x) Nat\n")
    , ("a let inside a let", "deep :: Nat\ndeep = let t = Nat in let u = t in (\\(x :: u) -> x) Zero\n")
    , ("an instance over an instance", Text.unlines ["data Tree (a :: Type) = Leaf | Node (Tree a) a (Tree a)", "", "class Size a where", "    size :: a -> Nat", "", "instance Size a => Size (Tree a) where", "    size Leaf = Zero", "    size (Node l x r) = Succ (addition (size l) (size r))"])
    , ("an instance with two methods over an instance", Text.unlines ["data Lst (a :: Type) = Nil | Cons a (Lst a)", "", "class Weigh a where", "    weigh :: a -> Nat", "    heavy :: a -> Bool", "", "instance Weigh a => Weigh (Lst a) where", "    weigh Nil = Zero", "    weigh (Cons x xs) = addition (weigh x) (weigh xs)", "    heavy Nil = False", "    heavy (Cons x xs) = heavy xs"])
    , ("a local definition that names a later one", "later :: Nat -> Nat\nlater n = first Zero\n  where\n    first k = second k\n    second k = Succ (addition k n)\n")
    , ("a default branch beside a possible constructor", "isFirst :: {n :: Nat} -> Fin (Succ n) -> Bool\nisFirst x = case x of { FZ -> True; _ -> False }\n")
    , ("a constructor on the left of a variable", "fromNext :: (n m :: Nat) -> Id Nat (Succ m) n -> Vec Nat n -> Vec Nat (Succ m)\nfromNext n m h v = case h of { Refl -> v }\n")
    ]

{- | a match on a proposition with two constructors at an index that is not a variable, built by hand because the elaborator refuses it.
the lowering must hand it to the core, whose rule refuses it, and must not call it a form that it cannot read.
-}
testEliminatedIndex :: Context -> IO ()
testEliminatedIndex base = do
    context <- extendContextType proof evenTwo <$> checkText "a proposition over numbers" base evenDeclaration
    environment <- orFail "the environment of a match lowers" (lowerCaseEnvironment context [proof])
    evenCore <- orFail "the type of the proof lowers" (lowerContextTerm context [] evenTwo)
    let lowered = lowerCheckedTermWithType context [proof] (Just (named "Nat")) eliminated
    assert (fmap (infer environment [evenCore]) lowered == Right (Left (PropEliminationForbidden (Identifier "Even")))) ("a forbidden elimination at a built index is left to the core: " ++ show lowered)
  where
    proof = Identifier "proof"
    named = AST.Variable . Identifier
    evenTwo = AST.Application Explicit (named "Even") (AST.Application Explicit (named "Succ") (AST.Application Explicit (named "Succ") (named "Zero")))
    branch constructor binders = AST.CaseBranch (AST.PatCon (Identifier constructor) (map (AST.PatVar . Identifier) binders)) [AST.GuardedRhs [] (named "Zero")] []
    eliminated = AST.Case (AST.Variable proof) Nothing [branch "EvenZero" [], branch "EvenNext" ["n", "p"], branch "EvenTwo" []]
    evenDeclaration = "data Even :: Nat -> Prop where\n    EvenZero :: Even Zero\n    EvenNext :: (n :: Nat) -> Even n -> Even (Succ (Succ n))\n    EvenTwo :: Even (Succ (Succ Zero))\n"

-- | matches on a family whose index is built by constructors. each needs an equation between indices.
indexPrograms :: [(String, Text)]
indexPrograms =
    [ ("the head of a vector", "vhead :: {a :: Type} -> {n :: Nat} -> Vec a (Succ n) -> a\nvhead (VCons x _) = x\n")
    , ("the tail of a vector", "vtail :: {a :: Type} -> {n :: Nat} -> Vec a (Succ n) -> Vec a n\nvtail (VCons _ xs) = xs\n")
    , ("the second element", "vsecond :: {a :: Type} -> {n :: Nat} -> Vec a (Succ (Succ n)) -> a\nvsecond (VCons _ (VCons y _)) = y\n")
    , ("two vectors of one length", "vzip :: {a b :: Type} -> {n :: Nat} -> Vec a n -> Vec b n -> Vec (Pair a b) n\nvzip VNil VNil = VNil\nvzip (VCons x xs) (VCons y ys) = VCons (Pair x y) (vzip xs ys)\n")
    , ("no number is below zero", "absurdFin :: {a :: Type} -> Fin Zero -> a\nabsurdFin x = case x of {}\n")
    , ("the number below a bounded one", "below :: {n :: Nat} -> Fin (Succ n) -> Maybe (Fin n)\nbelow FZ = Nothing\nbelow (FS i) = Just i\n")
    , ("a result that is a type", "shape :: {n :: Nat} -> Vec Nat (Succ n) -> Type\nshape (VCons x _) = Fin x\n")
    , ("an index that is a pair", "firstOf :: {i j :: Nat} -> At (Pair i j) -> Fin i\nfirstOf (MkAt x y) = x\n")
    , ("a constructor with a variable index", "open :: (n :: Nat) -> Sized (Succ n) -> Vec Nat (Succ n)\nopen n (MkSized i v) = v\n")
    ]

-- | a match on an equation that only an induction can refute.
endlessPrograms :: [(String, Text)]
endlessPrograms = [("a number that is its own successor", "noLoop :: (n :: Nat) -> Id Nat n (Succ n) -> Void\nnoLoop n h = case h of {}\n")]

-- | matches on an identity whose right end is built by a constructor.
identityPrograms :: [(String, Text)]
identityPrograms =
    [ ("a constructor is injective", "sameNumber :: (m n :: Nat) -> Id Nat (Succ m) (Succ n) -> Id Nat m n\nsameNumber m n h = case h of { Refl -> Refl Nat m }\n")
    , ("two constructors are different", "noConfusion :: Id Bool True False -> Void\nnoConfusion h = case h of {}\n")
    , ("a variable on the left of a constant", "atZero :: (n :: Nat) -> Id Nat n Zero -> Vec Nat n -> Vec Nat Zero\natZero n h v = case h of { Refl -> v }\n")
    , ("a variable on the left of a constructor", "atNext :: (n m :: Nat) -> Id Nat n (Succ m) -> Vec Nat n -> Vec Nat (Succ m)\natNext n m h v = case h of { Refl -> v }\n")
    ]

-- | local functions that the lowering has no form for.
localPrograms :: [(String, Text)]
localPrograms =
    [ ("a local function that calls itself", "twice :: Nat -> Nat\ntwice n = go n\n  where\n    go Zero = Zero\n    go (Succ k) = Succ (Succ (go k))\n")
    , ("local functions that call each other", "parity :: Nat -> Bool\nparity n = ev n\n  where\n    ev Zero = True\n    ev (Succ k) = od k\n    od Zero = False\n    od (Succ k) = ev k\n")
    ]

-- | such a program lowers to nothing for that definition, and the gate refuses the module for it.
testUnread :: Context -> (String, Text) -> IO ()
testUnread base (label, source) = do
    updated <- checkText label base source
    let (failures, environment) = lowerCheckedContextCollecting updated
        invalid = collectGlobalEnvErrors environment
    assert (length failures == 1) (label ++ ": the lowering reports one form it cannot read: " ++ show failures)
    assert (null invalid) (label ++ ": the core was handed a wrong term: " ++ show invalid)
    assert (either (Text.isInfixOf "cannot read") (const False) (verifyModuleContext [] updated)) (label ++ ": a form the core cannot read does not stop the module, or the refusal does not say so")

{- | a let has the type of its body with the value put in, and nothing is skipped on the way.
the value is checked against its type also when the body never uses it, and a body that is wrong with
the value put in stays wrong.
-}
testLetRule :: IO ()
testLetRule = do
    let castThrough = Let (typeAt 1) typeSort (Application Explicit (Lambda Explicit (Bound 0) (Bound 0)) natType)
        nested = Let (typeAt 1) typeSort (Let (typeAt 1) (Bound 0) (Application Explicit (Lambda Explicit (Bound 0) (Bound 0)) natType))
        unused = Let natType natType (Application Explicit (Lambda Explicit typeSort (Bound 0)) natType)
        wrongInside = Let (typeAt 1) typeSort (Let natType natType (Application Explicit (Lambda Explicit (Bound 1) (Bound 0)) natType))
        wrongBody = Let (typeAt 1) typeSort (Application Explicit (Lambda Explicit (Bound 0) (Bound 0)) zero)
        closedOver = Lambda Explicit natType (Let (typeAt 1) typeSort (Application Explicit (Lambda Explicit (Bound 0) (Bound 0)) (identityOf (Bound 1))))
    assert (infer natEnv [] castThrough == Right typeSort) "a body that needs the value of a let is refused"
    assert (infer natEnv [] nested == Right typeSort) "a body that needs the values of two lets is refused"
    assert (isLeft (infer natEnv [] unused)) "a wrong value of a let that the body does not use is accepted"
    assert (isLeft (infer natEnv [] wrongInside)) "a wrong value of a let inside a let is accepted"
    assert (isLeft (infer natEnv [] wrongBody)) "a body that is wrong with the value put in is accepted"
    assert (isLeft (infer natEnv [] closedOver)) "a proposition passes for a type through a let"
  where
    identityOf index = foldl (Application Explicit) Identity [natType, index, index]

{- | a constant that builds a record under parameters is read field by field, at exactly its parameters.
the class of the fixture has one method on trees. the instance takes a number as its parameter, and
the method calls itself through the instance.
-}
testParameterizedDictionaries :: IO ()
testParameterizedDictionaries = do
    let looping = [NonTerminatingCoreDefinition (Identifier "instance#field0")]
        errorsOf call = collectGlobalEnvErrors (dictionaryEnv call)
    assert (null (errorsOf (methodOf (Bound 2) (Bound 0)))) ("a method that calls itself on a subtree is refused: " ++ show (errorsOf (methodOf (Bound 2) (Bound 0))))
    assert (null (errorsOf (methodOf (successor (Bound 2)) (Bound 0)))) "a method that calls itself on a subtree at another parameter is refused"
    assert (errorsOf (methodOf (Bound 2) (Bound 1)) == looping) "a method that calls itself on the same tree is accepted"
    assert (errorsOf (methodOf (Bound 2) (Application Explicit (Global (ConstructorRef (Identifier "Chain") (Identifier "Link"))) (Bound 1))) == looping) "a method that calls itself on a larger tree is accepted"
    assert (not (null (collectGlobalEnvErrors escaping))) "an instance that passes itself on without its argument is accepted"
    let incomplete = dictionaryEnv (Application Explicit (Application Explicit (Global (DefinitionRef (Identifier "method"))) (Global (DefinitionRef (Identifier "instance")))) (Bound 0))
        liftedField = Map.lookup (Identifier "instance#field0") (analysedDefinitions incomplete)
    assert (fmap (Set.member (Identifier "method") . coreDefRefs) liftedField == Just True) "a call of a method on an instance without its parameter is read as a call of the lifted method"
  where
    methodOf parameter argument = Application Explicit (Application Explicit (Global (DefinitionRef (Identifier "method"))) (Application Explicit (Global (DefinitionRef (Identifier "instance"))) parameter)) argument
    successor = Application Explicit (Global (ConstructorRef (Identifier "Nat") (Identifier "Succ")))
    escaping =
        (dictionaryEnv zero)
            { globalDefinitions = Map.insert (Identifier "instance") (Lambda Explicit natType (Application Explicit (Global (DefinitionRef (Identifier "instance"))) (Bound 0))) (globalDefinitions (dictionaryEnv zero))
            }

-- | chains, a record with one function from chains to numbers, the function that reads it, and an instance with a parameter whose method makes the given call.
dictionaryEnv :: Term -> GlobalEnv
dictionaryEnv call =
    natEnv
        { globalDataDeclarations =
            Map.union (globalDataDeclarations natEnv) . Map.fromList $
                [ (Identifier "Chain", DataDecl typeSort 0 (Map.fromList [(Identifier "End", chainType), (Identifier "Link", Pi Explicit chainType chainType)]))
                , (Identifier "Method", DataDecl typeSort 0 (Map.singleton (Identifier "MkMethod") (Pi Explicit methodType recordType)))
                ]
        , globalTypes = Map.fromList [(Identifier "method", Pi Explicit recordType methodType), (Identifier "instance", Pi Explicit natType recordType)]
        , globalDefinitions =
            Map.fromList
                [ (Identifier "method", Lambda Explicit recordType (Case (Bound 0) (Lambda Explicit recordType methodType) [ConstructorAlt (ConstructorRef (Identifier "Method") (Identifier "MkMethod")) 1 (Bound 0)]))
                , (Identifier "instance", Lambda Explicit natType (Application Explicit (Global (ConstructorRef (Identifier "Method") (Identifier "MkMethod"))) body))
                ]
        }
  where
    chainType = Global (DataRef (Identifier "Chain"))
    recordType = Global (DataRef (Identifier "Method"))
    methodType = Pi Explicit chainType natType
    body =
        Lambda Explicit chainType $
            Case
                (Bound 0)
                (Lambda Explicit chainType natType)
                [ ConstructorAlt (ConstructorRef (Identifier "Chain") (Identifier "End")) 0 zero
                , ConstructorAlt (ConstructorRef (Identifier "Chain") (Identifier "Link")) 1 call
                ]

-- | the natural numbers alone.
natEnv :: GlobalEnv
natEnv = emptyGlobalEnv{globalDataDeclarations = Map.singleton (Identifier "Nat") (DataDecl typeSort 0 (Map.fromList [(Identifier "Zero", natType), (Identifier "Succ", Pi Explicit natType natType)]))}

-- | the type of natural numbers.
natType :: Term
natType = Global (DataRef (Identifier "Nat"))

-- | zero.
zero :: Term
zero = Global (ConstructorRef (Identifier "Nat") (Identifier "Zero"))
