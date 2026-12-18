{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-07
-- modified: 2026-12-18
module CompilerErasureTests (testCompilerErasure) where

import AST (CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), Literal (..), Pattern (..), PrimOp (..), PrimType (..), Statement (..), UniverseLevel (..), Visibility (..), identifierLocalId, unIdentifier)
import Compiler.LIR (LAlt (..), LConTag (..), LDecl (..), LExpr (..), LModule (..), LPrimOp (..), LVar (..))
import Compiler.LIR.Erase (
    ConstructorTableError (..),
    EraseError (..),
    ErasureClass (..),
    GhostOrigin (..),
    buildConstructorTable,
    classifyType,
    eraseCheckedExpression,
    eraseContext,
    eraseExpression,
    eraseSelectedDefinitions,
    reachableDefinitions,
 )
import Compiler.LIR.Eval (EvalError (..), LValue (..), evalExpression, evalModule)
import Compiler.LIR.Lint (lintModule)
import Control.Exception (finally)
import Data.List (isInfixOf)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import qualified Module
import Parser (parseExpressionWith)
import Support (assert, defineOrDie, stripExpressionLocations)
import System.Directory (doesFileExist, removeFile)
import TypeChecker (Context (..), DataInfo (..), emptyContext)
import TypeChecker.Meta (rewriteSelfReferences)
import TypeChecker.Types (extendContextType)

typeUniverse :: Expression
typeUniverse = Universe (UFixed (-1))

var :: Identifier -> Expression
var = Variable

nat :: Expression
nat = var (Identifier "Nat")

identityOf :: Expression -> Expression -> Expression -> Expression
identityOf ty left right = Application Explicit (Application Explicit (Application Explicit Identity ty) left) right

syntheticData :: [Identifier] -> DataInfo
syntheticData constructors = DataInfo [] [] typeUniverse [(c, typeUniverse) | c <- constructors]

{- | verifies erasure classifications and compiler layout invariants.
each focused probe checks one callable or storage behavior against the context.
-}
testCompilerErasure :: Context -> IO ()
testCompilerErasure prelude = do
    let x = Identifier "x"
        a = Identifier "a"
        zero = var (Identifier "Zero")
        classify = classifyType prelude

    assert (classify typeUniverse == ErasedType) "universe is an erased type"
    assert (classify (identityOf nat zero zero) == ErasedProof) "saturated identity is a proof"
    assert (classify Identity == Computational) "bare Identity is a function"
    assert (classify (Application Explicit Identity nat) == Computational) "partial Identity is a function"
    assert (classify VoidType == ErasedEmpty) "Void is empty"
    assert (classify nat == Computational) "Nat is computational"
    assert (classify (PrimType PTInt) == Computational) "Int is computational"
    assert (classifyType (extendContextType a typeUniverse prelude) (var a) == Computational) "neutral type variable is computational"
    assert (classify (Pi Explicit x nat (identityOf nat (var x) (var x))) == ErasedProof) "proof family is erased"
    assert (classify (Pi Explicit a typeUniverse typeUniverse) == ErasedType) "type family is erased"
    assert (classify (Pi Explicit x nat nat) == Computational) "function type is computational"
    testImplicitConstructorSlot prelude
    testInstanceConstructorSlot prelude
    testEmptyDomainConstructorSlot prelude

    let table = buildConstructorTable prelude
        tagOf name = either (const Nothing) (Map.lookup (Identifier name)) table
    assert (tagOf "[]" == Just (LConTag 0 (Identifier "[]") 0)) "nil tag"
    assert (tagOf ":" == Just (LConTag 1 (Identifier ":") 2)) "cons tag keeps head and tail"
    assert (fmap conArity (tagOf "Pair") == Just 2) "Pair retains both fields"
    assert (tagOf "Just" == Just (LConTag 1 (Identifier "Just") 1)) "Just tag"

    let k = Identifier "K"
        box = Identifier "Box"
        withTypes types dataInfos = emptyContext{contextTypes = Map.union (Map.fromList types) (contextTypes emptyContext), contextData = Map.union (Map.fromList dataInfos) (contextData emptyContext)}
        arityOf context = fmap (fmap conArity . Map.lookup k) (buildConstructorTable context)
        boxType = Pi Explicit a typeUniverse (Pi Explicit x (var a) (Application Explicit (var box) (var a)))
        implicitType = Pi Implicit x (PrimType PTInt) (Pi Explicit (Identifier "y") (PrimType PTInt) (var box))

    assert
        (classifyType (withTypes [] [(Identifier "Never", syntheticData [])]) (var (Identifier "Never")) == ErasedEmpty)
        "empty data type is empty"
    assert (arityOf (withTypes [(k, boxType)] [(box, syntheticData [k])]) == Right (Just 1)) "type field erased, value field kept"
    assert (arityOf (withTypes [(k, implicitType)] [(box, syntheticData [k])]) == Right (Just 1)) "implicit field omitted"
    assert
        (buildConstructorTable (withTypes [] [(box, syntheticData [k])]) == Left (MissingConstructorType k))
        "missing constructor type"
    testModuleMetadataValidation
    testRequiredMetadata
    testUnrelatedMetadata
    let conflicting =
            withTypes
                [(k, var box), (Identifier "Other", var box)]
                [(Identifier "A", syntheticData [k]), (Identifier "B", syntheticData [Identifier "Other", k])]
    assert
        ( buildConstructorTable conflicting
            == Left (ConflictingConstructorTag k (LConTag 0 k 0) (LConTag 1 k 0))
        )
        "conflicting constructor tags"
    assert
        ( fmap (Map.lookup k) (buildConstructorTable (withTypes [(k, var box)] [(Identifier "A", syntheticData [k]), (Identifier "B", syntheticData [k])]))
            == Right (Just (LConTag 0 k 0))
        )
        "identical duplicate constructors are accepted once"

    testTermErasure prelude
    testFlatCases prelude

{- | adds constructor signatures and their owning data declarations to a context.
constructor signatures define callable slots and data entries define tags.
-}
extendConstructorContext :: Context -> [(Identifier, Expression)] -> [(Identifier, [Identifier])] -> Context
extendConstructorContext context signatures declarations =
    context
        { contextTypes = Map.union (Map.fromList signatures) (contextTypes context)
        , contextData =
            Map.union
                (Map.fromList [(name, syntheticData constructors) | (name, constructors) <- declarations])
                (contextData context)
        }

{- | checks that an implicit computational constructor has one callable slot.
its argument is accepted at runtime but does not increase constructor arity.
-}
testImplicitConstructorSlot :: Context -> IO ()
testImplicitConstructorSlot prelude =
    let dataName = Identifier "ImplicitCallableData"
        constructorName = Identifier "ImplicitCallable"
        binder = Identifier "implicitValue"
        constructorType = Pi Implicit binder (PrimType PTInt) (var dataName)
        context =
            extendConstructorContext
                prelude
                [(constructorName, constructorType)]
                [(dataName, [constructorName])]
     in do
            assert (classifyType context (PrimType PTInt) == Computational) "implicit constructor input is computational"
            assert
                ( case (buildConstructorTable context, eraseCheckedExpression context (var constructorName) constructorType) of
                    (Right constructors, Right callable@(LLam _ (LCon tag []))) ->
                        conName tag == constructorName
                            && conArity tag == 0
                            && Map.lookup constructorName constructors == Just tag
                            && evalExpression (LModule constructors Map.empty) (LApp callable (LLit (LitInt 5)))
                                == Right (LValCon tag [])
                    _ -> False
                )
                "an implicit computational constructor keeps a slot but no payload"

{- | checks that an instance computational constructor retains a callable slot.
the dictionary binder is runtime relevant but is not a stored constructor field.
-}
testInstanceConstructorSlot :: Context -> IO ()
testInstanceConstructorSlot prelude =
    let dataName = Identifier "InstanceCallableData"
        constructorName = Identifier "InstanceCallable"
        binder = Identifier "instanceValue"
        domain = Application Explicit (var (Identifier "Eq")) (PrimType PTInt)
        constructorType = Pi Instance binder domain (var dataName)
        context =
            extendConstructorContext
                prelude
                [(constructorName, constructorType)]
                [(dataName, [constructorName])]
     in do
            assert (classifyType context domain == Computational) "instance constructor dictionary is computational"
            assert
                ( case (buildConstructorTable context, eraseCheckedExpression context (var constructorName) constructorType) of
                    (Right constructors, Right callable@(LLam _ (LCon tag []))) ->
                        conName tag == constructorName
                            && conArity tag == 0
                            && Map.lookup constructorName constructors == Just tag
                            && evalExpression (LModule constructors Map.empty) (LApp callable (LLit (LitInt 5)))
                                == Right (LValCon tag [])
                    _ -> False
                )
                "an instance computational constructor keeps a slot but no payload"

{- | checks an empty-domain constructor prefix without supplying a source value.
the erased argument becomes one unit token and never forces the aborting term.
-}
testEmptyDomainConstructorSlot :: Context -> IO ()
testEmptyDomainConstructorSlot prelude = do
    context <-
        defineOrDie
            prelude
            ( Text.unlines
                [ "data EmptyThenInt = EmptyThenInt Void Int"
                , "emptyPrefix :: Void -> Int -> EmptyThenInt"
                , "emptyPrefix value = EmptyThenInt (abort Void value)"
                ]
            )
    assert (classifyType context VoidType == ErasedEmpty) "the explicit constructor input is empty"
    case eraseSelectedDefinitions context [Identifier "emptyPrefix"] of
        Right lmodule -> do
            assert (lintModule lmodule == Right ()) "the empty-domain constructor slot lints"
            assert
                ( case Map.lookup (Identifier "emptyPrefix") (lmoduleDeclarations lmodule) of
                    Just (LDecl _ _ (LLam _ (LApp (LLam _ (LLam payload (LCon tag [LVarRef stored]))) LUnitErased))) ->
                        conName tag == Identifier "EmptyThenInt" && conArity tag == 1 && payload == stored
                    _ -> False
                )
                "the empty-domain binder keeps a slot but not a payload"
            assert
                ( case Map.lookup (Identifier "EmptyThenInt") (lmoduleConstructors lmodule) of
                    Just tag ->
                        evalExpression lmodule (LApp (LApp (LGlobal (Identifier "emptyPrefix")) LUnitErased) (LLit (LitInt 31)))
                            == Right (LValCon tag [LValLit (LitInt 31)])
                    Nothing -> False
                )
                "the erased unit does not force the empty-domain argument"
        Left failures -> assert False ("empty-domain constructor erasure failed: " ++ show failures)

malformedConstructorContext :: Context
malformedConstructorContext =
    emptyContext
        { contextData = Map.insert (Identifier "Box") (syntheticData [Identifier "K"]) (contextData emptyContext)
        }

{- | verifies module erasure still validates the whole constructor table.
strict module validation reports malformed metadata even for an empty selection.
-}
testModuleMetadataValidation :: IO ()
testModuleMetadataValidation =
    assert
        ( eraseSelectedDefinitions malformedConstructorContext []
            == Left [ConstructorTableFailure (MissingConstructorType (Identifier "K"))]
        )
        "module erasure still validates constructor metadata eagerly"

{- | verifies a referenced constructor still requests its missing type entry.
the eraser must propagate the constructor-table failure instead of hiding it.
-}
testRequiredMetadata :: IO ()
testRequiredMetadata =
    assert
        ( eraseCheckedExpression malformedConstructorContext (var (Identifier "K")) (PrimType PTInt)
            == Left (ConstructorTableFailure (MissingConstructorType (Identifier "K")))
        )
        "referenced constructors still require valid metadata"

{- | verifies unrelated checked literals do not validate constructor metadata.
expression erasure should build only the metadata needed by that expression.
-}
testUnrelatedMetadata :: IO ()
testUnrelatedMetadata =
    assert
        ( eraseCheckedExpression malformedConstructorContext (Literal (LitInt 7)) (PrimType PTInt)
            == Right (LLit (LitInt 7))
        )
        "unrelated checked literals ignore malformed constructor metadata"

testTermErasure :: Context -> IO ()
testTermErasure prelude = do
    let a = Identifier "a"
        x = Identifier "x"
        int = PrimType PTInt
        three = Literal (LitInt 3)
        zero = var (Identifier "Zero")
        refl = Application Explicit (Application Explicit Reflexivity nat) zero
        polymorphicIdentity = Lambda Explicit a (Just typeUniverse) (Lambda Explicit x (Just (var a)) (var x))
        erase = eraseExpression prelude
        runtime = LModule Map.empty Map.empty
        applyTo function argument = Application Explicit function argument
        isLambdaOver body lowered = case lowered of
            LLam v inner -> body v inner
            _ -> False
        caseBranch pattern = CaseBranch pattern [GuardedRhs [] three] []

    assert
        (isLambdaOver (\v inner -> inner == LVarRef v) `onRight` erase polymorphicIdentity)
        "type binder disappears from a polymorphic identity"
    assert
        (isLambdaOver (\v inner -> inner == LVarRef v) `onRight` erase (Lambda Implicit x (Just int) (var x)))
        "computational implicit binder is kept"
    assert
        (evalExpression runtime `onRight'` erase (applyTo (applyTo polymorphicIdentity int) three) == Just (Right (LValLit (LitInt 3))))
        "type argument is dropped and the identity evaluates"
    assert
        ( erase (applyTo (Lambda Explicit (Identifier "p") (Just (identityOf nat zero zero)) three) refl)
            == Right (LApp (LLam (LVar 0) (LLit (LitInt 3))) LUnitErased)
        )
        "an explicit proof lambda keeps a unit runtime argument"
    let proofRead = Identifier "proofRead"
        proofDomain = identityOf nat zero zero
        ghostContext =
            prelude
                { contextTypes = Map.insert proofRead (Pi Explicit (Identifier "p") proofDomain int) (contextTypes prelude)
                , contextValues = Map.insert proofRead (Lambda Explicit (Identifier "p") (Just proofDomain) (var (Identifier "p"))) (contextValues prelude)
                }
    assert
        (eraseSelectedDefinitions ghostContext [proofRead] == Left [UnavailableRuntimeArgument proofRead (GhostParameter proofRead 0)])
        "an explicit proof slot never exposes its erased argument"
    assert (erase (Let x (Just typeUniverse) int three) == Right (LLit (LitInt 3))) "let bound to a type is dropped"
    assert
        ( case erase (Let x (Just int) three (var x)) of
            Right (LLet v (LLit (LitInt 3)) (LVarRef w)) -> v == w
            _ -> False
        )
        "let bound to a value is kept"

    let addition = applyTo (applyTo (PrimOp IntAdd) (Literal (LitInt 1))) (Literal (LitInt 2))
    assert
        ( case erase (PrimOp IntAdd) of
            Right (LLam v (LLam w (LPrim (LPrimPure IntAdd) [LVarRef v', LVarRef w']))) -> v == v' && w == w'
            _ -> False
        )
        "bare primitive eta-expands"
    assert (evalExpression runtime `onRight'` erase addition == Just (Right (LValLit (LitInt 3)))) "applied primitive evaluates"

    let motive = Lambda Explicit (Identifier "z") (Just nat) (Lambda Explicit (Identifier "e") (Just (identityOf nat zero (var (Identifier "z")))) nat)
        baseCase = applyTo (var (Identifier "Succ")) zero
        jTerm = foldl applyTo J [nat, zero, motive, baseCase, zero, refl]
        abortTerm = Lambda Explicit (Identifier "v") (Just VoidType) (applyTo (applyTo Abort int) (var (Identifier "v")))
    assert
        ( case erase jTerm of
            Right (LCon tag [LGlobal zeroName]) -> conName tag == Identifier "Succ" && zeroName == Identifier "Zero"
            _ -> False
        )
        "J erases to its base case"
    assert
        (erase abortTerm == Right (LLam (LVar 0) LUnreachable))
        "an empty-domain function keeps its delayed unreachable body"

    assert
        ( case erase (Case zero Nothing [caseBranch (PatCon (Identifier "Zero") []), caseBranch (PatCon (Identifier "Succ") [PatWild])]) of
            Right (LLet _ _ (LCase _ [LAltCon _ [] _, LAltCon _ [_] _, LAltDefault LUnreachable])) -> True
            _ -> False
        )
        "a flat constructor case erases with a trailing unreachable default"
    assert
        ( case erase (PrimOp IntFold) of
            Right (LLam _ (LLam _ (LLam _ (LLetRec _ _)))) -> True
            _ -> False
        )
        "bare IntFold eta-expands over limit, start and step"
    assert
        ( case erase (PrimOp IOPure) of
            Right (LLam _ (LLam _ (LVarRef _))) -> True
            _ -> False
        )
        "bare IOPure is a value-then-world closure"
    assert
        ( case erase (PrimOp IOPutStr) of
            Right (LLam _ (LLam _ (LPrim (LPrimIO IOPutStr) [_, _]))) -> True
            _ -> False
        )
        "bare IOPutStr is a string-then-world closure"

    withDefinitions <-
        defineOrDie prelude "runtimeId :: Int -> Int\nruntimeId n = n\n\nproofDef :: Id Nat Zero Zero\nproofDef = Refl Nat Zero\n"
    let runtimeIdentifier = Identifier "runtimeId"
        selected = eraseSelectedDefinitions withDefinitions [runtimeIdentifier, Identifier "proofDef", runtimeIdentifier]
    assert
        ( case selected of
            Right lmodule ->
                Map.keys (lmoduleDeclarations lmodule) == [runtimeIdentifier]
                    && lintModule lmodule == Right ()
                    && (evalExpression lmodule (LApp (LGlobal runtimeIdentifier) (LLit (LitInt 9))) == Right (LValLit (LitInt 9)))
            Left _ -> False
        )
        "selected lowering keeps only the computational declaration and it runs"
    assert
        ( case eraseSelectedDefinitions prelude [Identifier "unit", Identifier "pair"] of
            Right lmodule -> Map.keys (lmoduleDeclarations lmodule) == [Identifier "pair", Identifier "unit"]
            Left _ -> False
        )
        "constructor-named globals erase"

    let rawId = Identifier "rawId"
        rawContext =
            prelude
                { contextTypes = Map.insert rawId (Pi Explicit (Identifier "_") int int) (contextTypes prelude)
                , contextValues = Map.insert rawId (Lambda Explicit x Nothing (var x)) (contextValues prelude)
                }
    assert
        ( case eraseSelectedDefinitions rawContext [rawId] of
            Right lmodule -> case Map.lookup rawId (lmoduleDeclarations lmodule) of
                Just (LDecl _ _ (LLam v (LVarRef w))) -> v == w
                _ -> False
            Left _ -> False
        )
        "unannotated lambda takes its domain from the expected type"

    let poly = Identifier "poly"
        metaUse = Identifier "metaUse"
        metaContext =
            prelude
                { contextTypes =
                    Map.union
                        (Map.fromList [(poly, Pi Implicit a typeUniverse (Pi Explicit x (var a) (var a))), (metaUse, int)])
                        (contextTypes prelude)
                , contextValues =
                    Map.union
                        ( Map.fromList
                            [ (poly, Lambda Implicit a (Just typeUniverse) (Lambda Explicit x (Just (var a)) (var x)))
                            , (metaUse, applyTo (Application Implicit (var poly) (MetaVar 9001)) three)
                            ]
                        )
                        (contextValues prelude)
                }
    assert
        ( case eraseSelectedDefinitions metaContext [poly, metaUse] of
            Right lmodule -> evalModule lmodule metaUse == Right (LValLit (LitInt 3))
            Left _ -> False
        )
        "residual metas in erased arguments are not re-elaborated"

    let shadowed = Identifier "shadowed"
        shadowContext =
            prelude
                { contextTypes = Map.insert shadowed (Pi Explicit x int (Pi Explicit x typeUniverse int)) (contextTypes prelude)
                , contextValues =
                    Map.insert shadowed (Lambda Explicit x (Just int) (Lambda Explicit x (Just typeUniverse) (var x))) (contextValues prelude)
                }
    assert
        (eraseSelectedDefinitions shadowContext [shadowed] == Left [UnsupportedErasureExpression (var x)])
        "an erased binder shadows an outer runtime binder"

    assert
        ( case eraseSelectedDefinitions prelude [Identifier "+"] of
            Right lmodule -> lintModule lmodule == Right ()
            Left _ -> False
        )
        "class selector with unannotated lambdas erases and lints"

    assert
        (eraseSelectedDefinitions prelude [Identifier "noSuchDefinition"] == Left [MissingDefinitionType (Identifier "noSuchDefinition")])
        "missing definition type"
    assert
        ( eraseSelectedDefinitions (prelude{contextTypes = Map.insert (Identifier "typedOnly") int (contextTypes prelude)}) [Identifier "typedOnly"]
            == Left [MissingDefinitionValue (Identifier "typedOnly")]
        )
        "missing definition value"
  where
    onRight predicate result = either (const False) predicate result
    onRight' function result = either (const Nothing) (Just . function) result

{- | verifies flat applications and cases erase without forcing erased values.
the source is checked once, then selected definitions are inspected and run.
-}
testFlatCases :: Context -> IO ()
testFlatCases prelude = do
    context <-
        defineOrDie prelude $
            Text.unlines
                [ "litCase :: Int -> Int"
                , "litCase 3 = 30"
                , "litCase _ = 0"
                , "wholeCase :: Int -> Int"
                , "wholeCase n = case n of"
                , "    0 -> 1"
                , "    other -> other + 1"
                , "voidCase :: Void -> Nat"
                , "voidCase v = case v of {}"
                , "reflUse :: {x y :: Nat} -> Id Nat x y -> Nat -> Nat"
                , "reflUse p n = case p of { Refl -> n }"
                , "reflVal :: Id Int x y -> Int"
                , "reflVal prf = case prf of { Refl _ v -> v }"
                , "reflValUse :: Int"
                , "reflValUse = reflVal (Refl Int 9)"
                , "nestedCase :: Maybe Nat -> Nat"
                , "nestedCase m = case m of { Just (Succ n) -> n; _ -> Zero }"
                , "guardedCase :: Maybe Int -> Int"
                , "guardedCase m = case m of"
                , "    Just x | x > 0 -> x"
                , "           | otherwise -> 0"
                , "    _ -> 1"
                , "proofMaybe :: Maybe (Id Nat Zero Zero)"
                , "proofMaybe = Just (Refl Nat Zero)"
                , "proofMaybeCase :: Nat"
                , "proofMaybeCase = case proofMaybe of"
                , "    Just _ -> Succ Zero"
                , "    Nothing -> Zero"
                , "data Wrap (a :: Type) = Wrap a"
                , "data ProofArg = ProofArg (Id Nat Zero Zero) Int"
                , "saturatedProofArg :: ProofArg"
                , "saturatedProofArg = ProofArg (Refl Nat Zero) 7"
                , "partialProofArg :: Int -> ProofArg"
                , "partialProofArg = ProofArg (Refl Nat Zero)"
                , "proofArgValue :: ProofArg -> Int"
                , "proofArgValue (ProofArg _ value) = value"
                , "data ProofAfter = ProofAfter Int (Id Nat Zero Zero)"
                , "partialProofAfter :: Id Nat Zero Zero -> ProofAfter"
                , "partialProofAfter = ProofAfter 8"
                , "proofAfterValue :: ProofAfter -> Int"
                , "proofAfterValue (ProofAfter value _) = value"
                , "constructorPair :: Pair (Int -> ProofArg) Int"
                , "constructorPair = Pair (ProofArg (Refl Nat Zero)) 9"
                , "constructorPairCall :: ProofArg"
                , "constructorPairCall = case constructorPair of { Pair constructor _ -> constructor 10 }"
                , "proofWrapped :: Wrap (Id Nat Zero Zero -> Int)"
                , "proofWrapped = Wrap (\\p -> 11)"
                , "voidWrapped :: Wrap (Void -> Int)"
                , "voidWrapped = Wrap (\\value -> abort Int value)"
                , "wrappedProofCall :: Int"
                , "wrappedProofCall = case proofWrapped of { Wrap f -> f (Refl Nat Zero) }"
                , "proofLambdaPartial :: Int -> Int"
                , "proofLambdaPartial = (\\p -> \\n -> n) (Refl Nat Zero)"
                , "proofLambdaPartialCall :: Int"
                , "proofLambdaPartialCall = proofLambdaPartial 13"
                , "intMaybe :: Maybe Int"
                , "intMaybe = Just 7"
                , "intMaybeCase :: Int"
                , "intMaybeCase = case intMaybe of"
                , "    Just n -> n"
                , "    Nothing -> 0"
                , "data Tagged = Tagged (Id Nat Zero Zero) Int"
                , "taggedValue :: Tagged"
                , "taggedValue = Tagged (Refl Nat Zero) 5"
                , "taggedCase :: Int"
                , "taggedCase = case taggedValue of"
                , "    Tagged _ n -> n"
                , "justFn :: Int -> Maybe Int"
                , "justFn = Just"
                , "justFnUse :: Int"
                , "justFnUse = case justFn 4 of"
                , "    Just n -> n"
                , "    Nothing -> 0"
                , "ignoreProof :: {a :: Type} -> a -> Int"
                , "ignoreProof _ = 7"
                , "proofCall :: Int"
                , "proofCall = ignoreProof (Refl Nat Zero)"
                , "idAt :: {a :: Type} -> a -> a"
                , "idAt x = x"
                , "idCall :: Int"
                , "idCall = idAt 3"
                , "inlineProof :: Int"
                , "inlineProof = (\\{a :: Type} (x :: a) -> 7) (Refl Nat Zero)"
                , "typeArg :: (a :: Type) -> a -> a"
                , "typeArg a x = x"
                , "typeCall :: Int"
                , "typeCall = typeArg Int 3"
                , "pairArgs :: {a :: Type} -> a -> Int -> Int"
                , "pairArgs _ n = n"
                , "partialProof :: Int -> Int"
                , "partialProof = pairArgs (Refl Nat Zero)"
                , "partialUse :: Int"
                , "partialUse = partialProof 5"
                , "sumTo :: Int -> Int"
                , "sumTo n = primIntFold n 0 (\\i acc -> acc + i)"
                , "pureBind :: IO Int"
                , "pureBind = primIOBind (primIOPure 3) (\\x -> primIOPure (x + 1))"
                , "proofIO :: IO (Id Nat Zero Zero)"
                , "proofIO = primIOPure (Refl Nat Zero)"
                , "putStrAct :: IO Unit"
                , "putStrAct = primIOPutStr \"a\""
                , "putStrLnAct :: IO Unit"
                , "putStrLnAct = primIOPutStrLn \"a\""
                , "getLineAct :: IO String"
                , "getLineAct = primIOGetLine"
                , "readAct :: IO String"
                , "readAct = primIOReadFile \"p\""
                , "writeAct :: IO Unit"
                , "writeAct = primIOWriteFile \"p\" \"c\""
                , "lazyUnused :: IO Int"
                , "lazyUnused = let unused = primIOPutStrLn \"no\" in primIOPure 7"
                , "asCase :: Maybe Nat -> Pair (Maybe Nat) Nat"
                , "asCase m = case m of"
                , "    j@(Just (Succ n)) -> Pair j n"
                , "    _ -> Pair Nothing Zero"
                , "listCase :: [Nat] -> Nat"
                , "listCase xs = case xs of"
                , "    [a, b] -> a"
                , "    _ -> Zero"
                , "stringCase :: [Char] -> Int"
                , "stringCase s = case s of"
                , "    \"ab\" -> 1"
                , "    _ -> 0"
                , "patGuardCase :: Maybe Int -> Int"
                , "patGuardCase m = case m of"
                , "    Just x | Just y <- (if x > 0 then Just (x + 1) else Nothing) -> y"
                , "    _ -> 0"
                , "orderCase :: Int -> Int"
                , "orderCase n = case n of"
                , "    m | m > 10 -> 1"
                , "      | m > 5 -> 2"
                , "    _ -> 3"
                , "whereValue :: Maybe Int -> Int"
                , "whereValue m = case m of"
                , "    Just v -> w"
                , "      where w = v + 1"
                , "    Nothing -> 0"
                , "nestedWhere :: Maybe (Pair Nat Int) -> Int"
                , "nestedWhere m = case m of"
                , "    Just (Pair _ y) -> w"
                , "      where w = y + 1"
                , "    _ -> 0"
                , "eqWhere :: Int -> Int"
                , "eqWhere x = y + 1"
                , "  where"
                , "    y = x * 2"
                , "depOrder :: Int -> Int"
                , "depOrder n = result"
                , "  where"
                , "    result = helper n"
                , "    helper :: Int -> Int"
                , "    helper x = x + 1"
                , "recWhere :: Nat -> Nat"
                , "recWhere n = go n"
                , "  where"
                , "    go :: Nat -> Nat"
                , "    go Zero = Zero"
                , "    go (Succ m) = go m"
                , "mutualWhere :: Nat -> Bool"
                , "mutualWhere n = isE n"
                , "  where"
                , "    isE :: Nat -> Bool"
                , "    isE Zero = True"
                , "    isE (Succ k) = isO k"
                , "    isO :: Nat -> Bool"
                , "    isO Zero = False"
                , "    isO (Succ k) = isE k"
                , "erasedWhere :: Int -> Int"
                , "erasedWhere x = x"
                , "  where"
                , "    proof :: Id Nat Zero Zero"
                , "    proof = Refl Nat Zero"
                , "closureG :: Int -> Int"
                , "closureG x = primIntAdd x 1"
                , "closureF :: Int -> Int"
                , "closureF x = closureG x"
                , "whereCase :: Int -> Int"
                , "whereCase x = case x of"
                , "    0 -> k"
                , "      where k = 5"
                , "    _ -> x"
                ]
    let select names = eraseSelectedDefinitions context (map Identifier names)
        linted names = case select names of
            Right lmodule | lintModule lmodule == Right () -> Just lmodule
            _ -> Nothing
        constructor lmodule name arguments = case Map.lookup (Identifier name) (lmoduleConstructors lmodule) of
            Just tag -> LCon tag arguments
            Nothing -> LUnreachable
        valueOf lmodule name arguments = case Map.lookup (Identifier name) (lmoduleConstructors lmodule) of
            Just tag -> LValCon tag arguments
            Nothing -> LValErased
        global = LGlobal . Identifier
        int n = LLit (LitInt n)
        run lmodule expression = evalExpression lmodule expression

    assert
        ( case linted ["not"] of
            Just m ->
                run m (LApp (global "not") (constructor m "True" [])) == Right (valueOf m "False" [])
                    && run m (LApp (global "not") (constructor m "False" [])) == Right (valueOf m "True" [])
            Nothing -> False
        )
        "not lints and evaluates"
    assert
        ( case linted ["length"] of
            Just m ->
                let list = constructor m ":" [int 1, constructor m ":" [int 2, constructor m "[]" []]]
                 in run m (LApp (global "length") list) == Right (LValLit (LitInt 2))
            Nothing -> False
        )
        "recursive length lints and evaluates"
    assert
        ( case linted ["litCase"] of
            Just m -> run m (LApp (global "litCase") (int 3)) == Right (LValLit (LitInt 30)) && run m (LApp (global "litCase") (int 4)) == Right (LValLit (LitInt 0))
            Nothing -> False
        )
        "literal case with default"
    assert
        ( case linted ["wholeCase"] of
            Just m ->
                let shape = case Map.lookup (Identifier "wholeCase") (lmoduleDeclarations m) of
                        Just (LDecl _ _ (LLam _ (LLet _ _ (LCase _ [LAltLit _ _, LAltDefault _])))) -> True
                        _ -> False
                 in shape
                        && run m (LApp (global "wholeCase") (int 5)) == Right (LValLit (LitInt 6))
                        && run m (LApp (global "wholeCase") (int 0)) == Right (LValLit (LitInt 1))
            Nothing -> False
        )
        "variable default binds the scrutinee once"
    assert
        ( case linted ["voidCase"] of
            Just m ->
                fmap ldeclBody (Map.lookup (Identifier "voidCase") (lmoduleDeclarations m)) == Just (LLam (LVar 0) LUnreachable)
                    && case evalModule m (Identifier "voidCase") of
                        Right LValClosure{} -> evalExpression m (LApp (LGlobal (Identifier "voidCase")) LUnitErased) == Left UnreachableReached
                        _ -> False
            Nothing -> False
        )
        "an empty Void case stays inside its function body"
    assert
        ( case linted ["voidWrapped"] of
            Just m ->
                ( case evalModule m (Identifier "voidWrapped") of
                    Right (LValCon tag [LValClosure{}]) -> conName tag == Identifier "Wrap"
                    _ -> False
                )
                    && case Map.lookup (Identifier "Wrap") (lmoduleConstructors m) of
                        Just tag ->
                            evalExpression
                                m
                                (LCase (LGlobal (Identifier "voidWrapped")) [LAltCon tag [LVar 99] (LApp (LVarRef (LVar 99)) LUnitErased)])
                                == Left UnreachableReached
                        Nothing -> False
            Nothing -> False
        )
        "a void-input function stays in its container until called"
    assert
        ( case linted ["reflUse"] of
            Just m -> case Map.lookup (Identifier "reflUse") (lmoduleDeclarations m) of
                Just (LDecl _ _ body) -> case body of
                    LLam _ (LLam _ (LLam _ (LLam n (LVarRef r)))) -> n == r
                    _ -> False
                _ -> False
            Nothing -> False
        )
        "Refl proof input has a unit slot while the branch returns its value"
    assert
        ( case linted ["reflVal", "reflValUse"] of
            Just m -> evalModule m (Identifier "reflValUse") == Right (LValLit (LitInt 9))
            Nothing -> False
        )
        "Refl binds the computational endpoint"

    assert
        ( case linted ["proofMaybe", "proofMaybeCase"] of
            Just m ->
                fmap ldeclBody (Map.lookup (Identifier "proofMaybe") (lmoduleDeclarations m)) == Just (constructor m "Just" [LUnitErased])
                    && evalModule m (Identifier "proofMaybeCase") == Right (valueOf m "Succ" [valueOf m "Zero" []])
            Nothing -> False
        )
        "a proof instantiation keeps the uniform Just layout"
    assert
        ( case linted ["partialProofArg", "proofArgValue"] of
            Just m -> case Map.lookup (Identifier "partialProofArg") (lmoduleDeclarations m) of
                Just (LDecl _ _ (LApp (LLam _ (LLam payload (LCon tag [LVarRef stored]))) LUnitErased)) ->
                    conName tag == Identifier "ProofArg" && conArity tag == 1 && payload == stored
                _ -> False
            Nothing -> False
        )
        "a proof-first constructor keeps its callable slot after partial application"

    assert
        ( case linted ["partialProofAfter"] of
            Just m -> case Map.lookup (Identifier "partialProofAfter") (lmoduleDeclarations m) of
                Just (LDecl _ _ (LApp (LLam payload (LLam proof (LCon tag [LVarRef stored]))) (LLit (LitInt 8)))) ->
                    conName tag == Identifier "ProofAfter" && conArity tag == 1 && payload == stored && proof /= stored
                _ -> False
            Nothing -> False
        )
        "a proof-last constructor keeps its callable slot after partial application"

    assert
        ( case linted ["constructorPair"] of
            Just m -> case Map.lookup (Identifier "constructorPair") (lmoduleDeclarations m) of
                Just
                    ( LDecl
                            _
                            _
                            ( LCon
                                    pairTag
                                    [ LApp (LLam _ (LLam payload (LCon proofTag [LVarRef stored]))) LUnitErased
                                        , LLit (LitInt 9)
                                        ]
                                )
                        ) -> conName pairTag == Identifier "Pair" && conArity pairTag == 2 && conName proofTag == Identifier "ProofArg" && conArity proofTag == 1 && payload == stored
                _ -> False
            Nothing -> False
        )
        "a partially applied constructor keeps its remaining slot when stored in a pair"

    assert
        ( case linted ["saturatedProofArg"] of
            Just m ->
                case Map.lookup (Identifier "saturatedProofArg") (lmoduleDeclarations m) of
                    Just (LDecl _ _ (LCon tag [LLit (LitInt 7)])) -> conName tag == Identifier "ProofArg" && conArity tag == 1
                    _ -> False
            Nothing -> False
        )
        "a saturated constructor stores only its computational payload"

    assert
        ( case linted ["proofWrapped", "wrappedProofCall"] of
            Just m ->
                ( case fmap ldeclBody (Map.lookup (Identifier "proofWrapped") (lmoduleDeclarations m)) of
                    Just (LCon tag [LLam _ (LLit (LitInt 11))]) -> conName tag == Identifier "Wrap" && conArity tag == 1
                    _ -> False
                )
                    && evalModule m (Identifier "wrappedProofCall") == Right (LValLit (LitInt 11))
            Nothing -> False
        )
        "a proof lambda transported through Wrap keeps its call slot"

    assert
        ( case linted ["proofLambdaPartial", "proofLambdaPartialCall"] of
            Just m -> evalModule m (Identifier "proofLambdaPartialCall") == Right (LValLit (LitInt 13))
            Nothing -> False
        )
        "partial application retains an explicit proof lambda slot"

    assert
        ( case linted ["intMaybe", "intMaybeCase"] of
            Just m ->
                fmap ldeclBody (Map.lookup (Identifier "intMaybe") (lmoduleDeclarations m)) == Just (constructor m "Just" [int 7])
                    && evalModule m (Identifier "intMaybeCase") == Right (LValLit (LitInt 7))
            Nothing -> False
        )
        "a computational instantiation is unchanged"

    assert
        ( case linted ["taggedValue", "taggedCase"] of
            Just m ->
                fmap ldeclBody (Map.lookup (Identifier "taggedValue") (lmoduleDeclarations m)) == Just (constructor m "Tagged" [int 5])
                    && evalModule m (Identifier "taggedCase") == Right (LValLit (LitInt 5))
            Nothing -> False
        )
        "an explicit proof field is not stored"

    assert
        ( case linted ["justFn", "justFnUse"] of
            Just m -> evalModule m (Identifier "justFnUse") == Right (LValLit (LitInt 4))
            Nothing -> False
        )
        "a partial constructor still works"

    let declBody m name = fmap ldeclBody (Map.lookup (Identifier name) (lmoduleDeclarations m))
        applied name arguments = foldl LApp (global name) arguments

    assert
        ( case linted ["ignoreProof", "proofCall"] of
            Just m ->
                (case declBody m "ignoreProof" of Just (LLam _ (LLit (LitInt 7))) -> True; _ -> False)
                    && declBody m "proofCall" == Just (applied "ignoreProof" [LUnitErased])
                    && evalModule m (Identifier "proofCall") == Right (LValLit (LitInt 7))
            Nothing -> False
        )
        "a neutral argument stays a runtime argument at a proof instantiation"

    assert
        ( case linted ["idAt", "idCall"] of
            Just m -> declBody m "idCall" == Just (applied "idAt" [int 3]) && evalModule m (Identifier "idCall") == Right (LValLit (LitInt 3))
            Nothing -> False
        )
        "computational instantiation is unchanged"

    assert
        ( case linted ["inlineProof"] of
            Just m -> evalModule m (Identifier "inlineProof") == Right (LValLit (LitInt 7))
            Nothing -> False
        )
        "an inline polymorphic lambda at a proof type keeps its runtime argument"

    assert
        ( case linted ["typeArg", "typeCall"] of
            Just m ->
                (case declBody m "typeArg" of Just (LLam _ (LVarRef _)) -> True; _ -> False)
                    && declBody m "typeCall" == Just (applied "typeArg" [int 3])
                    && evalModule m (Identifier "typeCall") == Right (LValLit (LitInt 3))
            Nothing -> False
        )
        "a Type argument is still dropped"

    assert
        ( case linted ["pairArgs", "partialProof", "partialUse"] of
            Just m ->
                declBody m "partialProof" == Just (applied "pairArgs" [LUnitErased])
                    && evalModule m (Identifier "partialUse") == Right (LValLit (LitInt 5))
            Nothing -> False
        )
        "a partial polymorphic application is a closure of the remaining arity"

    assert (linted ["transport"] /= Nothing) "J applied to extra arguments still erases"

    assert
        ( case linted ["sumTo"] of
            Just m ->
                let call n = run m (LApp (global "sumTo") (int n))
                    rendered = maybe "" show (fmap ldeclBody (Map.lookup (Identifier "sumTo") (lmoduleDeclarations m)))
                 in call 5 == Right (LValLit (LitInt 10))
                        && call 0 == Right (LValLit (LitInt 0))
                        && call (-3) == Right (LValLit (LitInt 0))
                        && "LLetRec" `isInfixOf` rendered
                        && not ("IntFold" `isInfixOf` rendered)
            Nothing -> False
        )
        "IntFold lowers to a recursive loop"

    let world = LUnitErased
        action name = LApp (global name) world
    assert
        ( case linted ["pureBind"] of
            Just m -> run m (action "pureBind") == Right (LValLit (LitInt 4))
            Nothing -> False
        )
        "pure and bind compose world closures"
    assert
        ( case linted ["proofIO"] of
            Just m -> run m (action "proofIO") == Right LValErased
            Nothing -> False
        )
        "IOPure at a proof type keeps its runtime argument"
    assert
        ( case linted ["getLineAct"] of
            Just m -> case declBody m "getLineAct" of
                Just (LLam w (LPrim (LPrimIO IOGetLine) [LVarRef w'])) -> w == w'
                _ -> False
            Nothing -> False
        )
        "getLine is a world closure"
    assert
        ( and
            [ case linted [name] of
                Just m -> run m (action name) == Left (UnsupportedPrimitive (LPrimIO operation))
                Nothing -> False
            | (name, operation) <-
                [ ("putStrAct", IOPutStr)
                , ("putStrLnAct", IOPutStrLn)
                , ("getLineAct", IOGetLine)
                , ("readAct", IOReadFile)
                , ("writeAct", IOWriteFile)
                ]
            ]
        )
        "forcing an effectful action reports the unsupported primitive"
    assert
        ( case linted ["lazyUnused"] of
            Just m -> run m (action "lazyUnused") == Right (LValLit (LitInt 7))
            Nothing -> False
        )
        "an unused effectful action is never forced"

    let just m x = constructor m "Just" [x]
        nothing m = constructor m "Nothing" []
        zeroC m = constructor m "Zero" []
        succC m x = constructor m "Succ" [x]
        justV m x = valueOf m "Just" [x]
        zeroV m = valueOf m "Zero" []
        succV m x = valueOf m "Succ" [x]
        list m xs = foldr (\x rest -> constructor m ":" [x, rest]) (constructor m "[]" []) xs
        call m name argument = run m (LApp (global name) argument)
    assert
        ( case linted ["nestedCase"] of
            Just m ->
                call m "nestedCase" (just m (succC m (succC m (zeroC m)))) == Right (succV m (zeroV m))
                    && call m "nestedCase" (just m (zeroC m)) == Right (zeroV m)
                    && call m "nestedCase" (nothing m) == Right (zeroV m)
            Nothing -> False
        )
        "nested constructor patterns erase"
    assert
        ( case linted ["listCase"] of
            Just m ->
                call m "listCase" (list m [succC m (zeroC m), zeroC m]) == Right (succV m (zeroV m))
                    && call m "listCase" (list m [zeroC m]) == Right (zeroV m)
            Nothing -> False
        )
        "list patterns erase"
    assert
        ( case linted ["stringCase"] of
            Just m ->
                call m "stringCase" (LLit (LitString "ab")) == Right (LValLit (LitInt 1))
                    && call m "stringCase" (LLit (LitString "abc")) == Right (LValLit (LitInt 0))
                    && call m "stringCase" (LLit (LitString "")) == Right (LValLit (LitInt 0))
            Nothing -> False
        )
        "string patterns erase and match string literals"
    assert
        ( case linted ["asCase"] of
            Just m ->
                call m "asCase" (just m (succC m (zeroC m)))
                    == Right (valueOf m "Pair" [justV m (succV m (zeroV m)), zeroV m])
                    && call m "asCase" (nothing m) == Right (valueOf m "Pair" [valueOf m "Nothing" [], zeroV m])
            Nothing -> False
        )
        "as-patterns bind the whole value and the field"
    assert
        ( case linted ["guardedCase"] of
            Just m ->
                call m "guardedCase" (just m (int 5)) == Right (LValLit (LitInt 5))
                    && call m "guardedCase" (just m (int (-2))) == Right (LValLit (LitInt 0))
                    && call m "guardedCase" (nothing m) == Right (LValLit (LitInt 1))
            Nothing -> False
        )
        "guarded branches erase"
    assert
        ( case linted ["patGuardCase"] of
            Just m ->
                call m "patGuardCase" (just m (int 3)) == Right (LValLit (LitInt 4))
                    && call m "patGuardCase" (just m (int 0)) == Right (LValLit (LitInt 0))
                    && call m "patGuardCase" (nothing m) == Right (LValLit (LitInt 0))
            Nothing -> False
        )
        "pattern guards fall through"
    assert
        ( case linted ["orderCase"] of
            Just m ->
                let rendered = maybe "" show (declBody m "orderCase")
                 in call m "orderCase" (int 11) == Right (LValLit (LitInt 1))
                        && call m "orderCase" (int 7) == Right (LValLit (LitInt 2))
                        && call m "orderCase" (int 1) == Right (LValLit (LitInt 3))
                        && "LUnreachable" `isInfixOf` rendered
                        && not ("Hole" `isInfixOf` rendered || "MetaVar" `isInfixOf` rendered)
            Nothing -> False
        )
        "multiple guards keep their order and no holes remain"

    assert
        ( case linted ["whereCase"] of
            Just m -> call m "whereCase" (int 0) == Right (LValLit (LitInt 5)) && call m "whereCase" (int 3) == Right (LValLit (LitInt 3))
            Nothing -> False
        )
        "branch where definitions erase"
    assert
        ( case linted ["whereValue"] of
            Just m -> call m "whereValue" (just m (int 4)) == Right (LValLit (LitInt 5)) && call m "whereValue" (nothing m) == Right (LValLit (LitInt 0))
            Nothing -> False
        )
        "where definitions see constructor fields"
    assert
        ( case linted ["nestedWhere"] of
            Just m ->
                call m "nestedWhere" (just m (constructor m "Pair" [zeroC m, int 4])) == Right (LValLit (LitInt 5))
                    && call m "nestedWhere" (nothing m) == Right (LValLit (LitInt 0))
            Nothing -> False
        )
        "where definitions see nested pattern fields"
    assert
        ( case linted ["eqWhere"] of
            Just m -> call m "eqWhere" (int 4) == Right (LValLit (LitInt 9))
            Nothing -> False
        )
        "equation where definitions erase"
    assert
        ( case linted ["depOrder"] of
            Just m -> case declBody m "depOrder" of
                Just (LLam _ (LLet _ _ (LCase _ [LAltDefault (LLet helper _ (LLet result (LApp (LVarRef helper') _) (LVarRef result')))]))) ->
                    helper == helper' && result == result' && call m "depOrder" (int 4) == Right (LValLit (LitInt 5))
                _ -> False
            Nothing -> False
        )
        "dependencies are bound outside their dependents"
    assert
        ( case linted ["recWhere"] of
            Just m ->
                "LLetRec" `isInfixOf` maybe "" show (declBody m "recWhere")
                    && call m "recWhere" (succC m (succC m (zeroC m))) == Right (zeroV m)
            Nothing -> False
        )
        "a recursive where function becomes a letrec"
    assert
        ( case linted ["mutualWhere"] of
            Just m ->
                call m "mutualWhere" (succC m (succC m (zeroC m))) == Right (valueOf m "True" [])
                    && call m "mutualWhere" (succC m (zeroC m)) == Right (valueOf m "False" [])
            Nothing -> False
        )
        "mutually recursive where functions share one letrec"
    assert
        ( case linted ["erasedWhere"] of
            Just m -> case declBody m "erasedWhere" of
                Just (LLam x (LLet _ _ (LCase _ [LAltDefault (LVarRef x')]))) -> x == x'
                _ -> False
            Nothing -> False
        )
        "erased where definitions leave no runtime binding"
    let strayWhere = Identifier "strayWhere"
        strayContext =
            prelude
                { contextTypes = Map.insert strayWhere (PrimType PTInt) (contextTypes prelude)
                , contextValues =
                    Map.insert
                        strayWhere
                        (Case (Literal (LitInt 0)) Nothing [CaseBranch PatWild [GuardedRhs [] (Literal (LitInt 1))] [Evaluation (Literal (LitInt 1))]])
                        (contextValues prelude)
                }
    assert
        ( case eraseSelectedDefinitions strayContext [strayWhere] of
            Left [UnsupportedErasureStatement _] -> True
            _ -> False
        )
        "an unexpected where statement is rejected"

    let wholePrelude = eraseSelectedDefinitions prelude (Map.keys (contextValues prelude))
    assert (wholePrelude == eraseContext prelude) "selecting every prelude definition equals whole-context erasure"
    let parsedAndErased source = case parseExpressionWith (contextFixities prelude) source of
            Right expression -> eraseExpression prelude expression
            Left _ -> Left (UnsupportedErasureExpression (Variable (Identifier source)))
    assert
        ( case wholePrelude of
            Right m ->
                lintModule m == Right ()
                    && all (`Map.notMember` lmoduleDeclarations m) (Map.keys (lmoduleConstructors m))
                    && ( case parsedAndErased "not True" of
                            Right e -> evalExpression m e == Right (valueOf m "False" [])
                            Left _ -> False
                       )
                    && ( case parsedAndErased "addition (Succ Zero) (Succ Zero)" of
                            Right e -> evalExpression m e == Right (valueOf m "Succ" [valueOf m "Succ" [valueOf m "Zero" []]])
                            Left _ -> False
                       )
                    && ( case parsedAndErased "compare 1 2" of
                            Right e -> evalExpression m e == Right (valueOf m "LT" [])
                            Left _ -> False
                       )
            Left _ -> False
        )
        "selecting every prelude definition omits constructors and evaluates"

    let mixed m = constructor m ":" [LLit (LitChar 'a'), constructor m ":" [LLit (LitChar 'b'), LLit (LitString "cd")]]
    assert
        ( case wholePrelude of
            Right m ->
                run m (LPrim (LPrimPure StringEq) [mixed m, LLit (LitString "abcd")]) == Right (valueOf m "True" [])
                    && run m (LPrim (LPrimPure StringEq) [LLit (LitString "abcd"), mixed m]) == Right (valueOf m "True" [])
                    && run m (LPrim (LPrimPure StringEq) [mixed m, LLit (LitString "abc")]) == Right (valueOf m "False" [])
                    && run m (LPrim (LPrimPure StringLength) [mixed m]) == Right (LValLit (LitInt 4))
                    && run m (LPrim (LPrimPure StringAppend) [mixed m, LLit (LitString "!")]) == Right (LValLit (LitString "abcd!"))
                    && ( case parsedAndErased "show (Just 3) == \"Just 3\"" of
                            Right e -> run m e == Right (valueOf m "True" [])
                            Left _ -> False
                       )
            Left _ -> False
        )
        "string primitives accept mixed list and literal strings"

    let inlineHead = Lambda Implicit (Identifier "a") (Just typeUniverse) (Lambda Explicit (Identifier "x") (Just (PrimType PTInt)) (Variable (Identifier "x")))
        nestedHead =
            Lambda Explicit (Identifier "p") (Just (PrimType PTInt)) $
                Lambda Explicit (Identifier "q") (Just (PrimType PTInt)) (Variable (Identifier "q"))
    assert
        ( case eraseExpression prelude (Application Explicit (Application Implicit inlineHead (PrimType PTInt)) (Literal (LitInt 5))) of
            Right e -> evalExpression (LModule Map.empty Map.empty) e == Right (LValLit (LitInt 5))
            Left _ -> False
        )
        "an inline lambda head with an implicit parameter erases"
    assert
        ( case eraseExpression prelude (Application Explicit (Application Explicit nestedHead (Literal (LitInt 1))) (Literal (LitInt 2))) of
            Right e -> evalExpression (LModule Map.empty Map.empty) e == Right (LValLit (LitInt 2))
            Left _ -> False
        )
        "a nested annotated lambda head is typed structurally"

    let closure = reachableDefinitions context [Identifier "closureF"]
        constructorNames = maybe [] Map.keys (either (const Nothing) (Just . lmoduleConstructors) (eraseContext prelude))
    assert
        ( closure
            == [Identifier "closureF", Identifier "closureG", Identifier "primIntAdd"]
        )
        "reachable closure follows free variables through primitive aliases"
    assert (all (`notElem` closure) constructorNames) "the closure leaves constructors out"
    assert
        ( case (eraseSelectedDefinitions context closure, eraseSelectedDefinitions context [Identifier "closureF"]) of
            (Right closed, Right bare) -> lintModule closed == Right () && lintModule bare /= Right ()
            _ -> False
        )
        "a closed selection lints where a bare root does not"
    assert
        ( case eraseContext prelude of
            Right m -> lintModule m == Right ()
            Left _ -> False
        )
        "the whole prelude context erases and lints"

    testGeneralizedRecursion prelude
    testDictionaryArity prelude
    testArrays prelude
    testBatch4Erasure prelude

-- | the stored value of a definition, without source locations.
storedValue :: Context -> String -> Maybe Expression
storedValue context name = stripExpressionLocations <$> Map.lookup (Identifier (Text.pack name)) (contextValues context)

-- | the leading binders of a value, outermost first.
leadingBinders :: Expression -> [(Visibility, Identifier)]
leadingBinders expression = case expression of
    Lambda visibility name _ body | visibility /= Explicit -> (visibility, name) : leadingBinders body
    _ -> []

-- | the first explicit lambda binder in a stored value, if present.
leadingExplicitBinder :: Expression -> Maybe Identifier
leadingExplicitBinder expression = case expression of
    Lambda Explicit binder _ _ -> Just binder
    Lambda _ _ _ body -> leadingExplicitBinder body
    _ -> Nothing

-- | every application spine headed by the name, with its arguments.
selfSpines :: Identifier -> Expression -> [[(Visibility, Expression)]]
selfSpines self = go
  where
    spine expression arguments = case expression of
        Application visibility function argument -> spine function ((visibility, argument) : arguments)
        Located _ inner -> spine inner arguments
        _ -> (expression, arguments)
    go expression = case expression of
        Application{} -> case spine expression [] of
            (Variable name, arguments) | name == self -> map (fmap strip) arguments : concatMap (go . snd) arguments
            (head', arguments) -> go head' ++ concatMap (go . snd) arguments
        Lambda _ _ mType body -> maybe [] go mType ++ go body
        Let _ mType definition body -> maybe [] go mType ++ go definition ++ go body
        Case target _ branches -> go target ++ concat [concatMap goRhs rhss ++ concatMap goStatement wheres | CaseBranch _ rhss wheres <- branches]
        Located _ inner -> go inner
        Annotation term annotationType -> go term ++ go annotationType
        Tuple elements -> concatMap go elements
        _ -> []
    goRhs (GuardedRhs guards body) = concatMap goGuard guards ++ go body
    goClause (Clause _ _ rhss wheres) = concatMap goRhs rhss ++ concatMap goStatement wheres
    goStatement statement = case statement of
        FunctionClause clause -> goClause clause
        FunctionDefinition _ _ _ clauses -> concatMap goClause clauses
        Definition _ _ _ body -> go body
        _ -> []
    goGuard guard = case guard of
        BoolGuard condition -> go condition
        PatGuard _ scrutinee -> go scrutinee
    strip = stripExpressionLocations

testGeneralizedRecursion :: Context -> IO ()
testGeneralizedRecursion prelude = do
    let loopName = Identifier "loopAny"
    loopContext <- defineOrDie prelude "partial loopAny x = loopAny x"
    case storedValue loopContext "loopAny" of
        Just value -> case (leadingBinders value, leadingExplicitBinder value) of
            (binders@[(Implicit, firstType), (Implicit, secondType), (Instance, dict)], Just argumentBinder) ->
                assert
                    ( selfSpines loopName value
                        == [[(Implicit, Variable firstType), (Implicit, Variable secondType), (Instance, Variable dict), (Explicit, Variable argumentBinder)]]
                        && length binders == 3
                        && identifierLocalId argumentBinder /= Nothing
                        && unIdentifier argumentBinder == "x"
                    )
                    "a recursive self call is applied to both generalized type variables and its Inhabited dictionary in order"
            other -> assert False ("loopAny generalizes over two type variables and an Inhabited dictionary: " ++ show other)
        Nothing -> assert False "loopAny is stored"

    idLoopContext <- defineOrDie prelude "partial idLoop x = if True then x else idLoop x"
    case storedValue idLoopContext "idLoop" of
        Just value -> case (leadingBinders value, leadingExplicitBinder value) of
            (binders@[(Implicit, a)], Just argumentBinder) ->
                assert
                    ( selfSpines (Identifier "idLoop") value
                        == [[(Implicit, Variable a), (Explicit, Variable argumentBinder)]]
                        && length binders == 1
                        && identifierLocalId argumentBinder /= Nothing
                        && unIdentifier argumentBinder == "x"
                    )
                    "an endomorphic partial loop keeps its resolved argument and single generalized type variable"
            other -> assert False ("idLoop generalizes over one type variable with no dictionary: " ++ show other)
        Nothing -> assert False "idLoop is stored"

    mapContext <- defineOrDie prelude "mapEach f [] = []\nmapEach f (x : xs) = f x : mapEach f xs"
    case storedValue mapContext "mapEach" of
        Just value -> case (leadingBinders value, selfSpines (Identifier "mapEach") value) of
            ([(Implicit, a), (Implicit, b)], spines@(_ : _)) ->
                assert (all (\spineArguments -> take 2 spineArguments == [(Implicit, Variable a), (Implicit, Variable b)]) spines) "an unannotated polymorphic map specializes its recursive call"
            other -> assert False ("mapEach generalizes with a recursive call: " ++ show other)
        Nothing -> assert False "mapEach is stored"

    memberContext <- defineOrDie prelude "partial memberOf y [] = False\nmemberOf y (x : xs) = if x == y then True else memberOf y xs"
    case storedValue memberContext "memberOf" of
        Just value -> case (leadingBinders value, selfSpines (Identifier "memberOf") value) of
            ([(Implicit, a), (Instance, dictionary)], spines@(_ : _)) ->
                assert (all (\spineArguments -> take 2 spineArguments == [(Implicit, Variable a), (Instance, Variable dictionary)]) spines) "a constrained recursive call passes its own type and dictionary"
            other -> assert False ("memberOf generalizes with a dictionary: " ++ show other)
        Nothing -> assert False "memberOf is stored"

    -- capture-aware rewriting
    let self = Identifier "self"
        replacement = Application Implicit (Variable self) (Variable (Identifier "t"))
        rewrite = rewriteSelfReferences self replacement
        other = Variable (Identifier "other")
    assert (rewrite (Variable self) == replacement) "a free self reference is rewritten"
    assert (rewrite (Lambda Explicit self Nothing (Variable self)) == Lambda Explicit self Nothing (Variable self)) "a lambda binder shadows its body"
    assert (rewrite (Let self Nothing (Variable self) (Variable self)) == Let self Nothing replacement (Variable self)) "a let binder shadows only its body"
    assert (rewrite (Application Explicit other (Variable self)) == Application Explicit other replacement) "an argument is rewritten"
    assert
        ( rewrite (Case other Nothing [CaseBranch (PatVar self) [GuardedRhs [] (Variable self)] []])
            == Case other Nothing [CaseBranch (PatVar self) [GuardedRhs [] (Variable self)] []]
        )
        "a pattern binder shadows its branch"

    -- nested scopes
    let walkSource = "partial walkAll [] = 0\nwalkAll (x : xs) = helper xs\n  where\n    helper ys = walkAll ys"
    walkContext <- defineOrDie prelude walkSource
    case storedValue walkContext "walkAll" of
        Just value -> case (leadingBinders value, selfSpines (Identifier "walkAll") value) of
            (binders@(_ : _), spines@(_ : _)) ->
                assert
                    (all (\spineArguments -> map (\(visibility, name) -> (visibility, Variable name)) binders == take (length binders) spineArguments) spines)
                    "a where helper calling the recursive function is specialized"
            unexpected -> assert False ("walkAll generalizes with a recursive call in its where: " ++ show unexpected)
        Nothing -> assert False "walkAll is stored"
    assert (either (const False) (\lir -> lintModule lir == Right ()) (eraseContext walkContext)) "a where helper over a generalized recursive function erases"
    let helperName = Identifier "helper"
        branchOf wheres = Case other Nothing [CaseBranch PatWild [GuardedRhs [] (Variable self)] wheres]
        clauseOf name = FunctionClause (Clause name [] [GuardedRhs [] (Variable self)] [])
    assert
        ( rewrite (branchOf [clauseOf helperName])
            == Case other Nothing [CaseBranch PatWild [GuardedRhs [] replacement] [FunctionClause (Clause helperName [] [GuardedRhs [] replacement] [])]]
        )
        "a where helper under another name is rewritten"
    assert (rewrite (branchOf [clauseOf self]) == branchOf [clauseOf self]) "a where binding named like the function shadows it"
    assert
        ( rewrite (Case other Nothing [CaseBranch PatWild [GuardedRhs [BoolGuard (Variable self), PatGuard (PatVar self) (Variable self), BoolGuard (Variable self)] (Variable self)] []])
            == Case other Nothing [CaseBranch PatWild [GuardedRhs [BoolGuard replacement, PatGuard (PatVar self) replacement, BoolGuard (Variable self)] (Variable self)] []]
        )
        "a pattern guard shadows only the guards and body after it"
    assert (rewrite (Pi Explicit self (Variable self) (Variable self)) == Pi Explicit self replacement (Variable self)) "a Pi binder shadows its codomain"
    assert (rewrite (Case other (Just (self, Variable self)) []) == Case other (Just (self, Variable self)) []) "a motive binder shadows its type"

    -- the whole program erases
    program <- defineOrDie mapContext "sumEach [] = 0\nsumEach (x : xs) = x + sumEach xs\ntotalOfMap = sumEach (mapEach (\\x -> x * 2) [1, 2, 3])"
    assert (either (const False) (\lir -> lintModule lir == Right ()) (eraseContext program)) "unannotated recursive definitions erase"

testDictionaryArity :: Context -> IO ()
testDictionaryArity prelude = do
    context <-
        defineOrDie
            prelude
            "plainId :: a -> a\nplainId x = x\neqOne :: Eq a => a -> a -> Bool\neqOne x y = x == y\neqTwo :: (Eq a, Eq b) => a -> b -> a -> b -> Bool\neqTwo a b c d = if a == c then b == d else False"
    let arityOf name = case eraseContext context of
            Right lmodule -> fmap ldeclDictArity (Map.lookup (Identifier name) (lmoduleDeclarations lmodule))
            Left _ -> Nothing
    assert (arityOf "plainId" == Just 0) "erased type parameters are not dictionaries"
    assert (arityOf "eqOne" == Just 1) "one constraint keeps one runtime dictionary"
    assert (arityOf "eqTwo" == Just 2) "two constraints keep two runtime dictionaries"
    let preludeModule = eraseContext prelude
        builderArity prefix suffix = case preludeModule of
            Right lmodule ->
                [ ldeclDictArity declaration
                | declaration <- Map.elems (lmoduleDeclarations lmodule)
                , let name = unIdentifier (ldeclName declaration)
                , Text.isPrefixOf prefix name && Text.isSuffixOf suffix name
                ]
            Left _ -> []
    assert (builderArity "instance_Eq_" "Eq (List a)" == [1]) "a constrained instance builder carries its dictionary"
    assert (builderArity "instance_Eq_" "Eq (Either a b)" == [2]) "a builder with two constraints carries both dictionaries"
    assert (either (const False) (\lmodule -> lintModule lmodule == Right ()) preludeModule) "no dictionary arity exceeds its runtime lambdas"

testArrays :: Context -> IO ()
testArrays prelude = do
    context <- defineOrDie prelude "arrayUse :: Int\narrayUse = arrayLength (arrayNew 2 0)"
    assert
        ( case eraseSelectedDefinitions context (Identifier "arrayUse" : map Identifier ["primArrayNew", "primArrayLength", "arrayNew", "arrayLength"]) of
            Right lmodule -> lintModule lmodule == Right ()
            Left _ -> False
        )
        "a definition using array primitives erases and lints"
    assert
        ( case eraseContext prelude of
            Right lmodule ->
                lintModule lmodule == Right ()
                    && all (`Map.member` lmoduleDeclarations lmodule) (map Identifier ["primArrayNew", "primArrayLength", "primArrayGet", "primArraySet", "arrayNew", "arrayLength", "arrayGet", "arraySet"])
            Left _ -> False
        )
        "the bare array primitives and their wrappers erase and lint"

testBatch4Erasure :: Context -> IO ()
testBatch4Erasure prelude = do
    -- polymorphic function and identity elimination checks
    coercionContext <-
        defineOrDie prelude $
            Text.unlines
                [ "ioProofBind :: IO Int"
                , "ioProofBind = primIOBind (primIOPure (Refl Int 0)) (\\p -> primIOPure 42)"
                , "foldProof :: Pair (Id Nat Zero Zero) Int"
                , "foldProof = Pair (primIntFold 3 (Refl Nat Zero) (\\i acc -> acc)) 9"
                , "F :: Bool -> Type"
                , "F True = Id Bool True True"
                , "F False = Nat"
                , "neutralJCoerce :: (b :: Bool) -> (eq :: Id Bool True b) -> ((Id Bool True True) -> Int) -> (F b -> Int)"
                , "neutralJCoerce b eq base = J Bool True (\\t _ -> F t -> Int) base b eq"
                ]
    case eraseSelectedDefinitions coercionContext (map Identifier ["ioProofBind", "foldProof", "neutralJCoerce", "primIOPure", "primIOBind"]) of
        Right lmodule -> do
            assert (lintModule lmodule == Right ()) "higher-order and J arity coercions erase and lint"
            assert
                (evalExpression lmodule (LApp (LGlobal (Identifier "ioProofBind")) LUnitErased) == Right (LValLit (LitInt 42)))
                "primIOBind over primIOPure (Refl Int 0) runs without arity mismatch"
            assert
                ( case evalModule lmodule (Identifier "foldProof") of
                    Right (LValCon tag [LValErased, LValLit (LitInt 9)]) -> conName tag == Identifier "Pair"
                    _ -> False
                )
                "primIntFold instantiated at an erased proof type wraps step and runs"
            let trueVal = LCon (lmoduleConstructors lmodule Map.! Identifier "True") []
                baseFunction = LLam (LVar 99) (LLit (LitInt 7))
            assert
                ( case Map.lookup (Identifier "neutralJCoerce") (lmoduleDeclarations lmodule) of
                    Just decl ->
                        evalExpression lmodule (foldl LApp (ldeclBody decl) [trueVal, LUnitErased, baseFunction, LLit (LitInt 99)])
                            == Right (LValLit (LitInt 7))
                    Nothing -> False
                )
                "J preserves a proof-function slot across a neutral type instantiation"
        Left errs -> assert False ("higher-order/J coercion erasure failed: " ++ show errs)

    -- gadt branch erasure without a motive and compound successor refinement
    gadtContext <-
        defineOrDie prelude $
            Text.unlines
                [ "data Expr :: Type -> Type where"
                , "    EInt :: Int -> Expr Int"
                , "    EEq :: Expr (Id Bool True True)"
                , "    EFn :: (Id Bool True True -> Int) -> Expr (Id Bool True True -> Int)"
                , "evalExpr :: {a :: Type} -> Expr a -> a"
                , "evalExpr (EInt n) = n"
                , "evalExpr EEq = Refl Bool True"
                , "evalExpr (EFn f) = f"
                , "evalExprApp :: Int"
                , "evalExprApp = evalExpr (EFn (\\_ -> 11)) (Refl Bool True)"
                , "data Vec (a :: Type) :: Nat -> Type where"
                , "    VNil :: Vec a Zero"
                , "    VCons :: {n :: Nat} -> a -> Vec a n -> Vec a (Succ n)"
                , "vheadOne :: {a :: Type} -> Vec a (Succ Zero) -> a"
                , "vheadOne (VCons x _) = x"
                ]
    case eraseSelectedDefinitions gadtContext (map Identifier ["evalExpr", "evalExprApp", "vheadOne"]) of
        Right lmodule -> do
            assert (lintModule lmodule == Right ()) "GADT without motive and compound Succ index erase and lint"
            assert (evalModule lmodule (Identifier "evalExprApp") == Right (LValLit (LitInt 11))) "GADT branch refined to erased-domain function runs"
            let vconsTag = lmoduleConstructors lmodule Map.! Identifier "VCons"
                vnilTag = lmoduleConstructors lmodule Map.! Identifier "VNil"
                vecVal = LCon vconsTag [LLit (LitInt 77), LCon vnilTag []]
            assert
                (evalExpression lmodule (LApp (LGlobal (Identifier "vheadOne")) vecVal) == Right (LValLit (LitInt 77)))
                "compound Succ index pattern refinement evaluates"
        Left errs -> assert False ("GADT erasure failed: " ++ show errs)

    -- first-class constructors and qualified nullary constructors
    let aliasedPrelude =
            prelude
                { contextTypes =
                    Map.union
                        (Map.fromList [(Identifier "M.True", Variable (Identifier "Bool"))])
                        (contextTypes prelude)
                , contextAliases =
                    Map.union
                        (Map.fromList [(Identifier "M.True", Identifier "True"), (Identifier "M.Just", Identifier "Just")])
                        (contextAliases prelude)
                }
        mapJustExpr =
            Application
                Explicit
                ( Application
                    Explicit
                    (Application Implicit (Application Implicit (Variable (Identifier "map")) (PrimType PTInt)) (Application Explicit (Variable (Identifier "Maybe")) (PrimType PTInt)))
                    (Application Implicit (Variable (Identifier "Just")) (PrimType PTInt))
                )
                (Application Explicit (Application Explicit (Application Implicit (Variable (Identifier ":")) (PrimType PTInt)) (Literal (LitInt 5))) (Application Implicit (Variable (Identifier "[]")) (PrimType PTInt)))
        consApplyExpr =
            Application
                Explicit
                (Application Explicit (Application Implicit (Variable (Identifier ":")) (PrimType PTInt)) (Literal (LitInt 3)))
                (Application Implicit (Variable (Identifier "[]")) (PrimType PTInt))
    case eraseSelectedDefinitions aliasedPrelude (reachableDefinitions aliasedPrelude [Identifier "map"]) of
        Right baseModule -> do
            case (eraseExpression aliasedPrelude mapJustExpr, eraseExpression aliasedPrelude consApplyExpr, eraseExpression aliasedPrelude (Variable (Identifier "M.True"))) of
                (Right mappedJust, Right consed, Right qualTrue) -> do
                    assert (evalExpression baseModule mappedJust /= Left (UnboundGlobal (Identifier "Just"))) "first-class Just eta-expands and runs"
                    assert
                        ( case evalExpression baseModule mappedJust of
                            Right (LValCon consT [LValCon justT [LValLit (LitInt 5)], LValCon nilT []]) ->
                                conName consT == Identifier ":" && conName justT == Identifier "Just" && conName nilT == Identifier "[]"
                            _ -> False
                        )
                        "map Just [5] produces [Just 5]"
                    assert
                        ( case evalExpression baseModule consed of
                            Right (LValCon consT [LValLit (LitInt 3), LValCon nilT []]) ->
                                conName consT == Identifier ":" && conName nilT == Identifier "[]"
                            _ -> False
                        )
                        "first-class (:) constructs a list"
                    assert (qualTrue == LGlobal (Identifier "True")) "qualified nullary constructor resolves to canonical LGlobal"
                other -> assert False ("first-class/qualified constructor erasure failed: " ++ show other)
        Left errs -> assert False ("map erasure failed: " ++ show errs)

    -- qualified constructors loaded through the real module system
    let qualPath = "/tmp/ambiguos-qual-erasure-test.amb"
        removeIfPresent p = doesFileExist p >>= \e -> if e then removeFile p else pure ()
    ( do
            TextIO.writeFile qualPath "import prelude\nimport qualified prelude as P\nqualTrue :: P.Bool\nqualTrue = P.True\nqualMap :: P.List (P.Maybe Int)\nqualMap = P.map P.Just [1]\n"
            loaded <- Module.loadModuleWithGoals emptyContext qualPath
            case loaded of
                Right (qualCtx, _) -> case eraseSelectedDefinitions qualCtx (reachableDefinitions qualCtx [Identifier "qualTrue", Identifier "qualMap"]) of
                    Right lmodule -> do
                        assert (lintModule lmodule == Right ()) "qualified module constructors and map Just erase and lint"
                        assert
                            (evalModule lmodule (Identifier "qualTrue") == Right (LValCon (lmoduleConstructors lmodule Map.! Identifier "True") []))
                            "qualified P.True evaluates to canonical True"
                        assert
                            ( case evalModule lmodule (Identifier "qualMap") of
                                Right (LValCon consT [LValCon justT [LValLit (LitInt 1)], LValCon nilT []]) ->
                                    conName consT == Identifier ":" && conName justT == Identifier "Just" && conName nilT == Identifier "[]"
                                _ -> False
                            )
                            "qualified P.map P.Just evaluates cleanly"
                    Left errs -> assert False ("qualified module erasure failed: " ++ show errs)
                Left err -> assert False ("failed to load qualified test module: " ++ show err)
        )
        `finally` removeIfPresent qualPath
