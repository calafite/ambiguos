{-# LANGUAGE OverloadedStrings #-}

module CompilerErasureTests (testCompilerErasure) where

import AST (CaseBranch (..), Expression (..), GuardedRhs (..), Identifier (..), Literal (..), Pattern (..), PrimOp (..), PrimType (..), UniverseLevel (..), Visibility (..))
import Compiler.LIR (LConTag (..), LDecl (..), LExpr (..), LModule (..), LPrimOp (..))
import Compiler.LIR.Erase
    ( ConstructorTableError (..)
    , EraseError (..)
    , ErasureClass (..)
    , buildConstructorTable
    , classifyType
    , eraseExpression
    , eraseSelectedDefinitions
    )
import Compiler.LIR.Eval (LValue (..), evalExpression, evalModule)
import Compiler.LIR.Lint (lintModule)
import qualified Data.Map.Strict as Map
import Support (assert, defineOrDie)
import TypeChecker (Context (..), DataInfo (..), emptyContext)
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
        unsupportedExpression result = case result of
            Left (UnsupportedErasureExpression _) -> True
            _ -> False
        unsupportedPrimitive operation result = result == Left (UnsupportedErasurePrimitive operation)

    assert
        (isLambdaOver (\v inner -> inner == LVarRef v) `onRight` erase polymorphicIdentity)
        "type binder disappears from a polymorphic identity"
    assert
        (isLambdaOver (\v inner -> inner == LVarRef v) `onRight` erase (Lambda Implicit x (Just int) (var x)))
        "computational implicit binder is kept"
    assert
        (evalExpression runtime `onRight'` erase (applyTo (applyTo polymorphicIdentity int) three) == Just (Right (LValLit (LitInt 3))))
        "type argument is dropped and the identity evaluates"
    assert (erase (applyTo (Lambda Explicit (Identifier "p") (Just (identityOf nat zero zero)) three) refl) == Right (LLit (LitInt 3)))
        "proof lambda and argument are dropped"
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
    assert (erase jTerm == Right (LApp (LGlobal (Identifier "Succ")) (LGlobal (Identifier "Zero")))) "J erases to its base case"
    assert (erase abortTerm == Right LUnreachable) "Abort erases to unreachable"

    assert
        ( unsupportedExpression
            (erase (Case zero Nothing [caseBranch (PatCon (Identifier "Zero") []), caseBranch (PatCon (Identifier "Succ") [PatWild])]))
        )
        "Case is unsupported"
    assert (unsupportedPrimitive IntFold (erase (PrimOp IntFold))) "IntFold is unsupported"
    assert (unsupportedPrimitive IOPure (erase (PrimOp IOPure))) "IOPure is unsupported"
    assert (unsupportedPrimitive IOPutStr (erase (PrimOp IOPutStr))) "IOPutStr is unsupported"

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
                Just (LDecl _ (LLam v (LVarRef w))) -> v == w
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
            Left [UnsupportedErasureExpression (Case {})] -> True
            _ -> False
        )
        "class selector with unannotated lambdas reaches the Case boundary"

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
