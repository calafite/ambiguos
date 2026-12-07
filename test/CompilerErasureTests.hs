{-# LANGUAGE OverloadedStrings #-}

module CompilerErasureTests (testCompilerErasure) where

import AST (Expression (..), Identifier (..), PrimType (..), UniverseLevel (..), Visibility (..))
import Compiler.LIR (LConTag (..))
import Compiler.LIR.Erase (ConstructorTableError (..), ErasureClass (..), buildConstructorTable, classifyType)
import qualified Data.Map.Strict as Map
import Support (assert)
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
