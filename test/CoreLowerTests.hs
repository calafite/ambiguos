{-# LANGUAGE OverloadedStrings #-}

module CoreLowerTests (testCoreLowering) where

import AST (Identifier (..), Literal (..), PrimType (..), UniverseLevel (..), Visibility (..))
import qualified AST
import Core.Check (CoreError (..))
import Core.Lower (LowerError (..), lowerGlobalEnv, lowerTerm)
import qualified Core.Syntax as Core
import Core.Validate (ValidationError (..), validateGlobalEnv)
import Diagnostics (SourcePos (..), SourceSpan (..))
import qualified Data.Map.Strict as Map
import Support (assert)

var :: Identifier -> AST.Expression
var = AST.Variable

typeUniverse :: AST.Expression
typeUniverse = AST.Universe (UFixed (-1))

testCoreLowering :: IO ()
testCoreLowering = do
    let x = Identifier "x"
        a = Identifier "A"
        lower = lowerTerm []
        surfaceIdentity =
            AST.Lambda Explicit a (Just typeUniverse) (AST.Lambda Explicit x (Just (var a)) (var x))
        coreIdentity = Core.Lambda Explicit (Core.Sort (-1)) (Core.Lambda Explicit (Core.Bound 0) (Core.Bound 0))
        span' = SourceSpan (SourcePos 1 1) (SourcePos 1 2)
        unsupported =
            [ AST.Case (var x) Nothing []
            , AST.Hole Nothing
            , AST.MetaVar 0
            , AST.Projection (var x) x
            , AST.RecordLiteral x []
            , AST.Tuple []
            ]

    assert (lower surfaceIdentity == Right coreIdentity) "annotated identity lowers to de Bruijn form"

    assert
        ( lower (AST.Lambda Explicit x (Just typeUniverse) (AST.Lambda Explicit x (Just (var x)) (var x)))
            == Right (Core.Lambda Explicit (Core.Sort (-1)) (Core.Lambda Explicit (Core.Bound 0) (Core.Bound 0)))
        )
        "the nearest binder wins under shadowing"
    assert
        (lowerTerm [Identifier "y", x] (var x) == Right (Core.Bound 1))
        "outer scope names resolve by position"

    assert (lower (var x) == Right (Core.Global x)) "free variable becomes a global"
    assert (lower (AST.Located span' (AST.Literal (LitInt 1))) == Right (Core.Literal (LitInt 1))) "locations are stripped"
    assert (lower (AST.Annotation (AST.PrimType PTInt) typeUniverse) == Right (Core.PrimitiveType PTInt)) "annotation lowers to its term"
    assert
        ( lower (AST.Let x (Just (AST.PrimType PTInt)) (AST.Literal (LitInt 1)) (var x))
            == Right (Core.Let (Core.PrimitiveType PTInt) (Core.Literal (LitInt 1)) (Core.Bound 0))
        )
        "typed let lowers"
    assert
        ( lower (AST.Pi Implicit x typeUniverse (var x))
            == Right (Core.Pi Implicit (Core.Sort (-1)) (Core.Bound 0))
        )
        "pi binds its codomain"

    assert (lower (AST.Universe (UFixed 2)) == Right (Core.Sort 2)) "fixed universe lowers"
    mapM_
        (\level -> assert (lower (AST.Universe level) == Left (UnsupportedUniverse level)) ("rejects universe " ++ show level))
        [UVar 0, UMax (UFixed 0) (UFixed 1), USucc (UFixed 0)]

    assert (lower (AST.Lambda Explicit x Nothing (var x)) == Left (MissingLambdaDomain x)) "untyped lambda rejected"
    assert (lower (AST.Let x Nothing (AST.Literal (LitInt 1)) (var x)) == Left (MissingLetType x)) "untyped let rejected"

    mapM_
        (\expression -> assert (lower expression == Left (UnsupportedExpression expression)) ("rejects " ++ show expression))
        unsupported
    assert
        ( lower (AST.Application Explicit (var x) (AST.Hole Nothing))
            == Left (UnsupportedExpression (AST.Hole Nothing))
        )
        "unsupported nodes are rejected under other nodes"

    let identityName = Identifier "id"
        identityType = AST.Pi Explicit a typeUniverse (AST.Pi Explicit x (var a) (var a))
        lowered types definitions = lowerGlobalEnv (Map.fromList types) (Map.fromList definitions)
        validation types definitions = case lowered types definitions of
            Right env -> validateGlobalEnv env
            Left failure -> error ("unexpected lowering failure: " ++ show failure)

    assert
        (validation [(identityName, identityType)] [(identityName, surfaceIdentity)] == Right ())
        "lowered identity environment validates"

    assert
        ( case validation [(Identifier "bad", var (Identifier "missing"))] [] of
            Left (InvalidGlobalType (Identifier "bad") (UnboundGlobal _)) -> True
            _ -> False
        )
        "malformed global type is rejected"
    assert
        ( validation [] [(identityName, surfaceIdentity)] == Left (DefinitionWithoutType identityName)
        )
        "definition without a type is rejected"
    assert
        ( case validation [(identityName, AST.PrimType PTInt)] [(identityName, surfaceIdentity)] of
            Left (InvalidGlobalDefinition (Identifier "id") (TypeMismatch _ _)) -> True
            _ -> False
        )
        "definition that does not match its type is rejected"
