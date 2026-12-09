{-# LANGUAGE OverloadedStrings #-}

module CoreLowerTests (testCoreLowering) where

import AST (Identifier (..), Literal (..), PrimType (..), UniverseLevel (..), Visibility (..))
import qualified AST
import Core.Check (CoreError (..), convertible, infer)
import Core.Lower (LowerError (..), lowerCheckedTerm, lowerContextTerm, lowerDataDeclarations, lowerGlobalEnv, lowerTerm)
import qualified Core.Syntax as Core
import Core.Validate (ValidationError (..), validateGlobalEnv)
import Diagnostics (SourcePos (..), SourceSpan (..))
import qualified Data.Map.Strict as Map
import Support (assert, defineOrDie)
import TypeChecker (Context (..), DataInfo (..))
import TypeChecker.Types (extendContextType)

var :: Identifier -> AST.Expression
var = AST.Variable

typeUniverse :: AST.Expression
typeUniverse = AST.Universe (UFixed (-1))

testCoreLowering :: Context -> IO ()
testCoreLowering prelude = do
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

    assert (lower (var x) == Right (Core.Global (Core.DefinitionRef x))) "free variable becomes a definition reference"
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

    -- data declarations of a checked context
    assert (fmap Core.globalDataDeclarations (lowered [] []) == Right Map.empty) "global lowering carries no data declarations"
    let builtin = Identifier "Void"
        preludeData = Map.delete builtin (contextData prelude)
    case lowerDataDeclarations prelude of
        Right declarations -> do
            assert (Map.keys declarations == Map.keys preludeData) "every prelude datatype is lowered, builtin Void excepted"
            assert
                ( and
                    [ Core.coreDataParameterCount declaration == length (dataParams info)
                        && Map.keys (Core.coreDataConstructors declaration) == Map.keys (Map.fromList (dataConstructors info))
                    | (name, info) <- Map.toList preludeData
                    , Just declaration <- [Map.lookup name declarations]
                    ]
                )
                "parameter counts and constructor ownership are exact"
            let ordinary name = case (Map.lookup name (contextTypes prelude), Map.lookup name (contextValues prelude)) of
                    (Just ty, Just value) -> either (const []) (\pair -> [pair]) ((,) <$> lowerContextTerm prelude [] ty <*> lowerContextTerm prelude [] value)
                    _ -> []
                stringEntry = ordinary (Identifier "String")
                environment =
                    Core.emptyGlobalEnv
                        { Core.globalDataDeclarations = declarations
                        , Core.globalTypes = Map.fromList [(Identifier "String", ty) | (ty, _) <- stringEntry]
                        , Core.globalDefinitions = Map.fromList [(Identifier "String", value) | (_, value) <- stringEntry]
                        }
            assert (validateGlobalEnv environment == Right ()) "every prelude data declaration validates with the String alias"
            let reconstructed name = Core.coreDataType <$> Map.lookup (Identifier name) declarations
            assert (reconstructed "Unit" == Just (Core.Sort (-1))) "Unit is a datatype, not its constructor's type"
            assert
                (reconstructed "Pair" == Just (Core.Pi Explicit (Core.Sort (-1)) (Core.Pi Explicit (Core.Sort (-1)) (Core.Sort (-1)))))
                "Pair is a datatype telescope"
            assert
                ( fmap (Map.member (Identifier "Pair") . Core.coreDataConstructors) (Map.lookup (Identifier "Pair") declarations) == Just True
                    && fmap (Map.member (Identifier "Unit") . Core.coreDataConstructors) (Map.lookup (Identifier "Unit") declarations) == Just True
                )
                "Pair and Unit keep their same-spelled constructors"
            assert
                ( Core.globalTypeOf environment (Core.DataRef (Identifier "Unit")) == reconstructed "Unit"
                    && Core.globalTypeOf environment (Core.ConstructorRef (Identifier "Unit") (Identifier "Unit")) == Just (Core.Global (Core.DataRef (Identifier "Unit")))
                )
                "a datatype and its constructor resolve through distinct references"
        Left failure -> assert False ("the prelude data lowers: " ++ show failure)
    let nat = Identifier "Nat"
        succ' = Identifier "Succ"
    assert (lowerDataDeclarations prelude{contextTypes = Map.delete succ' (contextTypes prelude)} == Left (MissingConstructorType nat succ')) "a missing constructor type is reported"

    -- surface case lowering
    checked <- defineOrDie prelude "explicitNat :: Nat -> Nat\nexplicitNat n = case n as m return Nat of { Zero -> Zero; Succ k -> k }"
    let explicitNat = Identifier "explicitNat"
        natName = Identifier "Nat"
        stringEntry name = case (Map.lookup name (contextTypes checked), Map.lookup name (contextValues checked)) of
            (Just ty, Just value) -> either (const []) (\pair -> [pair]) ((,) <$> lowerContextTerm checked [] ty <*> lowerContextTerm checked [] value)
            _ -> []
        loweredCase = do
            declarations <- lowerDataDeclarations checked
            value <- maybe (Left (MissingLetType explicitNat)) (lowerCheckedTerm checked []) (Map.lookup explicitNat (contextValues checked))
            declared <- maybe (Left (MissingLetType explicitNat)) (lowerContextTerm checked []) (Map.lookup explicitNat (contextTypes checked))
            pure (declarations, declared, value)
    case loweredCase of
        Right (declarations, declared, value) -> do
            let environment =
                    Core.emptyGlobalEnv
                        { Core.globalDataDeclarations = declarations
                        , Core.globalTypes = Map.fromList ([(Identifier "String", ty) | (ty, _) <- stringEntry (Identifier "String")] ++ [(explicitNat, declared)])
                        , Core.globalDefinitions = Map.fromList ([(Identifier "String", def) | (_, def) <- stringEntry (Identifier "String")] ++ [(explicitNat, value)])
                        }
                zero = Core.Global (Core.ConstructorRef natName (Identifier "Zero"))
                successor = Core.Application Explicit (Core.Global (Core.ConstructorRef natName (Identifier "Succ")))
                call argument = Core.Application Explicit (Core.Global (Core.DefinitionRef explicitNat)) argument
            assert (validateGlobalEnv environment == Right ()) "the lowered explicit Nat case validates against its declared type"
            assert (infer environment [] (call zero) == Right (Core.Global (Core.DataRef natName))) "a call infers Nat"
            assert (convertible environment (call zero) zero == Right True) "the case reduces on Zero"
            assert (convertible environment (call (successor zero)) zero == Right True) "the case reduces on Succ Zero"
        Left failure -> assert False ("the explicit Nat case lowers: " ++ show failure)
    listChecked <- defineOrDie prelude "listHead :: List Nat -> Nat\nlistHead xs = case xs as ys return Nat of { [] -> Zero; x : rest -> x }"
    let listHead = Identifier "listHead"
        listName = Identifier "List"
        natTerm = Core.Global (Core.DataRef natName)
        optional name = case (Map.lookup name (contextTypes listChecked), Map.lookup name (contextValues listChecked)) of
            (Just ty, Just value) -> either (const []) (\pair -> [pair]) ((,) <$> lowerContextTerm listChecked [] ty <*> lowerContextTerm listChecked [] value)
            _ -> []
        listLowered = do
            declarations <- lowerDataDeclarations listChecked
            value <- maybe (Left (MissingLetType listHead)) (lowerCheckedTerm listChecked []) (Map.lookup listHead (contextValues listChecked))
            declared <- maybe (Left (MissingLetType listHead)) (lowerContextTerm listChecked []) (Map.lookup listHead (contextTypes listChecked))
            pure (declarations, declared, value)
    case listLowered of
        Right (declarations, declared, value) -> do
            let environment =
                    Core.emptyGlobalEnv
                        { Core.globalDataDeclarations = declarations
                        , Core.globalTypes = Map.fromList ([(Identifier "String", ty) | (ty, _) <- optional (Identifier "String")] ++ [(listHead, declared)])
                        , Core.globalDefinitions = Map.fromList ([(Identifier "String", def) | (_, def) <- optional (Identifier "String")] ++ [(listHead, value)])
                        }
                parameterVisibility name = case Map.lookup listName declarations >>= Map.lookup (Identifier name) . Core.coreDataConstructors of
                    Just (Core.Pi visibility _ _) -> visibility
                    _ -> Explicit
                constructorOf name = Core.Global (Core.ConstructorRef listName (Identifier name))
                nilNat = Core.Application (parameterVisibility "[]") (constructorOf "[]") natTerm
                consNat element rest = Core.Application Explicit (Core.Application Explicit (Core.Application (parameterVisibility ":") (constructorOf ":") natTerm) element) rest
                zero = Core.Global (Core.ConstructorRef natName (Identifier "Zero"))
                one = Core.Application Explicit (Core.Global (Core.ConstructorRef natName (Identifier "Succ"))) zero
                call argument = Core.Application Explicit (Core.Global (Core.DefinitionRef listHead)) argument
                reduces argument expected = convertible environment (call argument) expected == Right True
            assert (validateGlobalEnv environment == Right ()) "the lowered List Nat case validates against its declared type"
            assert (infer environment [] (call nilNat) == Right natTerm) "a call on the empty list infers Nat"
            assert (reduces nilNat zero) "the head of the empty list is Zero"
            assert (reduces (consNat zero nilNat) zero) "the head of Zero : [] is Zero"
            assert (reduces (consNat one nilNat) one) "the head of Succ Zero : [] is Succ Zero"
        Left failure -> assert False ("the List Nat case lowers: " ++ show failure)
    let n = Identifier "n"
        k = Identifier "k"
        varN = AST.Variable n
        withTarget ty = extendContextType n ty prelude
        natContext = withTarget (AST.Variable natName)
        intContext = withTarget (AST.PrimType PTInt)
        branch pattern body = AST.CaseBranch pattern [AST.GuardedRhs [] body] []
        caseOf motive branches = AST.Case varN motive branches
        explicitMotive result = Just (Identifier "m", result)
        natResult = AST.Variable natName
        zeroBranch = branch (AST.PatCon (Identifier "Zero") []) (AST.Variable (Identifier "Zero"))
        lowerIn context expression = lowerCheckedTerm context [n] expression
    assert (lowerIn natContext (caseOf Nothing [zeroBranch]) == Left (MissingCaseMotive (caseOf Nothing [zeroBranch]))) "a case without an explicit motive is rejected"
    assert
        ( lowerIn (withTarget (AST.Variable (Identifier "List"))) (caseOf (explicitMotive natResult) [zeroBranch])
            == Left (UnsupportedDependentCase (caseOf (explicitMotive natResult) [zeroBranch]))
        )
        "a partially applied parameterized datatype is rejected"
    let listOfNat = withTarget (AST.Application Explicit (AST.Variable (Identifier "List")) (AST.Variable natName))
    assert (lowerIn listOfNat (caseOf (explicitMotive natResult) [zeroBranch]) == Left (CaseConstructorMismatch (Identifier "List") (Identifier "Zero"))) "a constructor of another datatype is rejected under a parameterized target"
    let indexed = Identifier "Indexed"
        indexedContext =
            (withTarget (AST.Variable indexed))
                { contextData = Map.insert indexed (DataInfo [] [] (AST.Pi Explicit (Identifier "i") (AST.Variable natName) (AST.Universe (UFixed (-1)))) []) (contextData prelude)
                , contextTypes = Map.insert indexed (AST.Pi Explicit (Identifier "i") (AST.Variable natName) (AST.Universe (UFixed (-1)))) (contextTypes (withTarget (AST.Variable indexed)))
                }
    assert (lowerIn indexedContext (caseOf (explicitMotive natResult) []) == Left (UnsupportedDependentCase (caseOf (explicitMotive natResult) []))) "an indexed datatype is rejected"
    let hidden = Identifier "Hidden"
        hiddenConstructor = Identifier "MkHidden"
        hiddenType = AST.Pi Implicit (Identifier "t") (AST.Universe (UFixed (-1))) (AST.Variable hidden)
        hiddenContext =
            (withTarget (AST.Variable hidden))
                { contextData = Map.insert hidden (DataInfo [] [] (AST.Universe (UFixed (-1))) [(hiddenConstructor, hiddenType)]) (contextData prelude)
                , contextTypes = Map.insert hiddenConstructor hiddenType (Map.insert hidden (AST.Universe (UFixed (-1))) (contextTypes (withTarget (AST.Variable hidden))))
                }
    assert (lowerIn hiddenContext (caseOf (explicitMotive natResult) [branch (AST.PatCon hiddenConstructor [AST.PatVar k]) (AST.Variable k)]) == Left (UnsupportedConstructorBinders hiddenConstructor)) "a constructor with a hidden field binder is rejected"
    let nested = branch (AST.PatCon (Identifier "Succ") [AST.PatCon (Identifier "Succ") [AST.PatVar k]]) (AST.Variable k)
        guarded = AST.CaseBranch (AST.PatCon (Identifier "Zero") []) [AST.GuardedRhs [AST.BoolGuard (AST.Variable (Identifier "True"))] (AST.Variable (Identifier "Zero"))] []
        withWhere = AST.CaseBranch (AST.PatCon (Identifier "Zero") []) [AST.GuardedRhs [] (AST.Variable (Identifier "Zero"))] [AST.Evaluation (AST.Variable k)]
        wrongOwner = branch (AST.PatCon (Identifier "True") []) (AST.Variable (Identifier "Zero"))
    assert (lowerIn natContext (caseOf (explicitMotive natResult) [nested]) == Left (UnsupportedCaseBranch nested)) "a nested constructor pattern is rejected"
    assert (lowerIn natContext (caseOf (explicitMotive natResult) [guarded]) == Left (UnsupportedCaseBranch guarded)) "a guarded branch is rejected"
    assert (lowerIn natContext (caseOf (explicitMotive natResult) [withWhere]) == Left (UnsupportedCaseBranch withWhere)) "a branch with where bindings is rejected"
    assert (lowerIn natContext (caseOf (explicitMotive natResult) [wrongOwner]) == Left (CaseConstructorMismatch natName (Identifier "True"))) "a constructor of another datatype is rejected"
    let intResult = AST.PrimType PTInt
        literalCase = caseOf (explicitMotive intResult) [branch (AST.PatLit (LitInt 0)) (AST.Literal (LitInt 1)), branch AST.PatWild (AST.Literal (LitInt 2))]
        variableDefault = branch (AST.PatVar k) (AST.Literal (LitInt 2))
    assert
        ( lowerIn intContext literalCase
            == Right
                ( Core.Case
                    (Core.Bound 0)
                    (Core.Lambda Explicit (Core.PrimitiveType PTInt) (Core.PrimitiveType PTInt))
                    [Core.LiteralAlt (LitInt 0) (Core.Literal (LitInt 1)), Core.DefaultAlt (Core.Literal (LitInt 2))]
                )
        )
        "a literal case with a wildcard default lowers"
    assert (lowerIn intContext (caseOf (explicitMotive intResult) [variableDefault]) == Left (UnsupportedCaseBranch variableDefault)) "a variable default is rejected"
    assert (lowerCheckedTerm prelude [] (AST.Variable (Identifier "Unit")) == Left (AmbiguousGlobalReference (Identifier "Unit"))) "a same-spelled datatype and constructor is rejected"
    assert (lowerCheckedTerm prelude [] (AST.Variable (Identifier "Zero")) == Right (Core.Global (Core.ConstructorRef natName (Identifier "Zero")))) "a constructor name resolves to its owner"
