{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-07
-- modified: 2026-12-26

module CoreLowerTests (testCoreLowering) where

import AST (Identifier (..), Literal (..), PrimType (..), UniverseLevel (..), Visibility (..))
import qualified AST
import Core.Check (CoreError (..), convertible, infer)
import Core.Lower (LowerError (..), lowerCheckedContext, lowerCheckedTerm, lowerCheckedTermWithType, lowerContextTerm, lowerDataDeclarations, lowerGlobalEnv, lowerTerm)
import qualified Core.Syntax as Core
import Core.Validate (ValidationError (..), validateClosedGlobalEnv, validateGlobalEnv)
import Diagnostics (SourcePos (..), SourceSpan (..))
import qualified Data.Map.Strict as Map
import Support (assert, defineOrDie)
import TypeChecker (Context (..), DataInfo (..), emptyContext)
import TypeChecker.Types (extendContextType)

var :: Identifier -> AST.Expression
var = AST.Variable

typeUniverse :: AST.Expression
typeUniverse = AST.Universe TypeLevel

testCoreLowering :: Context -> IO ()
testCoreLowering prelude = do
    let x = Identifier "x"
        a = Identifier "A"
        lower = lowerTerm []
        surfaceIdentity =
            AST.Lambda Explicit a (Just typeUniverse) (AST.Lambda Explicit x (Just (var a)) (var x))
        coreIdentity = Core.Lambda Explicit Core.typeSort (Core.Lambda Explicit (Core.Bound 0) (Core.Bound 0))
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
            == Right (Core.Lambda Explicit Core.typeSort (Core.Lambda Explicit (Core.Bound 0) (Core.Bound 0)))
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
            == Right (Core.Pi Implicit Core.typeSort (Core.Bound 0))
        )
        "pi binds its codomain"

    assert (lower (AST.Universe (UFixed 2)) == Right (Core.typeAt 1)) "fixed universe lowers"
    mapM_
        (\level -> assert (lower (AST.Universe level) == Left (UnsupportedUniverse level)) ("rejects universe " ++ show level))
        [UVar 0, UMax (UFixed 2) (UFixed 3), USucc (UFixed 2)]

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
            assert (reconstructed "Unit" == Just Core.typeSort) "Unit is a datatype, not its constructor's type"
            assert
                (reconstructed "Pair" == Just (Core.Pi Explicit Core.typeSort (Core.Pi Explicit Core.typeSort Core.typeSort)))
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
    selfChecked <- defineOrDie prelude "selfEq :: (b :: Bool) -> Id Bool b b\nselfEq b = case b as c return Id Bool b b of { True -> Refl Bool True; False -> Refl Bool False }"
    indexChecked <-
        defineOrDie
            prelude
            "data VecCore a :: Nat -> Type where\n    VNilCore :: VecCore a Zero\n    VConsCore :: {k :: Nat} -> a -> VecCore a k -> VecCore a (Succ k)\n\nindexRefl :: (n :: Nat) -> VecCore Nat n -> Id Nat n n\nindexRefl n xs = case xs as ys return Id Nat n n of\n    VNilCore -> Refl Nat Zero\n    VConsCore x rest -> Refl Nat n\n"
    let realEnvironment source definitions = do
            declarations <- lowerDataDeclarations source
            let ordinary name = case (Map.lookup name (contextTypes source), Map.lookup name (contextValues source)) of
                    (Just ty, Just value) -> (,) <$> lowerContextTerm source [] ty <*> lowerContextTerm source [] value
                    _ -> Left (MissingLetType name)
                checkedDefinition name = do
                    ty <- maybe (Left (MissingLetType name)) (lowerContextTerm source []) (Map.lookup name (contextTypes source))
                    value <- maybe (Left (MissingLetType name)) (lowerCheckedTerm source []) (Map.lookup name (contextValues source))
                    pure (ty, value)
            string <- ordinary (Identifier "String")
            definitionsLowered <- mapM (\name -> (,) name <$> checkedDefinition name) definitions
            pure
                ( Core.emptyGlobalEnv
                    { Core.globalDataDeclarations = declarations
                    , Core.globalTypes = Map.fromList ((Identifier "String", fst string) : [(name, ty) | (name, (ty, _)) <- definitionsLowered])
                    , Core.globalDefinitions = Map.fromList ((Identifier "String", snd string) : [(name, value) | (name, (_, value)) <- definitionsLowered])
                    }
                , Map.fromList [(name, value) | (name, (_, value)) <- definitionsLowered]
                )
        boolT = Core.Global (Core.DataRef (Identifier "Bool"))
        reflOf ty value = Core.Application Explicit (Core.Application Explicit Core.Reflexivity ty) value
        identityOf ty left right = Core.Application Explicit (Core.Application Explicit (Core.Application Explicit Core.Identity ty) left) right
        constructorTerm owner name = Core.Global (Core.ConstructorRef (Identifier owner) (Identifier name))
    case realEnvironment selfChecked [Identifier "selfEq"] of
        Right (environment, definitions) -> do
            let call argument = Core.Application Explicit (Core.Global (Core.DefinitionRef (Identifier "selfEq"))) argument
                trueTerm = constructorTerm "Bool" "True"
                falseTerm = constructorTerm "Bool" "False"
            assert (validateGlobalEnv environment == Right ()) "the target-abstracting case validates"
            assert (convertible environment (call trueTerm) (reflOf boolT trueTerm) == Right True && convertible environment (call falseTerm) (reflOf boolT falseTerm) == Right True) "the case reduces to the matching reflexivity"
            assert
                ( case Map.lookup (Identifier "selfEq") definitions of
                    Just (Core.Lambda _ _ (Core.Case _ motive _)) -> motive == Core.Lambda Explicit boolT (identityOf boolT (Core.Bound 0) (Core.Bound 0))
                    _ -> False
                )
                "the motive depends on its own value binder, not the outer variable"
        Left failure -> assert False ("the self-equality case lowers: " ++ show failure)
    let vecName = Identifier "VecCore"
        natT = Core.Global (Core.DataRef natName)
    case realEnvironment indexChecked [Identifier "indexRefl"] of
        Right (environment, definitions) -> do
            let declarations = Core.globalDataDeclarations environment
                firstVisibility name = case Map.lookup vecName declarations >>= Map.lookup (Identifier name) . Core.coreDataConstructors of
                    Just (Core.Pi visibility _ _) -> visibility
                    _ -> Explicit
                zero = constructorTerm "Nat" "Zero"
                one = Core.Application Explicit (constructorTerm "Nat" "Succ") zero
                nilNat = Core.Application (firstVisibility "VNilCore") (constructorTerm "VecCore" "VNilCore") natT
                consNat = Core.Application Explicit (Core.Application Explicit (Core.Application Implicit (Core.Application (firstVisibility "VConsCore") (constructorTerm "VecCore" "VConsCore") natT) zero) zero) nilNat
                call index vector = Core.Application Explicit (Core.Application Explicit (Core.Global (Core.DefinitionRef (Identifier "indexRefl"))) index) vector
            assert (validateGlobalEnv environment == Right ()) "the indexed case with a hidden binder validates"
            assert (either (const False) (\ty -> convertible environment ty (identityOf natT zero zero) == Right True) (infer environment [] (call zero nilNat))) "the empty vector case infers the identity at Zero"
            assert (convertible environment (call zero nilNat) (reflOf natT zero) == Right True) "the empty vector case reduces"
            assert (convertible environment (call one consNat) (reflOf natT one) == Right True) "the cons case reduces with its hidden index"
            assert
                ( case Map.lookup (Identifier "indexRefl") definitions of
                    Just (Core.Lambda _ _ (Core.Lambda _ _ (Core.Case _ _ alternatives))) ->
                        [count | Core.ConstructorAlt (Core.ConstructorRef _ (Identifier "VConsCore")) count _ <- alternatives] == [3]
                    _ -> False
                )
                "the cons alternative binds the hidden index and both explicit fields"
        Left failure -> assert False ("the indexed case lowers: " ++ show failure)
    reflChecked <-
        defineOrDie
            prelude
            "reflElim :: (x :: Nat) -> (y :: Nat) -> Id Nat x y -> Id Nat x y\nreflElim x y proof = case proof as p return Id Nat x y of\n    Refl -> Refl Nat x\n\nfixedRefl :: Id Nat Zero Zero -> Nat\nfixedRefl proof = case proof as p return Nat of\n    Refl -> Zero\n"
    case realEnvironment reflChecked [Identifier "reflElim", Identifier "fixedRefl"] of
        Right (environment, definitions) -> do
            let zero = constructorTerm "Nat" "Zero"
                one = Core.Application Explicit (constructorTerm "Nat" "Succ") zero
                natT' = Core.Global (Core.DataRef natName)
                reflNat value = reflOf natT' value
                reflElimCall left right proof = Core.Application Explicit (Core.Application Explicit (Core.Application Explicit (Core.Global (Core.DefinitionRef (Identifier "reflElim"))) left) right) proof
                fixedCall proof = Core.Application Explicit (Core.Global (Core.DefinitionRef (Identifier "fixedRefl"))) proof
            assert (validateGlobalEnv environment == Right ()) "the lowered equality cases validate"
            assert (either (const False) (\ty -> convertible environment ty (identityOf natT' zero zero) == Right True) (infer environment [] (reflElimCall zero zero (reflNat zero)))) "a closed equality elimination infers the identity"
            assert (convertible environment (reflElimCall zero zero (reflNat zero)) (reflNat zero) == Right True) "equality elimination reduces at Zero"
            assert (convertible environment (reflElimCall one one (reflNat one)) (reflNat one) == Right True) "equality elimination reduces at Succ Zero"
            assert (convertible environment (fixedCall (reflNat zero)) zero == Right True) "a fixed endpoint case reduces"
            assert
                ( case Map.lookup (Identifier "reflElim") definitions of
                    Just (Core.Lambda _ _ (Core.Lambda _ _ (Core.Lambda _ _ (Core.Case _ (Core.Lambda _ _ (Core.Lambda _ _ resultType)) [Core.ReflAlt _])))) ->
                        resultType == identityOf natT' (Core.Bound 4) (Core.Bound 1)
                    _ -> False
                )
                "the motive abstracts the right endpoint and keeps the left one"
        Left failure -> assert False ("the equality cases lower: " ++ show failure)
    let proofName = Identifier "proof"
        proofContext ty = extendContextType proofName ty prelude
        identityOfNat left right = AST.Application Explicit (AST.Application Explicit (AST.Application Explicit AST.Identity (AST.Variable natName)) left) right
        zeroName = AST.Variable (Identifier "Zero")
        reflCase motive branches = AST.Case (AST.Variable proofName) motive branches
        reflMotive = Just (Identifier "p", AST.Variable natName)
        reflBranch pattern = AST.CaseBranch pattern [AST.GuardedRhs [] zeroName] []
        lowerProof context expression = lowerCheckedTerm context [proofName] expression
        zeroProof = proofContext (identityOfNat zeroName zeroName)
        reflPattern = AST.PatCon (Identifier "Refl") []
    assert (lowerProof zeroProof (reflCase Nothing [reflBranch reflPattern]) == Left (MissingCaseMotive (reflCase Nothing [reflBranch reflPattern]))) "a missing motive is reported before dispatch"
    assert (lowerProof (proofContext (AST.Variable natName)) (reflCase reflMotive [reflBranch reflPattern]) == Left (CaseConstructorMismatch natName (Identifier "Refl"))) "a Refl branch on a datatype target is a constructor mismatch"
    let twoChildren = reflBranch (AST.PatCon (Identifier "Refl") [AST.PatVar (Identifier "a"), AST.PatVar (Identifier "b")])
        nestedAs = reflBranch (AST.PatAs (Identifier "q") (AST.PatTuple []))
        guardedRefl = AST.CaseBranch reflPattern [AST.GuardedRhs [AST.BoolGuard zeroName] zeroName] []
        whereRefl = AST.CaseBranch reflPattern [AST.GuardedRhs [] zeroName] [AST.Evaluation zeroName]
    mapM_
        (\rejected -> assert (lowerProof zeroProof (reflCase reflMotive [rejected]) == Left (UnsupportedCaseBranch rejected)) "an unsupported equality branch is rejected")
        [twoChildren, nestedAs, guardedRefl, whereRefl]
    assert (lowerProof zeroProof (reflCase reflMotive []) == Left (UnsupportedReflBranches [])) "an equality case needs its branch"
    let zeroRefl = Core.Application Explicit (Core.Application Explicit Core.Reflexivity (Core.Global (Core.DataRef natName))) (Core.Global (Core.ConstructorRef natName (Identifier "Zero")))
        reflAlternatives context pattern body = case lowerProof context (reflCase reflMotive [AST.CaseBranch pattern [AST.GuardedRhs [] body] []]) of
            Right (Core.Case _ _ alternatives) -> Just alternatives
            _ -> Nothing
    assert (reflAlternatives zeroProof AST.PatWild zeroName == Just [Core.ReflAlt (Core.Global (Core.ConstructorRef natName (Identifier "Zero")))]) "a wildcard equality branch lowers"
    assert (reflAlternatives zeroProof (AST.PatVar (Identifier "q")) (AST.Variable (Identifier "q")) == Just [Core.ReflAlt zeroRefl]) "a variable equality branch is replaced by the reflexivity proof"
    assert (reflAlternatives zeroProof (AST.PatAs (Identifier "q") reflPattern) (AST.Variable (Identifier "q")) == Just [Core.ReflAlt zeroRefl]) "an as-pattern over Refl is replaced by the reflexivity proof"
    assert (reflAlternatives zeroProof (AST.PatAs (Identifier "q") AST.PatWild) (AST.Variable (Identifier "q")) == Just [Core.ReflAlt zeroRefl]) "an as-pattern over a wildcard is replaced by the reflexivity proof"
    let endpoints = extendContextType (Identifier "y") (AST.Variable natName) (extendContextType (Identifier "x") (AST.Variable natName) prelude)
        shadowContext = extendContextType proofName (identityOfNat (AST.Variable (Identifier "x")) (AST.Variable (Identifier "y"))) endpoints
        shadowRefl = Core.Application Explicit (Core.Application Explicit Core.Reflexivity (Core.Global (Core.DataRef natName))) (Core.Bound 2)
    assert
        ( case lowerCheckedTerm shadowContext [proofName, Identifier "y", Identifier "x"] (reflCase reflMotive [AST.CaseBranch (AST.PatVar (Identifier "y")) [AST.GuardedRhs [] (AST.Variable (Identifier "y"))] []]) of
            Right (Core.Case _ _ [Core.ReflAlt body]) -> body == shadowRefl
            _ -> False
        )
        "a branch binder named like the right endpoint shadows it"
    let malformed = proofContext (AST.Application Implicit (AST.Application Explicit (AST.Application Explicit AST.Identity (AST.Variable natName)) zeroName) zeroName)
    assert (case lowerProof malformed (reflCase reflMotive [reflBranch reflPattern]) of Left (UnsupportedCaseTarget _) -> True; _ -> False) "an identity type with the wrong visibility is rejected"
    irrefutableChecked <-
        defineOrDie
            prelude
            "literalDefault :: Int -> Int\nliteralDefault n = case n as m return Int of { 0 -> 1; other -> other }\n\nreflVar :: (x :: Nat) -> (y :: Nat) -> Id Nat x y -> Id Nat x y\nreflVar x y proof = case proof as p return Id Nat x y of\n    q -> q\n"
    case realEnvironment irrefutableChecked [Identifier "literalDefault", Identifier "reflVar"] of
        Right (environment, definitions) -> do
            let zero = constructorTerm "Nat" "Zero"
                one = Core.Application Explicit (constructorTerm "Nat" "Succ") zero
                natT' = Core.Global (Core.DataRef natName)
                definitionCall name = Core.Global (Core.DefinitionRef (Identifier name))
                int value = Core.Literal (LitInt value)
                literalCall value = Core.Application Explicit (definitionCall "literalDefault") (int value)
                reflVarCall left right proof = Core.Application Explicit (Core.Application Explicit (Core.Application Explicit (definitionCall "reflVar") left) right) proof
                proofOf value = reflOf natT' value
            assert (validateGlobalEnv environment == Right ()) "the irrefutable defaults validate"
            assert (convertible environment (literalCall 0) (int 1) == Right True && convertible environment (literalCall 7) (int 7) == Right True) "a variable default returns the scrutinee"
            assert (convertible environment (reflVarCall one one (proofOf one)) (proofOf one) == Right True) "a variable equality branch returns the proof"
            assert
                ( case Map.lookup (Identifier "literalDefault") definitions of
                    Just (Core.Lambda _ _ (Core.Case _ _ alternatives)) -> [body | Core.DefaultAlt body <- alternatives] == [Core.Bound 0]
                    _ -> False
                )
                "the default body is the bound scrutinee"
            assert
                (maybe False hasOnlyReflAlt (Map.lookup (Identifier "reflVar") definitions))
                "the equality alternatives bind nothing"
        Left failure -> assert False ("the irrefutable cases lower: " ++ show failure)
    let xsName = Identifier "xs"
        vecIn ty = extendContextType xsName ty (extendContextType (Identifier "n") (AST.Variable natName) indexChecked)
        vecApp index = AST.Application Explicit (AST.Application Explicit (AST.Variable vecName) (AST.Variable natName)) index
        vecCase patterns = AST.Case (AST.Variable xsName) (Just (Identifier "ys", AST.Variable natName)) patterns
        vecBranch pattern = AST.CaseBranch pattern [AST.GuardedRhs [] (AST.Variable (Identifier "Zero"))] []
        lowerVec context expression = lowerCheckedTerm context [xsName, Identifier "n"] expression
        isApplication e = case e of AST.Located _ inner -> isApplication inner; AST.Application {} -> True; _ -> False
    assert
        ( case lowerVec (vecIn (vecApp (AST.Application Explicit (AST.Variable (Identifier "Succ")) (AST.Variable (Identifier "n"))))) (vecCase []) of
            Left (UnsupportedCaseIndex index) -> isApplication index
            _ -> False
        )
        "a non-variable index is rejected"
    assert (lowerVec (vecIn (AST.Application Explicit (AST.Variable vecName) (AST.Variable natName))) (vecCase []) == Left (UnsupportedDependentCase (vecCase []))) "a partially applied indexed family is rejected"
    let tooFew = vecBranch (AST.PatCon (Identifier "VConsCore") [AST.PatVar (Identifier "x")])
        tooMany = vecBranch (AST.PatCon (Identifier "VConsCore") [AST.PatVar (Identifier "x"), AST.PatVar (Identifier "y"), AST.PatVar (Identifier "z")])
        vecN = vecIn (vecApp (AST.Variable (Identifier "n")))
    assert (lowerVec vecN (vecCase [tooFew]) == Left (UnsupportedConstructorBinders (Identifier "VConsCore"))) "too few explicit patterns are rejected after hidden replay"
    assert (lowerVec vecN (vecCase [tooMany]) == Left (UnsupportedConstructorBinders (Identifier "VConsCore"))) "too many explicit patterns are rejected after hidden replay"
    assert (lowerVec (vecIn (vecApp (AST.Variable (Identifier "Zero")))) (vecCase []) == Left (UnsupportedCaseIndex (AST.Variable (Identifier "Zero")))) "a constructor constant is not an index variable"
    assert
        ( lowerVec vecN (vecCase [vecBranch (AST.PatCon (Identifier "VConsCore") [AST.PatVar (Identifier "n"), AST.PatVar (Identifier "y")])])
            == Left (ShadowedCaseIndex (Identifier "n"))
        )
        "a pattern variable that shadows an index is rejected"
    assert
        ( case lowerVec vecN (AST.Case (AST.Variable xsName) (Just (Identifier "n", AST.Variable (Identifier "n"))) [vecBranch (AST.PatCon (Identifier "VNilCore") [])]) of
            Right (Core.Case _ (Core.Lambda _ _ (Core.Lambda _ _ (Core.Bound 0))) _) -> True
            _ -> False
        )
        "a motive binder named like an index shadows it in the motive result"
    let twoName = Identifier "Two"
        twoType = AST.Pi Explicit (Identifier "i") (AST.Variable natName) (AST.Pi Explicit (Identifier "j") (AST.Variable natName) (AST.Universe TypeLevel))
        twoIndices = [(Explicit, Identifier "i", AST.Variable natName), (Explicit, Identifier "j", AST.Variable natName)]
        twoBase = extendContextType xsName (AST.Application Explicit (AST.Application Explicit (AST.Variable twoName) (AST.Variable (Identifier "n"))) (AST.Variable (Identifier "n"))) (extendContextType (Identifier "n") (AST.Variable natName) prelude)
        twoContext = twoBase{contextData = Map.insert twoName (DataInfo [] twoIndices twoType []) (contextData prelude), contextTypes = Map.insert twoName twoType (contextTypes twoBase)}
    assert
        ( case lowerVec twoContext (vecCase []) of
            Left (UnsupportedCaseIndex index) -> index == AST.Variable (Identifier "n")
            _ -> False
        )
        "a repeated index variable is rejected"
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
        indexedType = AST.Pi Explicit (Identifier "i") (AST.Variable natName) (AST.Universe TypeLevel)
        indexedContext =
            (withTarget (AST.Variable indexed))
                { contextData = Map.insert indexed (DataInfo [] [(Explicit, Identifier "i", AST.Variable natName)] indexedType []) (contextData prelude)
                , contextTypes = Map.insert indexed indexedType (contextTypes (withTarget (AST.Variable indexed)))
                }
    assert (lowerIn indexedContext (caseOf (explicitMotive natResult) []) == Left (UnsupportedDependentCase (caseOf (explicitMotive natResult) []))) "a partially applied indexed datatype is rejected"
    let hidden = Identifier "Hidden"
        hiddenConstructor = Identifier "MkHidden"
        hiddenType = AST.Pi Implicit (Identifier "t") (AST.Universe TypeLevel) (AST.Variable hidden)
        hiddenContext =
            (withTarget (AST.Variable hidden))
                { contextData = Map.insert hidden (DataInfo [] [] (AST.Universe TypeLevel) [(hiddenConstructor, hiddenType)]) (contextData prelude)
                , contextTypes = Map.insert hiddenConstructor hiddenType (Map.insert hidden (AST.Universe TypeLevel) (contextTypes (withTarget (AST.Variable hidden))))
                }
        hiddenBranch = branch (AST.PatCon hiddenConstructor []) (AST.Variable (Identifier "Zero"))
    assert
        ( case lowerIn hiddenContext (caseOf (explicitMotive natResult) [hiddenBranch]) of
            Right (Core.Case _ _ [Core.ConstructorAlt _ count _]) -> count == 1
            _ -> False
        )
        "a hidden constructor binder becomes a Core branch binder"
    assert (lowerIn hiddenContext (caseOf (explicitMotive natResult) [branch (AST.PatCon hiddenConstructor [AST.PatVar k]) (AST.Variable k)]) == Left (UnsupportedConstructorBinders hiddenConstructor)) "an extra explicit pattern after hidden replay is rejected"
    let nested = branch (AST.PatCon (Identifier "Succ") [AST.PatCon (Identifier "Succ") [AST.PatVar k]]) (AST.Variable k)
        guardedBy condition = AST.CaseBranch (AST.PatCon (Identifier "Zero") []) [AST.GuardedRhs [AST.BoolGuard (AST.Variable (Identifier condition))] (AST.Variable (Identifier "Zero"))] []
        withWhere = AST.CaseBranch (AST.PatCon (Identifier "Zero") []) [AST.GuardedRhs [] (AST.Variable (Identifier "Zero"))] [AST.Evaluation (AST.Variable k)]
        wrongOwner = branch (AST.PatCon (Identifier "True") []) (AST.Variable (Identifier "Zero"))
    assert
        ( case lowerIn natContext (caseOf (explicitMotive natResult) [nested]) of
            Right (Core.Case (Core.Bound 0) _ [Core.ConstructorAlt outer 1 (Core.Case (Core.Bound 0) _ [Core.ConstructorAlt inner 1 (Core.Bound 0)])]) -> outer == inner
            _ -> False
        )
        "a nested constructor pattern becomes a match in the branch"
    assert (lowerIn natContext (caseOf (explicitMotive natResult) [guardedBy "False"]) == Left (UnsupportedCaseBranch (guardedBy "False"))) "a branch whose guard may fail without another branch is rejected"
    assert (lowerIn natContext (caseOf (explicitMotive natResult) [guardedBy "True"]) == lowerIn natContext (caseOf (explicitMotive natResult) [zeroBranch])) "a guard that always holds changes the match"
    assert (lowerIn natContext (caseOf (explicitMotive natResult) [withWhere]) == Left (UnsupportedCaseBranch withWhere)) "a branch with where bindings is rejected"
    assert (lowerIn natContext (caseOf (explicitMotive natResult) [wrongOwner]) == Left (CaseConstructorMismatch natName (Identifier "True"))) "a constructor of another datatype is rejected"
    let intResult = AST.PrimType PTInt
        literalCase = caseOf (explicitMotive intResult) [branch (AST.PatLit (LitInt 0)) (AST.Literal (LitInt 1)), branch AST.PatWild (AST.Literal (LitInt 2))]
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
    let intMotive = Core.Lambda Explicit (Core.PrimitiveType PTInt) (Core.PrimitiveType PTInt)
        literalAlternatives pattern = case lowerIn intContext (caseOf (explicitMotive intResult) [branch pattern (AST.Variable k)]) of
            Right (Core.Case (Core.Bound 0) motive alternatives) | motive == intMotive -> Just alternatives
            _ -> Nothing
    assert (literalAlternatives (AST.PatVar k) == Just [Core.DefaultAlt (Core.Bound 0)]) "a variable default is replaced by the scrutinee"
    assert (literalAlternatives (AST.PatAs k AST.PatWild) == Just [Core.DefaultAlt (Core.Bound 0)]) "an as-pattern default is replaced by the scrutinee"
    assert (literalAlternatives (AST.PatAs k (AST.PatLit (LitInt 0))) == Just [Core.LiteralAlt (LitInt 0) (Core.Literal (LitInt 0))]) "an as-pattern over a literal is replaced by the literal"
    assert (lowerIn intContext (caseOf (explicitMotive intResult) [branch (AST.PatAs k (AST.PatTuple [])) (AST.Variable k)]) == Left (UnsupportedCaseBranch (branch (AST.PatCon (Identifier "Unit") []) (AST.Variable n)))) "a nested as-pattern of another type is rejected"
    assert (lowerIn natContext (caseOf (explicitMotive natResult) [branch (AST.PatAs k (AST.PatCon (Identifier "Zero") [])) (AST.Variable k)]) == lowerIn natContext (caseOf (explicitMotive natResult) [zeroBranch])) "an as-pattern over a constructor is replaced by the constructor"
    assert (lowerCheckedTerm prelude [] (AST.Variable (Identifier "Unit")) == Left (AmbiguousGlobalReference (Identifier "Unit"))) "a same-spelled datatype and constructor is rejected"
    assert (lowerCheckedTerm prelude [] (AST.Variable (Identifier "Zero")) == Right (Core.Global (Core.ConstructorRef natName (Identifier "Zero")))) "a constructor name resolves to its owner"

    -- end-to-end context lowering and closed kernel validation
    let batch2bProgram =
            "data Unit = Unit\n"
                <> "data Bool = False | True\n"
                <> "data Nat = Zero | Succ Nat\n"
                <> "data LazyNat = LZ | LS (Unit -> LazyNat)\n"
                <> "class Inhabited a where\n"
                <> "    default :: a\n"
                <> "instance Inhabited LazyNat where\n"
                <> "    default = LZ\n"
                <> "add :: Nat -> Nat -> Nat\n"
                <> "add Zero y = y\n"
                <> "add (Succ m) y = Succ (add m y)\n"
                <> "hasAtLeast :: Nat -> LazyNat -> Bool\n"
                <> "hasAtLeast Zero _ = True\n"
                <> "hasAtLeast (Succ _) LZ = False\n"
                <> "hasAtLeast (Succ m) (LS rest) = hasAtLeast m (rest Unit)\n"
                <> "partial nonstandard :: Unit -> LazyNat\n"
                <> "nonstandard u = LS nonstandard\n"
                <> "has3 :: Id Bool (hasAtLeast (Succ (Succ (Succ Zero))) (nonstandard Unit)) True\n"
                <> "has3 = byRun (hasAtLeast (Succ (Succ (Succ Zero))) (nonstandard Unit))\n"
    batch2bContext <- defineOrDie emptyContext batch2bProgram
    case lowerCheckedContext batch2bContext of
        Left failure -> assert False ("batch2b context lowers: " ++ show failure)
        Right env -> do
            assert (validateClosedGlobalEnv env == Right ()) "lowered context validates as closed global environment"
            let nonstandardName = Identifier "nonstandard"
                addName = Identifier "add"
                zeroTerm = constructorTerm "Nat" "Zero"
                succTerm arg = Core.Application Explicit (constructorTerm "Nat" "Succ") arg
                oneTerm = succTerm zeroTerm
                twoTerm = succTerm oneTerm
                unitTerm = constructorTerm "Unit" "Unit"
                lsTerm = constructorTerm "LazyNat" "LS"
                nonstandardRef = Core.Global (Core.DefinitionRef nonstandardName)
                addCall leftArg rightArg = Core.Application Explicit (Core.Application Explicit (Core.Global (Core.DefinitionRef addName)) leftArg) rightArg
            assert (Map.member nonstandardName (Core.globalPartialWitnesses env)) "partial definition has a witness in globalPartialWitnesses"
            assert (Map.notMember nonstandardName (Core.globalDefinitions env)) "partial definition is omitted from globalDefinitions"
            assert (not (Map.null (Core.globalRunFacts env))) "byRun fact is recorded in globalRunFacts"
            let withoutRunFacts = env{Core.globalRunFacts = Map.empty}
            assert
                ( case validateClosedGlobalEnv withoutRunFacts of
                    Left (InvalidGlobalDefinition (Identifier "has3") (UnrecordedByRunFact _)) -> True
                    _ -> False
                )
                "dropping globalRunFacts is rejected with UnrecordedByRunFact"
            assert
                (infer env [] (Core.ByRun (Core.Bound 0)) == Left (ByRunNotClosed (Core.Bound 0)))
                "open ByRun term is rejected in Core.Check.infer"
            assert
                ( convertible env (Core.Application Explicit nonstandardRef unitTerm) (Core.Application Explicit lsTerm nonstandardRef)
                    == Right False
                )
                "partial definition stays opaque under conversion"
            assert (convertible env (addCall oneTerm oneTerm) twoTerm == Right True) "total add reduces in lowered core environment"
            let withoutWitness = env{Core.globalPartialWitnesses = Map.delete nonstandardName (Core.globalPartialWitnesses env)}
            assert
                (validateClosedGlobalEnv withoutWitness == Left (UnjustifiedGlobalAxiom nonstandardName))
                "dropping partial witness is rejected as an unjustified global axiom"
            case (Map.lookup nonstandardName (contextTypes batch2bContext), Map.lookup nonstandardName (contextValues batch2bContext)) of
                (Just nsTy, Just nsBody) -> case lowerCheckedTermWithType batch2bContext [] (Just nsTy) nsBody of
                    Right loweredBody -> do
                        let forgedEnv =
                                env
                                    { Core.globalPartialWitnesses = Map.delete nonstandardName (Core.globalPartialWitnesses env)
                                    , Core.globalDefinitions = Map.insert nonstandardName loweredBody (Core.globalDefinitions env)
                                    }
                        assert
                            (validateClosedGlobalEnv forgedEnv == Left (NonTerminatingCoreDefinition nonstandardName))
                            "copying partial recursive body into globalDefinitions is rejected by termination check"
                    Left failure -> assert False ("nonstandard body lowers: " ++ show failure)
                _ -> assert False "nonstandard type and value exist in checked context"

    -- GADT non-uniform parameter prefix and Batch 2B surface lowering forms
    gadtChecked <-
        defineOrDie
            emptyContext
            ( "data Bool = False | True\n"
                <> "data Nat = Zero | Succ Nat\n"
                <> "addition :: Nat -> Nat -> Nat\n"
                <> "addition Zero y = y\n"
                <> "addition (Succ x1) y = Succ (addition x1 y)\n"
                <> "data VecGADT (n :: Nat) (a :: Type) :: Type 1 where\n"
                <> "    VNilGADT :: VecGADT Zero a\n"
                <> "    VConsGADT :: a -> VecGADT n a -> VecGADT (Succ n) a\n"
                <> "isZeroDefault :: Nat -> Bool\n"
                <> "isZeroDefault Zero = True\n"
                <> "isZeroDefault _ = False\n"
                <> "whereHelper :: Nat -> Nat\n"
                <> "whereHelper n1 = case n1 of\n"
                <> "    Zero -> res\n"
                <> "      where\n"
                <> "        res :: Nat\n"
                <> "        res = Zero\n"
                <> "    Succ m -> m\n"
                <> "nonVarScrutinee :: Nat -> Bool\n"
                <> "nonVarScrutinee n1 = case addition n1 Zero of\n"
                <> "    Zero -> True\n"
                <> "    Succ _ -> False\n"
            )
    case lowerDataDeclarations gadtChecked of
        Right decls ->
            assert
                (fmap Core.coreDataParameterCount (Map.lookup (Identifier "VecGADT") decls) == Just 0)
                "GADT with non-uniform leading parameter gets coreDataParameterCount = 0"
        Left failure -> assert False ("GADT data declaration lowers: " ++ show failure)
    case lowerCheckedContext gadtChecked of
        Right env -> do
            let vecDecl = Map.lookup (Identifier "VecGADT") (Core.globalDataDeclarations env)
            assert (fmap Core.coreDataParameterCount vecDecl == Just 0) "VecGADT keeps 0 uniform parameters in lowered context"
            assert
                ( convertible env (Core.Application Explicit (Core.Global (Core.DefinitionRef (Identifier "isZeroDefault"))) (constructorTerm "Nat" "Zero")) (constructorTerm "Bool" "True") == Right True
                    && convertible env (Core.Application Explicit (Core.Global (Core.DefinitionRef (Identifier "isZeroDefault"))) (Core.Application Explicit (constructorTerm "Nat" "Succ") (constructorTerm "Nat" "Zero"))) (constructorTerm "Bool" "False") == Right True
                )
                "trailing wildcard branch expands and evaluates"
            let patVarCase =
                    AST.Case
                        (AST.Variable (Identifier "n"))
                        Nothing
                        [ branch (AST.PatCon (Identifier "Zero") []) (AST.Variable (Identifier "Zero"))
                        , branch (AST.PatVar (Identifier "other")) (AST.Variable (Identifier "other"))
                        ]
            assert
                ( case lowerCheckedTermWithType natContext [Identifier "n"] (Just (AST.Variable natName)) patVarCase of
                    Right (Core.Case (Core.Bound 0) _ [Core.ConstructorAlt (Core.ConstructorRef _ (Identifier "Zero")) 0 _, Core.ConstructorAlt (Core.ConstructorRef _ (Identifier "Succ")) 1 (Core.Application Explicit (Core.Global (Core.ConstructorRef _ (Identifier "Succ"))) (Core.Bound 0))]) -> True
                    _ -> False
                )
                "trailing variable default branch expands and reconstructs constructor application"
            assert
                ( convertible env (Core.Application Explicit (Core.Global (Core.DefinitionRef (Identifier "whereHelper"))) (constructorTerm "Nat" "Zero")) (constructorTerm "Nat" "Zero") == Right True
                )
                "where definition in case branch lowers to Core.Let"
            assert
                ( convertible env (Core.Application Explicit (Core.Global (Core.DefinitionRef (Identifier "nonVarScrutinee"))) (constructorTerm "Nat" "Zero")) (constructorTerm "Bool" "True") == Right True
                )
                "non-variable scrutinee case lowers via Core.Let"
        Left failure -> assert False ("GADT / Batch 2B context lowers: " ++ show failure)
    assert
        (lowerCheckedTermWithType prelude [] (Just (AST.Variable (Identifier "Unit"))) (AST.Tuple []) == Right (Core.Global (Core.ConstructorRef (Identifier "Unit") (Identifier "Unit"))))
        "empty tuple lowers to Unit constructor in value mode"
    assert
        (lowerCheckedTermWithType prelude [] (Just typeUniverse) (AST.Tuple []) == Right (Core.Global (Core.DataRef (Identifier "Unit"))))
        "empty tuple lowers to Unit type in type mode"
    assert
        (lowerCheckedTermWithType prelude [] (Just (AST.Pi Explicit (Identifier "a") (AST.Variable natName) (AST.Variable natName))) (AST.Lambda Explicit (Identifier "y") Nothing (AST.Variable (Identifier "y"))) == Right (Core.Lambda Explicit (Core.Global (Core.DataRef natName)) (Core.Bound 0)))
        "unannotated lambda lowers from expected Pi type"
    assert
        (lowerCheckedTermWithType prelude [] (Just (AST.PrimType PTInt)) (AST.Let (Identifier "v") Nothing (AST.Literal (LitInt 42)) (AST.Variable (Identifier "v"))) == Right (Core.Let (Core.PrimitiveType PTInt) (Core.Literal (LitInt 42)) (Core.Bound 0)))
        "unannotated let lowers by inferring value type"

    case lowerCheckedContext prelude of
        Right env -> assert (validateClosedGlobalEnv env == Right ()) "entire lowered prelude passes closed kernel validation"
        Left err -> assert False ("prelude lowers cleanly: " ++ show err)

    addZeroChecked <- defineOrDie prelude "additionZeroRight :: (x :: Nat) -> Id Nat (addition x Zero) x\nadditionZeroRight Zero = Refl Nat Zero\nadditionZeroRight (Succ k) = cong Succ (additionZeroRight k)"
    case lowerCheckedContext addZeroChecked of
        Right env -> assert (validateClosedGlobalEnv env == Right ()) "additionZeroRight over prelude passes closed kernel validation"
        Left err -> assert False ("additionZeroRight lowers cleanly: " ++ show err)

    convoyChecked <-
        defineOrDie
            prelude
            ( "convoyIsTrue :: (b :: Bool) -> IsTrue b -> Id Bool b True\n"
                <> "convoyIsTrue b p = case b of\n"
                <> "    True -> Refl Bool True\n"
                <> "    False -> abort (Id Bool False True) p\n"
            )
    case lowerCheckedContext convoyChecked of
        Right env -> do
            assert (validateClosedGlobalEnv env == Right ()) "convoy dependent case passes closed kernel validation"
            assert
                ( case Map.lookup (Identifier "convoyIsTrue") (Core.globalDefinitions env) of
                    Just (Core.Lambda _ _ (Core.Lambda _ _ (Core.Application Explicit (Core.Case _ _ alts) (Core.Bound 0)))) ->
                        length alts == 2
                    _ -> False
                )
                "convoy dependent case generalizes and applies the dependent binder"
        Left err -> assert False ("convoy dependent case lowers cleanly: " ++ show err)

    unitIndexChecked <-
        defineOrDie
            prelude
            ( "data TUnit :: Unit -> Type where\n"
                <> "    MkTUnit :: TUnit Unit\n"
                <> "useTUnit :: TUnit Unit -> Unit\n"
                <> "useTUnit MkTUnit = Unit\n"
            )
    case lowerCheckedContext unitIndexChecked of
        Right env -> assert (validateClosedGlobalEnv env == Right ()) "data T :: Unit -> Type where MkT :: T Unit lowers and validates"
        Left err -> assert False ("TUnit lowers cleanly: " ++ show err)

    typeFnOrderChecked <-
        defineOrDie
            prelude
            ( "zFn :: Type\n"
                <> "zFn = Bool -> Bool\n"
                <> "aFlip :: zFn\n"
                <> "aFlip b = not b\n"
            )
    case lowerCheckedContext typeFnOrderChecked of
        Right env -> assert (validateClosedGlobalEnv env == Right ()) "type-level function zFn defined after aFlip alphabetically lowers before aFlip"
        Left err -> assert False ("zFn/aFlip lowers cleanly: " ++ show err)

    selfTargetChecked <-
        defineOrDie
            prelude
            ( "selfTarget :: (b :: Bool) -> Id Bool b b\n"
                <> "selfTarget b = case b of\n"
                <> "    True -> Refl Bool b\n"
                <> "    False -> Refl Bool b\n"
            )
    case lowerCheckedContext selfTargetChecked of
        Right env -> assert (validateClosedGlobalEnv env == Right ()) "selfTarget constructor branches refine target variable"
        Left err -> assert False ("selfTarget lowers cleanly: " ++ show err)

    idxFunChecked <-
        defineOrDie
            prelude
            ( "idxFun :: Type -> Type 1\n"
                <> "idxFun a = Nat -> Type\n"
                <> "data MyVec (a :: Type) :: idxFun a where\n"
                <> "    MVNil :: MyVec a Zero\n"
                <> "    MVCons :: {k :: Nat} -> a -> MyVec a k -> MyVec a (Succ k)\n"
                <> "myVecTag :: (n :: Nat) -> MyVec Nat n -> Nat\n"
                <> "myVecTag n xs = case xs of\n"
                <> "    MVNil -> Zero\n"
                <> "    MVCons _ _ -> n\n"
            )
    case lowerCheckedContext idxFunChecked of
        Right env -> assert (validateClosedGlobalEnv env == Right ()) "MyVec with computed index telescope idxFun lowers and validates"
        Left err -> assert False ("IdxFun/MyVec lowers cleanly: " ++ show err)

    convoyReflChecked <-
        defineOrDie
            prelude
            ( "convoyRefl :: (x :: Nat) -> (y :: Nat) -> (prf :: Id Nat x y) -> IsTrue (natEq x y) -> IsTrue (natEq x x)\n"
                <> "convoyRefl x y prf q = case prf of\n"
                <> "    Refl -> q\n"
            )
    case lowerCheckedContext convoyReflChecked of
        Right env -> assert (validateClosedGlobalEnv env == Right ()) "convoyRefl lowers and validates in closed kernel"
        Left err -> assert False ("convoyRefl lowers cleanly: " ++ show err)

    let litMotiveExpr =
            AST.Application
                Explicit
                (AST.Application Explicit (AST.Application Explicit AST.Identity (AST.PrimType PTInt)) (AST.Variable (Identifier "n")))
                (AST.Variable (Identifier "n"))
        litSelfCase =
            AST.Case
                (AST.Variable (Identifier "n"))
                (Just (Identifier "m", litMotiveExpr))
                [ AST.CaseBranch (AST.PatLit (LitInt 0)) [AST.GuardedRhs [] (AST.Application Explicit (AST.Application Explicit AST.Reflexivity (AST.PrimType PTInt)) (AST.Literal (LitInt 0)))] []
                , AST.CaseBranch AST.PatWild [AST.GuardedRhs [] (AST.Application Explicit (AST.Application Explicit AST.Reflexivity (AST.PrimType PTInt)) (AST.Variable (Identifier "n")))] []
                ]
        litSelfCtx = extendContextType (Identifier "n") (AST.PrimType PTInt) prelude
    case lowerCheckedTerm litSelfCtx [Identifier "n"] litSelfCase of
        Right loweredLitCase@(Core.Case _ motive _) -> do
            assert
                ( motive
                    == Core.Lambda
                        Explicit
                        (Core.PrimitiveType PTInt)
                        ( Core.Application
                            Explicit
                            (Core.Application Explicit (Core.Application Explicit Core.Identity (Core.PrimitiveType PTInt)) (Core.Bound 0))
                            (Core.Bound 0)
                        )
                )
                "literal case explicit motive generalizes target variable"
            assert
                (either (const False) (const True) (infer Core.emptyGlobalEnv [Core.PrimitiveType PTInt] loweredLitCase))
                "literal case with generalized explicit motive infers in kernel"
        other -> assert False ("literal case explicit motive lowers cleanly: " ++ show other)

    shadowLocalChecked <-
        defineOrDie
            prelude
            ( "shadowLocalCase :: Nat -> Nat -> Nat\n"
                <> "shadowLocalCase k n =\n"
                <> "    let k :: Nat = Succ Zero\n"
                <> "    in case n of\n"
                <> "        Zero -> k\n"
                <> "        Succ m -> addition k m\n"
            )
    case lowerCheckedContext shadowLocalChecked of
        Right env -> assert (validateClosedGlobalEnv env == Right ()) "case branch with shadowed let-bound local lowers cleanly"
        Left err -> assert False ("shadowLocalCase lowers cleanly: " ++ show err)

hasOnlyReflAlt :: Core.Term -> Bool
hasOnlyReflAlt term = case term of
    Core.Lambda _ _ body -> hasOnlyReflAlt body
    Core.Case _ _ [Core.ReflAlt _] -> True
    _ -> False
