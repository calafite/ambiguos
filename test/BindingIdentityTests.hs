{-# LANGUAGE OverloadedStrings #-}

{-
author: Walter Linhares
created: 2026-12-18
modified: 2026-12-25
-}

module Main (main) where

import AST (CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), Literal (..), LocalId (..), Pattern (..), PrimOp (..), PrimType (..), RecordField (..), RecordInfo (..), Statement (..), Visibility (..), typeLevelAt, identifierForBindingKey, identifierLocalId, localIdentifier, unIdentifier)
import Core.Lower (lowerTerm)
import qualified Core.Syntax as Core
import qualified Data.Map.Strict as Map
import Data.Maybe (isJust)
import qualified Data.Set as Set

import Evaluation (Value (..), emptyEnvironment, environmentNames, evaluate, insertVar, quote)
import Evaluation.Strict (StrictValue (..), evalStrictClosed)
import FloatLiteral (floatFromNumber)
import Parser (parseProgram)
import PatternMatch (compileCaseBranches, compileClauses, noKnownGuard)
import Substitution (alphaEquivalent, freeVariables, freshIdentifier, freshLocalIdentifier)
import TypeChecker (Context (..), Goal (..), checkStatements, emptyContext, synthesize)
import TypeChecker.Declarations.Data (checkDataDeclaration, checkMutualDataDeclarationsElab)
import TypeChecker.Declarations.Definition (check, checkDefinition, checkFunctionDefinition, checkMutualDefinitions, checkTypeAlias)
import TypeChecker.Declarations.Record (checkClassDeclaration, checkInstanceDeclaration, checkRecordDeclaration)
import TypeChecker.Elaboration (builtinTypeSignature, checkElab, checkIsType, synthesizeElab)
import TypeChecker.Mutual (ElabOps (..), checkMutualDefinitionsElab)
import TypeChecker.Primitives (primitiveOpType)
import TypeChecker.Types (DataInfo (..), TypeDiagnostic (..), TypeError (..), extendContextType, runElab)

{- | checks that nested same-spelled source binders receive separate identities.
the body must retain the inner identity so existing context and evaluation
maps cannot confuse it with the outer binder.
-}
main :: IO ()
main = do
    let source =
            Lambda
                Explicit
                (Identifier "x")
                (Just (PrimType PTInt))
                (Lambda Explicit (Identifier "x") (Just (PrimType PTInt)) (Variable (Identifier "x")))
    (elaborated, _, goals) <- case synthesize emptyContext source of
        Left diagnostic -> fail (show diagnostic)
        Right result -> pure result
    assertCondition (null goals) "nested shadowing leaves no goals"
    case elaborated of
        Lambda _ outerBinder _ (Lambda _ innerBinder _ (Variable bodyReference)) -> do
            assertCondition (isJust (identifierLocalId outerBinder)) "the outer binder is resolved"
            assertCondition (isJust (identifierLocalId innerBinder)) "the inner binder is resolved"
            assertCondition (outerBinder /= innerBinder) "same-spelled binders have distinct identities"
            assertCondition (innerBinder == bodyReference) "the body refers to its nearest binder"
        _ -> fail "elaboration changed the nested lambda shape"
    let applied =
            Application
                Explicit
                (Application Explicit elaborated (Literal (LitInt 11)))
                (Literal (LitInt 29))
    assertCondition (evaluate emptyEnvironment applied == VLit (LitInt 29)) "evaluation respects nested binder identity"
    case lowerTerm [] elaborated of
        Left loweringError -> fail (show loweringError)
        Right _ -> pure ()
    let quoted = quote Set.empty (evaluate emptyEnvironment elaborated)
    assertCondition (quotedHasDistinctBinders quoted) "quotation preserves distinct local identities"
    verifyOuterAccess
    verifyCaseOuterAccess
    verifyStatementIngress
    verifyDirectMutualIngress
    verifyImplicitSignatureInClause
    verifyDirectCheckIngress
    verifyContextLocalIngress
    verifyEnvironmentIdentity
    verifyStrictClosureIdentity
    verifyQuoteResolvesRawBinder
    verifyCoreLoweringIdentity
    verifyConstructorNameShadow
    verifyAlphaRenaming elaborated
    verifyLocalDeclarationAlpha
    verifyDependentMeta
    verifyEscapingLocal
    verifyFreshLocalIdentity
    verifyFreshLocalAvoidsBase
    verifyGeneratedLocalIdentity
    verifyFreshLocalIdentityIsBelowEveryId
    verifyGeneratedPatternIdentity
    verifyGeneratedConstructorIdentity
    verifyGeneratedBindersAvoidSignatureIds
    verifyGeneralizedBinderIdentity
    verifyRecordGeneratedBinderIdentity
    verifyDirectRecordIngress
    verifyRecordFieldPreservesGlobal
    verifyDirectClassIngress
    verifyDirectClassFieldClaim
    verifyDirectDataIngress
    verifyDirectDataClaim
    verifyDirectDataElabClaim
    verifyDirectInstanceIngress
    verifyDirectInstanceHeadBinderIdentity
    verifyShadowedOtherwiseGuard
    verifyTopLevelRebinding
    verifyDirectDefinitionRebinding
    verifyDirectFunctionRebinding
    verifyDirectMutualRebinding
    verifyDirectMutualElabClaim
    verifyDirectMutualElabBinderIdentity
    verifyDirectTypeAliasRebinding
    verifyPrimitiveTypeBinders
    verifyCoreBuiltinTypeBinders
    verifySharedBuiltinSignature

{- | verifies strict closures retain the captured local identity under shadowing.
the inner same-spelled binding must not replace the outer captured value.
-}
verifyStrictClosureIdentity :: IO ()
verifyStrictClosureIdentity = do
    let outer = localIdentifier (LocalId 201) (Identifier "x")
        shadow = localIdentifier (LocalId 202) (Identifier "x")
        function = localIdentifier (LocalId 203) (Identifier "keep")
        argument = localIdentifier (LocalId 204) (Identifier "unused")
        expression =
            Let outer (Just (PrimType PTInt)) (Literal (LitInt 17))
                $ Let function Nothing (Lambda Explicit argument Nothing (Variable outer))
                $ Let shadow (Just (PrimType PTInt)) (Literal (LitInt 31))
                $ Application Explicit (Variable function) (Literal (LitInt 0))
    case evalStrictClosed 100 Map.empty Set.empty expression of
        Right (SValLit (LitInt 17), _) -> pure ()
        other -> fail ("strict closure captured the wrong same-spelled local: " ++ show other)

{- | verifies quotation gives typed identity to an unresolved closure binder.
the quoted body must refer to that same binder rather than its spelling.
-}
verifyQuoteResolvesRawBinder :: IO ()
verifyQuoteResolvesRawBinder = do
    let source = Lambda Explicit (Identifier "x") Nothing (Variable (Identifier "x"))
        quoted = quote Set.empty (evaluate emptyEnvironment source)
    case quoted of
        Lambda _ binder _ (Variable reference) -> do
            assertCondition (isJust (identifierLocalId binder)) "quotation resolves the closure binder"
            assertCondition (binder == reference) "quotation links the body to the typed binder"
        _ -> fail "quotation changed the closure expression shape"

{- | verifies core lowering preserves an outer reference beneath shadowing.
the core term must use the outer binder's de bruijn index.
-}
verifyCoreLoweringIdentity :: IO ()
verifyCoreLoweringIdentity = do
    let outer = localIdentifier (LocalId 780) (Identifier "x")
        shadow = localIdentifier (LocalId 781) (Identifier "x")
        source =
            Lambda
                Explicit
                outer
                (Just (PrimType PTInt))
                (Lambda Explicit shadow (Just (PrimType PTInt)) (Variable outer))
    case lowerTerm [] source of
        Right (Core.Lambda _ _ (Core.Lambda _ _ (Core.Bound 1))) -> pure ()
        Right term -> fail ("core lowering resolved the outer reference incorrectly: " ++ show term)
        Left loweringError -> fail (show loweringError)

{- | checks that an implicit signature binder stays in scope in its clauses.
generated declarations can refer to a type parameter from their body.
-}
verifyImplicitSignatureInClause :: IO ()
verifyImplicitSignatureInClause = do
    let functionName = Identifier "selectType"
        typeBinder = Identifier "a"
        argument = Identifier "value"
        signature =
            Pi
                Implicit
                typeBinder
                (Universe (typeLevelAt 1))
                (Pi Explicit argument (Variable typeBinder) (Universe (typeLevelAt 1)))
        clause = Clause functionName [PatVar argument] [GuardedRhs [] (Variable typeBinder)] []
    case checkMutualDefinitions emptyContext [(False, functionName, Just signature, Right [clause])] of
        Left diagnostic -> fail (show diagnostic)
        Right (_, names, goals) -> do
            assertCondition (functionName `elem` names) "the function with an implicit signature binder is checked"
            assertCondition (null goals) "the checked function leaves no goals"

{- | compares two names after resolving their independently written binders.
alpha-equivalent expressions must remain equal despite distinct allocations.
-}
verifyAlphaRenaming :: Expression -> IO ()
verifyAlphaRenaming original = do
    let renamed =
            Lambda
                Explicit
                (Identifier "outer")
                (Just (PrimType PTInt))
                (Lambda Explicit (Identifier "inner") (Just (PrimType PTInt)) (Variable (Identifier "inner")))
    (renamedElaboration, _, _) <- case synthesize emptyContext renamed of
        Left diagnostic -> fail (show diagnostic)
        Right result -> pure result
    assertCondition (alphaEquivalent original renamedElaboration) "alpha-renaming does not change expression meaning"

{- | verifies local declarations are alpha-renamed with their case branch.
recursive references must follow the corresponding declaration identity.
-}
verifyLocalDeclarationAlpha :: IO ()
verifyLocalDeclarationAlpha = do
    let scrutinee = Identifier "flag"
        leftName = localIdentifier (LocalId 301) (Identifier "loop")
        rightName = localIdentifier (LocalId 302) (Identifier "loop")
        leftCase =
            Case
                (Variable scrutinee)
                Nothing
                [ CaseBranch
                    PatWild
                    [GuardedRhs [] (Variable leftName)]
                    [Definition False leftName Nothing (Variable leftName)]
                ]
        rightCase =
            Case
                (Variable scrutinee)
                Nothing
                [ CaseBranch
                    PatWild
                    [GuardedRhs [] (Variable rightName)]
                    [Definition False rightName Nothing (Variable rightName)]
                ]
    assertCondition (alphaEquivalent leftCase rightCase) "case-local declarations are alpha-equivalent"

{- | checks dependent meta scope under repeated type-variable spellings.
the hole type must refer to the inner type id while the outer id remains
separately available in the goal's local telescope.
-}
verifyDependentMeta :: IO ()
verifyDependentMeta = do
    let outerType = Identifier "a"
        outerValue = Identifier "x"
        innerType = Identifier "a"
        innerValue = Identifier "y"
        source =
            Lambda Explicit outerType (Just (Universe (typeLevelAt 1)))
                $ Lambda Explicit outerValue (Just (Variable outerType))
                $ Lambda Explicit innerType (Just (Universe (typeLevelAt 1)))
                $ Lambda Explicit innerValue (Just (Variable innerType))
                $ Annotation (Hole Nothing) (Variable innerType)
    (_, _, goals) <- case synthesize emptyContext source of
        Left diagnostic -> fail (show diagnostic)
        Right result -> pure result
    case goals of
        [goal] -> do
            let localNames = map (identifierForBindingKey . fst) (goalLocals goal)
                localKeys = map fst (goalLocals goal)
                localIds = mapMaybeIdentifierId localNames
                typeBinders = filter ((== "a") . unIdentifier) localNames
            assertCondition (length localIds == 4) "the goal retains all four local identities"
            assertCondition (Set.size (Set.fromList localKeys) == 4) "the meta telescope stores four distinct typed local keys"
            case typeBinders of
                [innerTypeBinder, outerTypeBinder] -> do
                    assertCondition (innerTypeBinder /= outerTypeBinder) "same-spelled type binders remain distinct in the goal"
                    case goalExpected goal of
                        Variable expectedName -> do
                            assertCondition (expectedName == innerTypeBinder) "the meta expected type resolves to the inner type binder"
                            assertCondition (expectedName `elem` localNames) "the expected type identity does not escape its goal scope"
                        _ -> fail "the dependent meta expected a local type variable"
                _ -> fail "the goal retains both same-spelled type binders"
        _ -> fail "the dependent expression produces exactly one goal"

{- | verifies that an unbound local id cannot be reinterpreted by its spelling.
the public source entry point must reject identity escape instead of falling
back to a global or a same-named local.
-}
verifyEscapingLocal :: IO ()
verifyEscapingLocal = do
    let escaped = localIdentifier (LocalId 99) (Identifier "x")
    case synthesize emptyContext (Variable escaped) of
        Left _ -> pure ()
        Right _ -> fail "an escaped local identity must remain unbound"

{- | checks alpha-renaming preserves the identity namespace of a local binder.
a fresh local must not fall back to a source spelling that can alias globals.
-}
verifyFreshLocalIdentity :: IO ()
verifyFreshLocalIdentity = do
    let original = localIdentifier (LocalId 12) (Identifier "x")
        fresh = freshIdentifier original (Set.singleton original)
    assertCondition (isJust (identifierLocalId fresh)) "freshening keeps a local identity"
    assertCondition (fresh /= original) "freshening allocates a distinct local identity"
    assertCondition (unIdentifier fresh == unIdentifier original) "freshening preserves the display spelling"

{- | verifies freshening excludes its source identity even when not listed.
the caller's used set may omit the binder being renamed.
-}
verifyFreshLocalAvoidsBase :: IO ()
verifyFreshLocalAvoidsBase = do
    let original = localIdentifier (LocalId 0) (Identifier "x")
        fresh = freshIdentifier original Set.empty
    assertCondition (fresh /= original) "freshening excludes the original local id"

{- | verifies generated binders receive an unused typed local identity.
the source display spelling remains unchanged.
-}
verifyGeneratedLocalIdentity :: IO ()
verifyGeneratedLocalIdentity = do
    let base = Identifier "_arg0"
        existing = localIdentifier (LocalId 0) base
        generated = freshLocalIdentifier base (Set.singleton existing)
    assertCondition (identifierLocalId generated == Just (LocalId (-1))) "fresh generated binder uses a new local id"

{- | verifies fresh local ids stay apart from those of a source text, also the ones that are not listed.
the ids of a source text and of the elaborator start at zero and go up, so a generated id is negative
and below every known one. the next id above the known ones could belong to a later source binder.
-}
verifyFreshLocalIdentityIsBelowEveryId :: IO ()
verifyFreshLocalIdentityIsBelowEveryId = do
    let base = Identifier "_pat"
        used =
            Set.fromList
                [ localIdentifier (LocalId 3) (Identifier "tail")
                , localIdentifier (LocalId 770) (Identifier "b")
                , localIdentifier (LocalId (-4)) (Identifier "c")
                ]
        generated = freshLocalIdentifier base used
    assertCondition (identifierLocalId generated == Just (LocalId (-5))) "fresh local identity is below every known id"
    assertCondition (unIdentifier generated == unIdentifier base) "fresh generated binder retains its display spelling"

{- | verifies pattern compilation resolves its synthetic argument binder.
generated pattern names must not remain ordinary source identifiers.
-}
verifyGeneratedPatternIdentity :: IO ()
verifyGeneratedPatternIdentity = do
    let clause = Clause (Identifier "match") [PatWild] [GuardedRhs [] (Literal (LitInt 1))] []
    case compileClauses noKnownGuard Nothing [clause] of
        Lambda _ binder _ _ ->
            assertCondition (isJust (identifierLocalId binder)) "pattern expansion assigns a typed binder id"
        _ -> fail "pattern compilation did not produce its argument lambda"

{- | verifies constructor expansion gives each generated field a typed identity.
all field binders in one branch must be distinct from one another.
-}
verifyGeneratedConstructorIdentity :: IO ()
verifyGeneratedConstructorIdentity = do
    let branch = CaseBranch (PatCon (Identifier "Pair") [PatWild, PatWild]) [GuardedRhs [] (Literal (LitInt 1))] []
    case compileCaseBranches noKnownGuard (Identifier "subject") [branch] of
        Case _ _ [CaseBranch (PatCon _ [PatVar first, PatVar second]) _ _] -> do
            assertCondition (isJust (identifierLocalId first)) "first generated field binder has an id"
            assertCondition (isJust (identifierLocalId second)) "second generated field binder has an id"
            assertCondition (first /= second) "generated field binders have distinct identities"
        _ -> fail "case compilation did not produce the expected constructor branch"

{- | verifies generated clause and field binders do not reuse signature ids.
the resulting branch locals must be distinct from every signature binder.
-}
verifyGeneratedBindersAvoidSignatureIds :: IO ()
verifyGeneratedBindersAvoidSignatureIds = do
    let signatureBinder = localIdentifier (LocalId 0) (Identifier "a")
        signature =
            Pi
                Implicit
                signatureBinder
                (Universe (typeLevelAt 1))
                (Pi Explicit (Identifier "input") (PrimType PTInt) (PrimType PTInt))
        pattern = PatCon (Identifier "Pair") [PatWild, PatWild]
        clause = Clause (Identifier "inspect") [pattern] [GuardedRhs [] (Literal (LitInt 1))] []
    case compileClauses noKnownGuard (Just signature) [clause] of
        Lambda
            Implicit
            compiledBinder
            _
            (Lambda Explicit _ _ (Case _ _ (CaseBranch (PatCon _ [PatVar first, PatVar second]) _ _ : _))) -> do
                assertCondition (identifierLocalId compiledBinder == Just (LocalId 0)) "signature binder identity is preserved"
                assertCondition (identifierLocalId first /= Just (LocalId 0)) "first generated field avoids signature identity"
                assertCondition (identifierLocalId second /= Just (LocalId 0)) "second generated field avoids signature identity"
                assertCondition (first /= second) "generated fields have distinct identities"
        _ -> fail "clause compilation did not preserve the generated branch shape"

-- | checks a quoted expression retains two distinct nested binder ids.
quotedHasDistinctBinders :: Expression -> Bool
quotedHasDistinctBinders expression = case expression of
    Lambda _ outerBinder _ (Lambda _ innerBinder _ (Variable bodyReference)) ->
        isJust (identifierLocalId outerBinder)
            && isJust (identifierLocalId innerBinder)
            && outerBinder /= innerBinder
            && innerBinder == bodyReference
    _ -> False

-- | extracts local ids from a list of names for focused telescope assertions.
mapMaybeIdentifierId :: [Identifier] -> [LocalId]
mapMaybeIdentifierId = foldr collect []
  where
    collect name identities = maybe identities (: identities) (identifierLocalId name)

{- | checks that a nested type binder does not capture an outer value reference.
distinct dependent domains make a spelling-based context overwrite observable.
-}
verifyOuterAccess :: IO ()
verifyOuterAccess = do
    let typeBinder = Identifier "a"
        outerValue = Identifier "outer"
        innerValue = Identifier "inner"
        source =
            Lambda Explicit typeBinder (Just (Universe (typeLevelAt 1)))
                $ Lambda Explicit outerValue (Just (Variable typeBinder))
                $ Lambda Explicit typeBinder (Just (Universe (typeLevelAt 1)))
                $ Lambda Explicit innerValue (Just (Variable typeBinder)) (Variable outerValue)
    (elaborated, _, goals) <- case synthesize emptyContext source of
        Left diagnostic -> fail (show diagnostic)
        Right result -> pure result
    assertCondition (null goals) "outer access leaves no goals"
    let applied =
            Application
                Explicit
                ( Application
                    Explicit
                    ( Application
                        Explicit
                        (Application Explicit elaborated (PrimType PTInt))
                        (Literal (LitInt 41))
                    )
                    (PrimType PTFloat)
                )
                (Literal (LitFloat (floatFromNumber 2.5)))
    assertCondition (evaluate emptyEnvironment applied == VLit (LitInt 41)) "the outer local remains accessible under a shadowing type binder"

{- | checks a case branch retains an outer local through pattern binding.
the branch pattern receives its own id while the body uses the lambda id.
-}
verifyCaseOuterAccess :: IO ()
verifyCaseOuterAccess = do
    let outerName = Identifier "x"
        patternName = Identifier "y"
        source =
            Lambda Explicit outerName (Just (PrimType PTInt)) $
                Case
                    (Variable outerName)
                    Nothing
                    [CaseBranch (PatVar patternName) [GuardedRhs [] (Variable outerName)] []]
    (elaborated, _, goals) <- case synthesize emptyContext source of
        Left diagnostic -> fail (show diagnostic)
        Right result -> pure result
    assertCondition (null goals) "the case branch leaves no goals"
    let applied = Application Explicit elaborated (Literal (LitInt 13))
    assertCondition (evaluate emptyEnvironment applied == VLit (LitInt 13)) "the case body resolves its outer local"

{- | checks function clauses enter elaboration with resolved pattern ids.
the compiled lambda and its body must carry one identity rather than spellings.
-}
verifyStatementIngress :: IO ()
verifyStatementIngress = do
    let globalName = Identifier "identity"
        binderName = Identifier "x"
        typeBinder = Identifier "a"
        functionType = Pi Explicit typeBinder (PrimType PTInt) (PrimType PTInt)
        clause = Clause globalName [PatVar binderName] [GuardedRhs [] (Variable binderName)] []
        statement = FunctionDefinition False globalName (Just functionType) [clause]
    (updatedContext, _, goals) <- case checkStatements emptyContext [statement] of
        Left diagnostic -> fail (show diagnostic)
        Right result -> pure result
    assertCondition (null goals) "the resolved function has no goals"
    case Map.lookup globalName (contextValues updatedContext) of
        Just (Lambda _ resolvedBinder _ (Variable resolvedReference)) -> do
            assertCondition (isJust (identifierLocalId resolvedBinder)) "the compiled clause binder has a local identity"
            assertCondition (resolvedBinder == resolvedReference) "the compiled clause body refers to its binder"
        _ -> fail "the checked function keeps its compiled lambda shape"

{- | checks direct mutual-definition entry resolves clause pattern binders.
the helper must preserve the same identities as the statement entrypoint.
-}
verifyDirectMutualIngress :: IO ()
verifyDirectMutualIngress = do
    let globalName = Identifier "mutualIdentity"
        binderName = Identifier "x"
        typeBinder = Identifier "a"
        functionType = Pi Explicit typeBinder (PrimType PTInt) (PrimType PTInt)
        clause = Clause globalName [PatVar binderName] [GuardedRhs [] (Variable binderName)] []
        definition = (False, globalName, Just functionType, Right [clause])
    (updatedContext, _, goals) <- case checkMutualDefinitions emptyContext [definition] of
        Left diagnostic -> fail (show diagnostic)
        Right result -> pure result
    assertCondition (null goals) "the direct mutual definition has no goals"
    case Map.lookup globalName (contextValues updatedContext) of
        Just (Lambda _ resolvedBinder _ (Variable resolvedReference)) -> do
            assertCondition (isJust (identifierLocalId resolvedBinder)) "the direct mutual clause binder is resolved"
            assertCondition (resolvedBinder == resolvedReference) "the direct mutual clause body refers to its binder"
        _ -> fail "the direct mutual definition keeps its compiled lambda shape"

{- | verifies inferred type variables have stable local identities.
the generalized value type must refer to its own binder rather than its spelling.
-}
verifyGeneralizedBinderIdentity :: IO ()
verifyGeneralizedBinderIdentity = do
    let functionName = Identifier "genericIdentity"
        argumentName = Identifier "value"
        clause = Clause functionName [PatVar argumentName] [GuardedRhs [] (Variable argumentName)] []
    (updatedContext, _, goals) <- case checkMutualDefinitions emptyContext [(False, functionName, Nothing, Right [clause])] of
        Left diagnostic -> fail (show diagnostic)
        Right result -> pure result
    assertCondition (null goals) "the inferred identity definition has no goals"
    case Map.lookup functionName (contextTypes updatedContext) of
        Just (Pi Implicit typeBinder (Universe _) (Pi Explicit valueBinder (Variable domainBinder) (Variable resultBinder))) -> do
            assertCondition (isJust (identifierLocalId typeBinder)) "the generalized type binder has a local identity"
            assertCondition (isJust (identifierLocalId valueBinder)) "the generalized value binder has a local identity"
            assertCondition (typeBinder /= valueBinder) "generalized binders have distinct identities"
            assertCondition (domainBinder == typeBinder) "the domain refers to its generalized type binder"
            assertCondition (resultBinder == typeBinder) "the result refers to its generalized type binder"
        other -> fail ("the inferred identity type has an unexpected shape: " ++ show other)

{- | verifies generated record projections retain typed local binders.
the projection lambda must not use a display spelling as its semantic identity.
-}
verifyRecordGeneratedBinderIdentity :: IO ()
verifyRecordGeneratedBinderIdentity = do
    let source = "record BinderIdentity :: Type where { constructor MkBinderIdentity; value :: Int }"
    statements <- case parseProgram source of
        Left parseError -> fail (show parseError)
        Right parsed -> pure parsed
    (updatedContext, _, goals) <- case checkStatements emptyContext statements of
        Left diagnostic -> fail (show diagnostic)
        Right result -> pure result
    assertCondition (null goals) "the record declaration has no goals"
    case Map.lookup (Identifier "value") (contextValues updatedContext) of
        Just (Lambda _ recordBinder _ _) ->
            assertCondition (isJust (identifierLocalId recordBinder)) "the generated projection binder has a local identity"
        other -> fail ("the generated field projection has an unexpected shape: " ++ show other)

{- | verifies direct record checking resolves source parameter binders.
record fields and stored telescope types must share the parameter identity.
-}
verifyDirectRecordIngress :: IO ()
verifyDirectRecordIngress = do
    let source = "record DirectRecord (a :: Type) :: Type where { constructor MkDirectRecord; item :: a }"
    statements <- case parseProgram source of
        Left parseError -> fail (show parseError)
        Right parsed -> pure parsed
    (declaredName, parameters, declaredUniverse, fields, constructorName) <- case statements of
        [RecordDeclaration name params universe parsedFields maybeConstructor _] ->
            pure (name, params, universe, parsedFields, maybeConstructor)
        _ -> fail "the direct record source parses as one declaration"
    updatedContext <- case checkRecordDeclaration emptyContext Explicit declaredName parameters declaredUniverse fields constructorName of
        Left diagnostic -> fail (show diagnostic)
        Right result -> pure result
    case Map.lookup declaredName (contextRecords updatedContext) of
        Just info -> case recordParams info of
            [(_, resolvedParameter, _)] ->
                assertCondition (isJust (identifierLocalId resolvedParameter)) "the direct record parameter has a local identity"
            _ -> fail "the direct record keeps its parameter telescope"
        Nothing -> fail "the direct record is present in the context"

{- | keeps a record projection from replacing an existing global selector.
record-local projection metadata remains available through qualified access.
-}
verifyRecordFieldPreservesGlobal :: IO ()
verifyRecordFieldPreservesGlobal = do
    let fieldName = Identifier "claimedField"
        source = "record ClaimedRecord :: Type where { constructor MkClaimedRecord; claimedField :: Int }"
    (context, _, _) <- case checkStatements emptyContext [Definition False fieldName (Just (PrimType PTInt)) (Literal (LitInt 1))] of
        Left diagnostic -> fail (show diagnostic)
        Right result -> pure result
    let previousType = Map.lookup fieldName (contextTypes context)
        previousValue = Map.lookup fieldName (contextValues context)
    declarations <- case parseProgram source of
        Left parseError -> fail (show parseError)
        Right parsed -> pure parsed
    case declarations of
        [RecordDeclaration name parameters universe fields constructor _] ->
            case checkRecordDeclaration context Explicit name parameters universe fields constructor of
                Left diagnostic -> fail (show diagnostic)
                Right updatedContext -> do
                    assertCondition (Map.lookup fieldName (contextTypes updatedContext) == previousType) "record projection preserves the existing global type"
                    assertCondition (Map.lookup fieldName (contextValues updatedContext) == previousValue) "record projection preserves the existing global value"
        _ -> fail "the record field collision fixture parses as one declaration"

{- | verifies direct class checking resolves source parameter binders.
method signatures and stored class telescopes must share stable identities.
-}
verifyDirectClassIngress :: IO ()
verifyDirectClassIngress = do
    let source = "class DirectClass a where { item :: a -> a }"
    statements <- case parseProgram source of
        Left parseError -> fail (show parseError)
        Right parsed -> pure parsed
    (className, superclasses, parameters, fields) <- case statements of
        [ClassDeclaration name supers params _ classFields _] -> pure (name, supers, params, classFields)
        _ -> fail "the direct class source parses as one declaration"
    updatedContext <- case checkClassDeclaration emptyContext className superclasses parameters fields of
        Left diagnostic -> fail (show diagnostic)
        Right result -> pure result
    case Map.lookup className (contextRecords updatedContext) of
        Just info -> case (recordParams info, recordFields info) of
            ([(_, resolvedParameter, _)], [RecordField _ (Pi Explicit _ (Variable domainParameter) (Variable resultParameter))]) -> do
                assertCondition (isJust (identifierLocalId resolvedParameter)) "the direct class parameter has a local identity"
                assertCondition (domainParameter == resolvedParameter) "the class method domain refers to its parameter"
                assertCondition (resultParameter == resolvedParameter) "the class method result refers to its parameter"
            _ -> fail "the direct class keeps its parameter telescope and method"
        Nothing -> fail "the direct class is present in the context"

{- | rejects a class method that would replace an existing global.
generated method functions share the class's immutable claim boundary.
-}
verifyDirectClassFieldClaim :: IO ()
verifyDirectClassFieldClaim = do
    let fieldName = Identifier "claimedMethod"
        source = "class ClaimedClass a where { claimedMethod :: a -> a }"
    (context, _, _) <- case checkStatements emptyContext [Definition False fieldName (Just (PrimType PTInt)) (Literal (LitInt 1))] of
        Left diagnostic -> fail (show diagnostic)
        Right result -> pure result
    declarations <- case parseProgram source of
        Left parseError -> fail (show parseError)
        Right parsed -> pure parsed
    case declarations of
        [ClassDeclaration name superclasses parameters _ fields _] ->
            case checkClassDeclaration context name superclasses parameters fields of
                Left diagnostic -> assertCondition (diagError diagnostic == CannotRedefineName fieldName) "class method rejects an existing global"
                Right _ -> fail "a class method must not replace an existing global"
        _ -> fail "the class method collision fixture parses as one declaration"

{- | verifies direct data checking resolves source parameter binders.
constructor types and stored data telescopes must share the parameter identity.
-}
verifyDirectDataIngress :: IO ()
verifyDirectDataIngress = do
    let source = "data DirectData (a :: Type) = MkDirectData a"
    statements <- case parseProgram source of
        Left parseError -> fail (show parseError)
        Right parsed -> pure parsed
    (dataName, parameters, universe, constructors) <- case statements of
        [DataDeclaration name params parsedUniverse parsedConstructors _] -> pure (name, params, parsedUniverse, parsedConstructors)
        _ -> fail "the direct data source parses as one declaration"
    updatedContext <- case checkDataDeclaration emptyContext dataName parameters universe constructors of
        Left diagnostic -> fail (show diagnostic)
        Right result -> pure result
    case Map.lookup dataName (contextData updatedContext) of
        Just info -> case dataParams info of
            [(_, resolvedParameter, _)] ->
                assertCondition (isJust (identifierLocalId resolvedParameter)) "the direct data parameter has a local identity"
            _ -> fail "the direct data keeps its parameter telescope"
        Nothing -> fail "the direct data is present in the context"

{- | rejects a data type that would replace an existing global.
the data checker claims the type and constructor names before elaboration.
-}
verifyDirectDataClaim :: IO ()
verifyDirectDataClaim = do
    let typeName = Identifier "claimedData"
        source = "data claimedData = MkClaimedData"
    (context, _, _) <- case checkStatements emptyContext [Definition False typeName (Just (PrimType PTInt)) (Literal (LitInt 1))] of
        Left diagnostic -> fail (show diagnostic)
        Right result -> pure result
    declarations <- case parseProgram source of
        Left parseError -> fail (show parseError)
        Right parsed -> pure parsed
    case declarations of
        [DataDeclaration name parameters universe constructors _] ->
            case checkDataDeclaration context name parameters universe constructors of
                Left diagnostic -> assertCondition (diagError diagnostic == CannotRedefineName typeName) "data checker rejects an existing global"
                Right _ -> fail "a data declaration must not replace an existing global"
        _ -> fail "the data collision fixture parses as one declaration"

{- | rejects replacing a global through the exported data elaborator.
the elaboration entry point must enforce the same claim boundary as its wrapper.
-}
verifyDirectDataElabClaim :: IO ()
verifyDirectDataElabClaim = do
    declarations <- case parseProgram "data elabImmutable = MkElabImmutable" of
        Left parseError -> fail (show parseError)
        Right parsed -> pure parsed
    case declarations of
        [declaration@(DataDeclaration name parameters universe constructors _)] -> do
            (context, _, _) <- case checkStatements emptyContext [declaration] of
                Left diagnostic -> fail (show diagnostic)
                Right result -> pure result
            case runElab context (checkMutualDataDeclarationsElab context [(name, parameters, universe, constructors)]) of
                Left diagnostic -> assertCondition (diagError diagnostic == CannotRedefineName name) "direct data elaborator rejects global replacement"
                Right _ -> fail "the direct data elaborator must not replace an existing global"
        _ -> fail "the direct data elaborator fixture parses as one declaration"

{- | verifies direct instance checking resolves method pattern binders.
the stored method closure must keep typed identities for its local arguments.
-}
verifyDirectInstanceIngress :: IO ()
verifyDirectInstanceIngress = do
    classStatements <- case parseProgram "class DirectInstanceClass a where { run :: a -> a }" of
        Left parseError -> fail (show parseError)
        Right parsed -> pure parsed
    classContext <- case classStatements of
        [ClassDeclaration className superclasses parameters _ fields _] ->
            case checkClassDeclaration emptyContext className superclasses parameters fields of
                Left diagnostic -> fail (show diagnostic)
                Right updatedContext -> pure updatedContext
        _ -> fail "the direct instance class source parses as one declaration"
    instanceStatements <- case parseProgram "instance DirectInstanceClass Int where { run value = value }" of
        Left parseError -> fail (show parseError)
        Right parsed -> pure parsed
    updatedContext <- case instanceStatements of
        [InstanceDeclaration className _ headType methods] ->
            case checkInstanceDeclaration classContext className headType methods of
                Left diagnostic -> fail (show diagnostic)
                Right result -> pure result
        _ -> fail "the direct instance source parses as one declaration"
    let instanceValue = Map.lookup (Identifier "instance_DirectInstanceClass_Int") (contextValues updatedContext)
    assertCondition (maybe False hasTypedLambdaBinder instanceValue) "the direct instance method binder has a local identity"

{- | resolves binders in the head type accepted by the direct instance checker.
the stored dictionary binder must have an identity rather than only a spelling.
-}
verifyDirectInstanceHeadBinderIdentity :: IO ()
verifyDirectInstanceHeadBinderIdentity = do
    classStatements <- case parseProgram "class DirectHeadClass a where { run :: a -> a }" of
        Left parseError -> fail (show parseError)
        Right parsed -> pure parsed
    classContext <- case classStatements of
        [ClassDeclaration className superclasses parameters _ fields _] ->
            case checkClassDeclaration emptyContext className superclasses parameters fields of
                Left diagnostic -> fail (show diagnostic)
                Right updatedContext -> pure updatedContext
        _ -> fail "the direct instance head fixture parses as one class"
    instanceStatements <- case parseProgram "instance DirectHeadClass Int where { run value = value }" of
        Left parseError -> fail (show parseError)
        Right parsed -> pure parsed
    case instanceStatements of
        [InstanceDeclaration className _ _ methods] -> do
            let headBinder = Identifier "dictionary"
                constraint = Application Explicit (Variable className) (PrimType PTInt)
                headType = Pi Instance headBinder constraint constraint
            updatedContext <- case checkInstanceDeclaration classContext className headType methods of
                Left diagnostic -> fail (show diagnostic)
                Right result -> pure result
            case Map.findWithDefault [] className (contextInstances updatedContext) of
                instanceName : _ ->
                    case (Map.lookup instanceName (contextTypes updatedContext), Map.lookup instanceName (contextValues updatedContext)) of
                        (Just (Pi Instance typeBinder _ _), Just (Lambda Instance valueBinder _ _)) -> do
                            assertCondition (isJust (identifierLocalId typeBinder)) "the direct instance type binder has a local identity"
                            assertCondition (typeBinder == valueBinder) "the direct instance type and value share the binder identity"
                        _ -> fail "the direct instance dictionary retains its instance constraint binder"
                [] -> fail "the direct instance checker records the generated instance"
        _ -> fail "the direct instance head fixture parses as one instance"

{- | detects whether an expression contains a lambda with a typed local binder.
applications and nested lambdas are searched recursively.
-}
hasTypedLambdaBinder :: Expression -> Bool
hasTypedLambdaBinder (Lambda _ binder _ body) = isJust (identifierLocalId binder) || hasTypedLambdaBinder body
hasTypedLambdaBinder (Application _ function argument) = hasTypedLambdaBinder function || hasTypedLambdaBinder argument
hasTypedLambdaBinder _ = False

{- | keeps a local variable named otherwise as a real guard.
only the global otherwise binding may make a guard unconditionally true.
-}
verifyShadowedOtherwiseGuard :: IO ()
verifyShadowedOtherwiseGuard = do
    let localOtherwise = localIdentifier (LocalId 990) (Identifier "otherwise")
        clause = Clause (Identifier "guarded") [PatWild] [GuardedRhs [BoolGuard (Variable localOtherwise)] (Literal (LitInt 1))] []
        compiled = compileClauses noKnownGuard Nothing [clause]
    assertCondition (Set.member localOtherwise (freeVariables compiled)) "the local otherwise remains referenced by the guard"

{- | rejects a second top-level definition after another declaration intervenes.
one declaration may have several clauses, but later groups cannot replace it.
-}
verifyTopLevelRebinding :: IO ()
verifyTopLevelRebinding = do
    statements <- case parseProgram "firstClaim = 1\notherClaim = 0\nfirstClaim = 2" of
        Left parseError -> fail (show parseError)
        Right parsed -> pure parsed
    case checkStatements emptyContext statements of
        Left diagnostic ->
            assertCondition
                (diagError diagnostic == CannotRedefineName (Identifier "firstClaim"))
                "a later ordinary definition reports an immutable-name conflict"
        Right _ -> fail "a later ordinary definition must not replace its earlier identity"

{- | rejects replacing a global through the direct definition checker.
direct declaration entry points must preserve the immutable claim boundary.
-}
verifyDirectDefinitionRebinding :: IO ()
verifyDirectDefinitionRebinding = do
    let name = Identifier "directImmutable"
    (context, _, _) <- case checkStatements emptyContext [Definition False name (Just (PrimType PTInt)) (Literal (LitInt 1))] of
        Left diagnostic -> fail (show diagnostic)
        Right result -> pure result
    case checkDefinition False context name (Just (PrimType PTInt)) (Literal (LitInt 2)) of
        Left diagnostic -> assertCondition (diagError diagnostic == CannotRedefineName name) "direct definition rejects global replacement"
        Right _ -> fail "the direct definition checker must not replace an existing global"

{- | rejects replacing a global through the direct mutual-definition checker.
mutual groups claim every member before checking any member.
-}
verifyDirectMutualRebinding :: IO ()
verifyDirectMutualRebinding = do
    let name = Identifier "mutualImmutable"
    (context, _, _) <- case checkStatements emptyContext [Definition False name (Just (PrimType PTInt)) (Literal (LitInt 1))] of
        Left diagnostic -> fail (show diagnostic)
        Right result -> pure result
    case checkMutualDefinitions context [(False, name, Just (PrimType PTInt), Left (Literal (LitInt 2)))] of
        Left diagnostic -> assertCondition (diagError diagnostic == CannotRedefineName name) "direct mutual checker rejects global replacement"
        Right _ -> fail "the direct mutual checker must not replace an existing global"

{- | rejects replacement through the exported mutual elaborator.
top-level identity claims must hold even when callers use the elaboration seam.
-}
verifyDirectMutualElabClaim :: IO ()
verifyDirectMutualElabClaim = do
    let name = Identifier "elabMutualImmutable"
        context = extendContextType name (PrimType PTInt) emptyContext
        operations = ElabOps synthesizeElab checkElab checkIsType
        item = (False, name, Just (PrimType PTInt), Left (Literal (LitInt 2)))
    case runElab context (checkMutualDefinitionsElab operations context [item]) of
        Left diagnostic -> assertCondition (diagError diagnostic == CannotRedefineName name) "direct mutual elaborator rejects global replacement"
        Right _ -> fail "the direct mutual elaborator must not replace an existing global"

{- | resolves source binders passed to the exported mutual elaborator.
the returned lambda binder and reference must carry the same local identity.
-}
verifyDirectMutualElabBinderIdentity :: IO ()
verifyDirectMutualElabBinderIdentity = do
    let name = Identifier "elabMutualLocal"
        binder = Identifier "x"
        declaredType = Pi Explicit binder (PrimType PTInt) (PrimType PTInt)
        body = Lambda Explicit binder Nothing (Variable binder)
        operations = ElabOps synthesizeElab checkElab checkIsType
        item = (False, name, Just declaredType, Left body)
    case runElab emptyContext (checkMutualDefinitionsElab operations emptyContext [item]) of
        Right (_, [(_, _, _, Lambda _ resolvedBinder _ (Variable reference))]) -> do
            assertCondition (isJust (identifierLocalId resolvedBinder)) "direct mutual elaborator resolves source binder"
            assertCondition (resolvedBinder == reference) "direct mutual elaborator resolves the binder reference"
        Left diagnostic -> fail (show diagnostic)
        Right _ -> fail "the direct mutual elaborator returns the resolved lambda"

{- | rejects replacing a global through the direct function checker.
function clauses use the same immutable claim boundary as definitions.
-}
verifyDirectFunctionRebinding :: IO ()
verifyDirectFunctionRebinding = do
    let name = Identifier "functionImmutable"
        clause = Clause name [] [GuardedRhs [] (Literal (LitInt 2))] []
    (context, _, _) <- case checkStatements emptyContext [Definition False name (Just (PrimType PTInt)) (Literal (LitInt 1))] of
        Left diagnostic -> fail (show diagnostic)
        Right result -> pure result
    case checkFunctionDefinition False context name (Just (PrimType PTInt)) [clause] of
        Left diagnostic -> assertCondition (diagError diagnostic == CannotRedefineName name) "direct function checker rejects global replacement"
        Right _ -> fail "the direct function checker must not replace an existing global"

{- | rejects replacing a global through the direct type-alias checker.
alias names remain claimed even when the alias has no parameters.
-}
verifyDirectTypeAliasRebinding :: IO ()
verifyDirectTypeAliasRebinding = do
    let name = Identifier "aliasImmutable"
    (context, _, _) <- case checkStatements emptyContext [Definition False name (Just (PrimType PTInt)) (Literal (LitInt 1))] of
        Left diagnostic -> fail (show diagnostic)
        Right result -> pure result
    case checkTypeAlias context name [] (PrimType PTInt) of
        Left diagnostic -> assertCondition (diagError diagnostic == CannotRedefineName name) "direct alias checker rejects global replacement"
        Right _ -> fail "the direct alias checker must not replace an existing global"

{- | verifies primitive signatures carry typed telescope binders.
generic result references must point to their typed declaration binder.
-}
verifyPrimitiveTypeBinders :: IO ()
verifyPrimitiveTypeBinders = do
    case primitiveOpType IntAdd of
        Pi Explicit firstBinder _ (Pi Explicit secondBinder _ _) -> do
            assertCondition (isJust (identifierLocalId firstBinder)) "the primitive first argument has a local identity"
            assertCondition (isJust (identifierLocalId secondBinder)) "the primitive second argument has a local identity"
            assertCondition (firstBinder /= secondBinder) "primitive argument binders have distinct identities"
        _ -> fail "the integer addition primitive keeps its binary function type"
    case primitiveOpType ArrayNew of
        Pi Implicit typeBinder _ (Pi Explicit _ _ (Pi Explicit _ (Variable elementType) _)) -> do
            assertCondition (isJust (identifierLocalId typeBinder)) "the primitive type parameter has a local identity"
            assertCondition (elementType == typeBinder) "the primitive element domain refers to its type parameter"
        _ -> fail "the array constructor primitive keeps its dependent function type"

{- | verifies core builtin signatures use typed local binders.
identity argument types must refer to the stable type parameter id.
-}
verifyCoreBuiltinTypeBinders :: IO ()
verifyCoreBuiltinTypeBinders = do
    (_, inferredType, goals) <- case synthesize emptyContext Identity of
        Left diagnostic -> fail (show diagnostic)
        Right result -> pure result
    assertCondition (null goals) "the identity builtin has no goals"
    case inferredType of
        Pi Explicit typeBinder _ (Pi Explicit leftBinder (Variable leftType) (Pi Explicit rightBinder (Variable rightType) _)) -> do
            assertCondition (isJust (identifierLocalId typeBinder)) "the identity type parameter has a local identity"
            assertCondition (leftType == typeBinder) "the identity left argument refers to its type parameter"
            assertCondition (rightType == typeBinder) "the identity right argument refers to its type parameter"
            assertCondition (isJust (identifierLocalId leftBinder) && isJust (identifierLocalId rightBinder)) "identity arguments are typed binders"
        _ -> fail "the identity builtin keeps its dependent signature"

{- | confirms compiler consumers share elaboration's resolved signatures.
the shared identity signature must equal the type returned by synthesis.
-}
verifySharedBuiltinSignature :: IO ()
verifySharedBuiltinSignature = do
    (_, inferredType, _) <- case synthesize emptyContext Identity of
        Left diagnostic -> fail (show diagnostic)
        Right result -> pure result
    assertCondition (builtinTypeSignature Identity == Just inferredType) "compiler and elaborator share the identity signature"

{- | checks the exposed checking API resolves nested dependent binders.
the checked body must retain distinct ids despite repeated source spellings.
-}
verifyDirectCheckIngress :: IO ()
verifyDirectCheckIngress = do
    let binderName = Identifier "x"
        source =
            Lambda Explicit binderName (Just (PrimType PTInt)) $
                Lambda Explicit binderName (Just (PrimType PTInt)) (Variable binderName)
        expectedBinderType =
            Pi
                Explicit
                binderName
                (PrimType PTInt)
                (Pi Explicit binderName (PrimType PTInt) (PrimType PTInt))
    (checked, goals) <- case check emptyContext source expectedBinderType of
        Left diagnostic -> fail (show diagnostic)
        Right result -> pure result
    assertCondition (null goals) "direct checking leaves no goals"
    case checked of
        Lambda _ outerBinder _ (Lambda _ innerBinder _ (Variable bodyReference)) -> do
            assertCondition (isJust (identifierLocalId outerBinder)) "direct checking resolves its outer binder"
            assertCondition (isJust (identifierLocalId innerBinder)) "direct checking resolves its inner binder"
            assertCondition (outerBinder /= innerBinder) "direct checking distinguishes shadowed binders"
            assertCondition (innerBinder == bodyReference) "direct checking keeps the nearest body reference"
        _ -> fail "direct checking keeps the nested lambda shape"

{- | checks a source reference against an existing resolved context local.
the local telescope supplies identity while retaining the source spelling.
-}
verifyContextLocalIngress :: IO ()
verifyContextLocalIngress = do
    let localName = localIdentifier (LocalId 42) (Identifier "x")
        context = extendContextType localName (PrimType PTInt) emptyContext
    case synthesize context (Variable (Identifier "x")) of
        Left diagnostic -> fail (show diagnostic)
        Right (Variable resolvedName, PrimType PTInt, goals) -> do
            assertCondition (resolvedName == localName) "source lookup selects the context local id"
            assertCondition (unIdentifier resolvedName == "x") "context lookup preserves the display spelling"
            assertCondition (null goals) "context-local synthesis leaves no goals"
        Right _ -> fail "context-local synthesis preserves the variable and type"

{- | retains same-spelled local values under distinct typed environment keys.
lookup by either local id must return its own value after both entries coexist.
-}
verifyEnvironmentIdentity :: IO ()
verifyEnvironmentIdentity = do
    let outerName = localIdentifier (LocalId 2) (Identifier "x")
        innerName = localIdentifier (LocalId 3) (Identifier "x")
        environment =
            insertVar
                innerName
                (VLit (LitInt 31))
                (insertVar outerName (VLit (LitInt 17)) emptyEnvironment)
        displayNames = environmentNames environment
    assertCondition (Set.size displayNames == 2) "same-spelled local bindings have separate environment keys"
    assertCondition (evaluate environment (Variable outerName) == VLit (LitInt 17)) "outer local lookup uses its typed key"
    assertCondition (evaluate environment (Variable innerName) == VLit (LitInt 31)) "inner local lookup uses its typed key"

{- | checks that a local identity is not mistaken for a list constructor.
built-in recognition applies only to unresolved global source identifiers.
-}
verifyConstructorNameShadow :: IO ()
verifyConstructorNameShadow = do
    let source = Lambda Explicit (Identifier ":") (Just (PrimType PTInt)) (Variable (Identifier ":"))
    (elaborated, _, _) <- case synthesize emptyContext source of
        Left diagnostic -> fail (show diagnostic)
        Right result -> pure result
    let applied = Application Explicit elaborated (Literal (LitInt 7))
    assertCondition (evaluate emptyEnvironment applied == VLit (LitInt 7)) "local identities bypass constructor-name shortcuts"

-- | fails with a focused message when one identity invariant is not met.
assertCondition :: Bool -> String -> IO ()
assertCondition condition message =
    if condition then pure () else fail message
