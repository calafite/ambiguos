{-# LANGUAGE OverloadedStrings #-}

{-
author: Walter Linhares
created: 2026-11-29
modified: 2026-12-26
-}

module TypeChecker.Declarations.Definition (
    synthesize,
    check,
    checkDefinition,
    checkFunctionDefinition,
    checkMutualDefinitions,
    checkTypeAlias,
    generalizeType,
    freeTypeVariables,
    elaborateDeclaredType,
    finishElaboration,
    finishElaborationStrict,
) where

import AST
import Control.Monad (unless, void, when)
import Control.Monad.State.Strict (gets, modify)
import qualified Data.List as List
import qualified Data.Set as Set
import PatternMatch (compileClauses)
import Pretty (prettyIdentifier)
import SourceResolution (expressionIdentifiers, resolveExpressionIn, resolveExpressionPairIn, resolveStatement, resolveStatements)
import TypeChecker.Elaboration (checkElab, checkIsType, synthesizeElab)
import TypeChecker.Meta (collectUnsolvedGoals, freshMeta, generalizeInference, generalizeRecursiveInference, nameSignatureParameters, zonk)
import TypeChecker.Mutual (
    DefinitionItem,
    ElabOps (..),
    checkMutualDefinitionsElab,
    checkPartialWitness,
    elaborateDeclaredTypeWith,
    elaborateSignatureWith,
    finishElaborationStrictWith,
    finishElaborationWith,
    freeTypeVariables,
    generalizeType,
    settledPartialWitness,
 )
import TypeChecker.PatternCheck (hasNumericClausePatterns, inferClauseType, normalizeClausePatterns)
import TypeChecker.Termination (checkTerminationElab)
import TypeChecker.Types (
    Context (..),
    Elab,
    ElabState (..),
    Goal,
    TypeDiagnostic,
    TypeError (..),
    claimGlobalNames,
    definedAsTrue,
    extendContextDefinition,
    extendContextPartialDefinition,
    extendContextType,
    localTrace,
    mergeRunFacts,
    plainDiagnostic,
    recordPartialWitness,
    requireScoped,
    reserveNumbers,
    runElab,
 )
import TypeChecker.Unify (unify)
import TypeChecker.Universe (freshUnivVar, solveUnivConstraints)

-- | provides expression operations to shared declaration elaboration.
elabOps :: ElabOps
elabOps = ElabOps synthesizeElab checkElab checkIsType

{- | checks mutually recursive definitions in one elaboration session.
each member shares pending constraints and the evolving context.
-}
checkMutualDefinitions ::
    Context ->
    [DefinitionItem] ->
    Either TypeDiagnostic (Context, [Identifier], [Goal])
checkMutualDefinitions context sourceItems = do
    _ <- claimGlobalNames [name | (_, name, _, _) <- sourceItems] context
    items <- resolveDefinitionItems sourceItems
    runElab context $ do
        (updatedContext, defs) <- checkMutualDefinitionsElab elabOps context items
        goals <- collectUnsolvedGoals
        solveUnivConstraints
        pure (updatedContext, [name | (_, name, _, _) <- defs], goals)

-- | resolves all members of a mutual group with one shared local id supply.
resolveDefinitionItems :: [DefinitionItem] -> Either TypeDiagnostic [DefinitionItem]
resolveDefinitionItems items =
    case traverse statementDefinitionItem (resolveStatements (map definitionItemStatement items)) of
        Just resolvedItems -> Right resolvedItems
        Nothing -> Left (plainDiagnostic (CannotSynthesizeType (Variable (firstDefinitionName items))))

-- | converts one mutual-definition input to the shared source resolver format.
definitionItemStatement :: DefinitionItem -> Statement
definitionItemStatement (partial, name, maybeType, Left body) =
    Definition partial name maybeType body
definitionItemStatement (partial, name, maybeType, Right clauses) =
    FunctionDefinition partial name maybeType clauses

-- | restores a resolved mutual member to the checker input representation.
statementDefinitionItem :: Statement -> Maybe DefinitionItem
statementDefinitionItem (Definition partial name maybeType body) =
    Just (partial, name, maybeType, Left body)
statementDefinitionItem (FunctionDefinition partial name maybeType clauses) =
    Just (partial, name, maybeType, Right clauses)
statementDefinitionItem _ = Nothing

-- | selects a source name for an impossible resolver-shape diagnostic.
firstDefinitionName :: [DefinitionItem] -> Identifier
firstDefinitionName [] = Identifier "definition"
firstDefinitionName ((_, name, _, _) : _) = name

{- | synthesizes a source expression after resolving its local binders.
free names are translated only against the current local telescope.
-}
synthesize :: Context -> Expression -> Either TypeDiagnostic (Expression, Expression, [Goal])
synthesize context rawExpr =
    runElab
        context
        ( do
            reserveNumbers (contextLocals context)
            let sourceExpression = resolveExpressionIn (contextLocals context) rawExpr
            (elabExpr, rawType) <- synthesizeElab context sourceExpression
            finishElaboration
            zonkedType <- zonk rawType
            zonkedExpr <- zonk elabExpr
            (finalExpr, finalType) <- generalizeInference context zonkedExpr zonkedType
            solveUnivConstraints
            finalExpression <- zonk finalExpr
            resolvedType <- zonk finalType
            mapM_ (requireScoped context) [finalExpression, resolvedType]
            goals <- collectUnsolvedGoals
            pure (finalExpression, resolvedType, goals)
        )

{- | checks a source term against a source type at one identity boundary.
the expected type and term share an allocator but have separate scopes.
-}
check :: Context -> Expression -> Expression -> Either TypeDiagnostic (Expression, [Goal])
check context rawExpr expType =
    let (resolvedExpected, resolvedExpr) =
            resolveExpressionPairIn (contextLocals context) expType rawExpr
     in runElab
            context
            ( do
                reserveNumbers (contextLocals context)
                (elabExpected, _) <- synthesizeElab context resolvedExpected
                zonkedExpected <- zonk elabExpected
                elabExpr <- checkElab context resolvedExpr zonkedExpected
                finishElaborationStrict
                solveUnivConstraints
                zonkedExpr <- zonk elabExpr
                requireScoped context zonkedExpr
                goals <- collectUnsolvedGoals
                pure (zonkedExpr, goals)
            )

{- | claims and checks one definition, preserving its name as a global.
local binders in its type and body receive typed identities before elaboration.
-}
checkDefinition ::
    Bool ->
    Context ->
    Identifier ->
    Maybe Expression ->
    Expression ->
    Either TypeDiagnostic (Context, Expression, [Goal])
checkDefinition isPartial context name maybeDeclaredType bodyTerm = do
    _ <- claimGlobalNames [name] context
    case maybeDeclaredType of
        Nothing ->
            let resolvedBody = resolveExpressionIn (contextLocals context) bodyTerm
             in checkDefinitionWith isPartial context name Nothing Nothing resolvedBody (\_ _ -> pure resolvedBody)
        Just declaredType ->
            let (resolvedType, resolvedBody) =
                    resolveExpressionPairIn (contextLocals context) declaredType bodyTerm
             in checkDefinitionWith isPartial context name (Just resolvedType) Nothing resolvedBody (\_ _ -> pure resolvedBody)

{- | checks a definition body and updates its context.
recursive references use the declared type while values remain unevaluated. typed clause bodies are built from
normalized patterns; unannotated clauses first infer their function type, then are normalized and checked against it.
-}
checkDefinitionWith ::
    Bool ->
    Context ->
    Identifier ->
    Maybe Expression ->
    Maybe [Clause] ->
    Expression ->
    (Context -> Maybe Expression -> Elab Expression) ->
    Either TypeDiagnostic (Context, Expression, [Goal])
checkDefinitionWith isPartial context name maybeDeclaredType maybeClauses reserveBody bodyFor =
    let traceMsg = "while checking definition '" <> prettyIdentifier name <> "'"
     in runElab
            context
            ( localTrace traceMsg $
                do
                    reserveNumbers (concatMap expressionIdentifiers (reserveBody : maybe [] pure maybeDeclaredType))
                    (zonkedBody, finalType) <-
                        case maybeDeclaredType of
                            Just declaredType -> do
                                elabDeclType <- elaborateSignatureWith elabOps context (resolveExpressionIn (contextLocals context) declaredType)
                                -- the name stays neutral during checking so recursive references cannot diverge.
                                let recursiveContext =
                                        (extendContextType name elabDeclType context)
                                            { contextActiveDefinitions = Set.insert name (contextActiveDefinitions context)
                                            }
                                elabBodyTerm <- bodyFor recursiveContext (Just elabDeclType)
                                elabBody <- checkElab recursiveContext (nameSignatureParameters recursiveContext elabDeclType elabBodyTerm) elabDeclType
                                finishElaborationStrict
                                zonkedBodyTerm <- zonk elabBody
                                zonkedFinalType <- zonk elabDeclType
                                unless isPartial (checkTerminationElab context name zonkedFinalType zonkedBodyTerm)
                                pure (zonkedBodyTerm, zonkedFinalType)
                            Nothing -> do
                                -- unannotated definitions may be polymorphic above the usual type universe.
                                inferredUniverse <- freshUnivVar
                                inferredType <- freshMeta context (Universe (UVar inferredUniverse))
                                let recursiveContext =
                                        (extendContextType name inferredType context)
                                            { contextActiveDefinitions = Set.insert name (contextActiveDefinitions context)
                                            }
                                elabBody <- case maybeClauses of
                                    Just clauses
                                        | hasNumericClausePatterns clauses -> do
                                            functionType <- inferClauseType recursiveContext clauses
                                            unify recursiveContext inferredType functionType
                                            runFactsBefore <- gets elabRunFacts
                                            normalized <- normalizeClausePatterns synthesizeElab recursiveContext functionType clauses
                                            modify (\state -> state{elabRunFacts = runFactsBefore})
                                            zonkedFunctionType <- zonk functionType
                                            let normalizedBody = compileClauses (definedAsTrue context) (Just zonkedFunctionType) normalized
                                            checkElab recursiveContext (nameSignatureParameters recursiveContext zonkedFunctionType normalizedBody) zonkedFunctionType
                                    Just _ -> do
                                        bodyTerm <- bodyFor recursiveContext Nothing
                                        (elaboratedBody, rawType) <- synthesizeElab recursiveContext bodyTerm
                                        unify recursiveContext inferredType rawType
                                        pure elaboratedBody
                                    Nothing -> do
                                        bodyTerm <- bodyFor recursiveContext Nothing
                                        (elaboratedBody, rawType) <- synthesizeElab recursiveContext bodyTerm
                                        unify recursiveContext inferredType rawType
                                        pure elaboratedBody
                                finishElaboration
                                zonkedType <- zonk inferredType
                                zonkedBodyTerm <- zonk elabBody
                                zonkedFinalType <- zonk zonkedType
                                unless isPartial (checkTerminationElab context name zonkedFinalType zonkedBodyTerm)
                                when isPartial $
                                    void (checkPartialWitness elabOps context name zonkedFinalType)
                                pure (zonkedBodyTerm, zonkedFinalType)
                    (finalBody, generalizedType) <-
                        if maybeDeclaredType == Nothing
                            then generalizeRecursiveInference context name zonkedBody finalType
                            else pure (zonkedBody, finalType)
                    solveUnivConstraints
                    resolvedBody <- zonk finalBody
                    resolvedType <- zonk generalizedType
                    witnessedContext <-
                        if isPartial
                            then do
                                witness <- settledPartialWitness elabOps context name resolvedType
                                pure (recordPartialWitness name witness context)
                            else pure context
                    rawFacts <- gets elabRunFacts
                    zonkedFacts <- traverse (\(factName, factExpr, steps) -> (,,) factName <$> zonk factExpr <*> pure steps) rawFacts
                    goals <- collectUnsolvedGoals
                    let baseUpdatedContext =
                            if isPartial
                                then extendContextPartialDefinition name resolvedType resolvedBody witnessedContext
                                else extendContextDefinition name resolvedType resolvedBody witnessedContext
                        updatedContext = mergeRunFacts zonkedFacts baseUpdatedContext
                    pure (updatedContext, resolvedType, goals)
            )

{- | checks clauses against one declaration type and rejects arity mismatches.
clauses share recursive context while each elaboration result keeps goals.
-}
checkFunctionDefinition :: Bool -> Context -> Identifier -> Maybe Expression -> [Clause] -> Either TypeDiagnostic (Context, Expression, [Goal])
checkFunctionDefinition isPartial context name maybeDeclaredType clauses = do
    _ <- claimGlobalNames [name] context
    case resolveStatement (FunctionDefinition isPartial name maybeDeclaredType clauses) of
        FunctionDefinition _ resolvedName resolvedType resolvedClauses ->
            checkFunctionDefinitionResolved isPartial context resolvedName resolvedType resolvedClauses
        _ -> Left (plainDiagnostic (CannotSynthesizeType (Variable name)))

{- | checks already resolved clauses against one declaration type.
each clause retains its pattern ids through compilation and checking.
-}
checkFunctionDefinitionResolved :: Bool -> Context -> Identifier -> Maybe Expression -> [Clause] -> Either TypeDiagnostic (Context, Expression, [Goal])
checkFunctionDefinitionResolved isPartial context name maybeDeclaredType clauses =
    case clauses of
        [] -> Left (plainDiagnostic (CannotSynthesizeType (Variable name)))
        firstClause : _
            | Just clause <- List.find ((/= length (clausePats firstClause)) . length . clausePats) clauses ->
                Left (plainDiagnostic (ArityMismatch name (length (clausePats firstClause)) (length (clausePats clause))))
            | otherwise ->
                let reserveBody =
                        Case
                            (Tuple [])
                            Nothing
                            [CaseBranch (PatTuple (clausePats clause)) (clauseRhss clause) (clauseWhere clause) | clause <- clauses]
                    bodyFor recursiveContext declared = do
                        normalized <- case declared of
                            Just functionType -> do
                                runFactsBefore <- gets elabRunFacts
                                checked <- normalizeClausePatterns synthesizeElab recursiveContext functionType clauses
                                modify (\state -> state{elabRunFacts = runFactsBefore})
                                pure checked
                            Nothing -> pure clauses
                        pure (compileClauses (definedAsTrue context) declared normalized)
                 in checkDefinitionWith isPartial context name maybeDeclaredType (Just clauses) reserveBody bodyFor

{- | elaborates a declared type using the context's local telescope.
source references are resolved before universe and meta constraints are created.
-}
elaborateDeclaredType :: Context -> Expression -> Elab Expression
elaborateDeclaredType context expression =
    elaborateDeclaredTypeWith elabOps context (resolveExpressionIn (contextLocals context) expression)

{- | elaborates a type alias under its parameter telescope.
the resulting value and kind retain each parameter's local identity.
-}
checkTypeAlias :: Context -> Identifier -> [(Visibility, Identifier, Expression)] -> Expression -> Either TypeDiagnostic Context
checkTypeAlias context name params body = do
    _ <- claimGlobalNames [name] context
    case resolveStatement (TypeAlias name params body) of
        TypeAlias resolvedName resolvedParams resolvedBody ->
            checkTypeAliasResolved context resolvedName resolvedParams resolvedBody
        _ -> Left (plainDiagnostic (CannotSynthesizeType (Variable name)))

{- | elaborates an alias whose parameters and body already have local ids.
dependent parameter types are checked in order under the accumulated context.
-}
checkTypeAliasResolved :: Context -> Identifier -> [(Visibility, Identifier, Expression)] -> Expression -> Either TypeDiagnostic Context
checkTypeAliasResolved context name params body =
    runElab
        context
        ( localTrace ("while checking type alias '" <> prettyIdentifier name <> "'") $ do
            (elabParams, paramContext) <- elaborateParameters context params
            (elabBody, bodyKind) <- checkIsType paramContext body
            finishElaborationStrict
            solveUnivConstraints
            zonkedBody <- zonk elabBody
            zonkedKind <- zonk bodyKind
            elabParams' <- traverse (\(vis, p, ty) -> (,,) vis p <$> zonk ty) elabParams
            let aliasValue = foldr (\(vis, parameter, parameterType) inner -> Lambda vis parameter (Just parameterType) inner) zonkedBody elabParams'
                aliasKind = foldr (\(vis, parameter, parameterType) codomain -> Pi vis parameter parameterType codomain) zonkedKind elabParams'
            pure (extendContextDefinition name aliasKind aliasValue context)
        )
  where
    -- \| checks each parameter type before extending the dependent context.
    elaborateParameters current [] = pure ([], current)
    elaborateParameters current ((vis, parameter, parameterType) : rest) = do
        (elabType, _) <- checkIsType current parameterType
        (elabRest, finalContext) <- elaborateParameters (extendContextType parameter elabType current) rest
        pure ((vis, parameter, elabType) : elabRest, finalContext)

{- | finishes ordinary elaboration by solving deferred constraints.
returns failures from unresolved instances or invalid universe constraints.
-}
finishElaboration :: Elab ()
finishElaboration = finishElaborationWith elabOps

{- | finishes strict checking without allowing unresolved goals.
returns failures when constraints or goals remain unsolved.
-}
finishElaborationStrict :: Elab ()
finishElaborationStrict = finishElaborationStrictWith elabOps
