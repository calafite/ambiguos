{-# LANGUAGE OverloadedStrings #-}

module TypeChecker.Declarations.Definition
    ( synthesize
    , check
    , checkDefinition
    , checkFunctionDefinition
    , checkMutualDefinitions
    , checkTypeAlias
    , generalizeType
    , freeTypeVariables
    , elaborateDeclaredType
    , finishElaboration
    , finishElaborationStrict
    ) where

import AST
import Control.Monad (unless, void, when)
import Control.Monad.State.Strict (gets)
import qualified Data.List as List
import qualified Data.Set as Set
import PatternMatch (compileClauses)
import Pretty (prettyIdentifier)
import TypeChecker.Elaboration (checkElab, checkIsType, synthesizeElab)
import TypeChecker.Meta (collectUnsolvedGoals, freshMeta, generalizeInference, generalizeRecursiveInference, zonk)
import TypeChecker.Mutual
    ( DefinitionItem
    , ElabOps (..)
    , checkMutualDefinitionsElab
    , checkPartialWitness
    , elaborateDeclaredTypeWith
    , finishElaborationStrictWith
    , finishElaborationWith
    , freeTypeVariables
    , generalizeType
    )
import TypeChecker.Termination (checkTerminationElab)
import TypeChecker.Types
    ( Context (..)
    , Goal
    , Elab
    , ElabState (..)
    , TypeDiagnostic
    , TypeError (..)
    , extendContextDefinition
    , extendContextPartialDefinition
    , extendContextType
    , localTrace
    , mergeRunFacts
    , plainDiagnostic
    , recordPartialWitness
    , runElab
    )
import TypeChecker.Universe (extractUniverseLevel, freshUnivVar, solveUnivConstraints)
import TypeChecker.Unify (requireNoPendingInstances, solvePendingInstances, unify)

elabOps :: ElabOps
elabOps = ElabOps synthesizeElab checkElab checkIsType

checkMutualDefinitions ::
    Context ->
    [DefinitionItem] ->
    Either TypeDiagnostic (Context, [Identifier], [Goal])
checkMutualDefinitions context items =
    runElab $ do
        (updatedContext, defs) <- checkMutualDefinitionsElab elabOps True context items
        goals <- collectUnsolvedGoals
        solveUnivConstraints
        pure (updatedContext, [name | (_, name, _, _) <- defs], goals)

synthesize :: Context -> Expression -> Either TypeDiagnostic (Expression, Expression, [Goal])
synthesize context rawExpr =
    runElab ( do
            (elabExpr, rawType) <- synthesizeElab context rawExpr
            finishElaboration
            zonkedType <- zonk rawType
            zonkedExpr <- zonk elabExpr
            (finalExpr, finalType) <- generalizeInference context zonkedExpr zonkedType
            solveUnivConstraints
            resolvedExpr <- zonk finalExpr
            resolvedType <- zonk finalType
            goals <- collectUnsolvedGoals
            pure (resolvedExpr, resolvedType, goals)
        )

check :: Context -> Expression -> Expression -> Either TypeDiagnostic (Expression, [Goal])
check context rawExpr expType =
    runElab ( do
            (elabExpected, _) <- synthesizeElab context expType
            zonkedExpected <- zonk elabExpected
            elabExpr <- checkElab context rawExpr zonkedExpected
            finishElaborationStrict
            solveUnivConstraints
            zonkedExpr <- zonk elabExpr
            goals <- collectUnsolvedGoals
            pure (zonkedExpr, goals)
        )

checkDefinition ::
    Bool ->
    Context ->
    Identifier ->
    Maybe Expression ->
    Expression ->
    Either TypeDiagnostic (Context, Expression, [Goal])
checkDefinition isPartial context name maybeDeclaredType bodyTerm =
    checkDefinitionWith True isPartial context name maybeDeclaredType bodyTerm

checkDefinitionWith ::
    Bool ->
    Bool ->
    Context ->
    Identifier ->
    Maybe Expression ->
    Expression ->
    Either TypeDiagnostic (Context, Expression, [Goal])
checkDefinitionWith generalizeDecl isPartial context name maybeDeclaredType bodyTerm =
    let traceMsg = "while checking definition '" <> prettyIdentifier name <> "'"
     in runElab ( localTrace traceMsg $
                do
                    (zonkedBody, finalType) <-
                        case maybeDeclaredType of
                            Just declaredType -> do
                                elabDeclType <-
                                    if generalizeDecl
                                        then elaborateDeclaredType context declaredType
                                        else do
                                            (elabTy, typeUniverse) <- checkIsType context declaredType
                                            _ <- extractUniverseLevel context typeUniverse
                                            zonk elabTy
                                -- The name is in scope for its own body (so it can
                                -- refer to itself recursively), but only in
                                -- contextTypes, not contextValues, so it stays
                                -- neutral during typechecking and cannot diverge
                                -- the elaboration.
                                let recursiveContext =
                                        (extendContextType name elabDeclType context)
                                            {contextActiveDefinitions = Set.insert name (contextActiveDefinitions context)}
                                elabBody <- checkElab recursiveContext bodyTerm elabDeclType
                                finishElaborationStrict
                                zonkedBodyTerm <- zonk elabBody
                                unless isPartial (checkTerminationElab name zonkedBodyTerm)
                                zonkedFinalType <- zonk elabDeclType
                                pure (zonkedBodyTerm, zonkedFinalType)
                            Nothing -> do
                                -- An unannotated definition may be a
                                -- type-polymorphic function, whose type lives
                                -- above Type: its universe floats.
                                inferredUniverse <- freshUnivVar
                                inferredType <- freshMeta context (Universe (UVar inferredUniverse))
                                let recursiveContext =
                                        (extendContextType name inferredType context)
                                            {contextActiveDefinitions = Set.insert name (contextActiveDefinitions context)}
                                (elabBody, rawType) <- synthesizeElab recursiveContext bodyTerm
                                unify recursiveContext inferredType rawType
                                finishElaboration
                                zonkedType <- zonk rawType
                                zonkedBodyTerm <- zonk elabBody
                                unless isPartial (checkTerminationElab name zonkedBodyTerm)
                                zonkedFinalType <- zonk zonkedType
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
                                rawWitness <- checkPartialWitness elabOps context name resolvedType
                                solvePendingInstances
                                requireNoPendingInstances
                                finalWitness <- zonk rawWitness
                                pure (recordPartialWitness name finalWitness context)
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

checkFunctionDefinition :: Bool -> Context -> Identifier -> Maybe Expression -> [Clause] -> Either TypeDiagnostic (Context, Expression, [Goal])
checkFunctionDefinition isPartial context name maybeDeclaredType clauses =
    case clauses of
        [] -> Left (plainDiagnostic (CannotSynthesizeType (Variable name)))
        firstClause : _
            | Just clause <- List.find ((/= length (clausePats firstClause)) . length . clausePats) clauses ->
                Left (plainDiagnostic (ArityMismatch name (length (clausePats firstClause)) (length (clausePats clause))))
            | otherwise -> do
                elabDeclared <- traverse (runElab . (\ty -> elaborateDeclaredType context ty >>= \e -> solveUnivConstraints >> zonk e)) maybeDeclaredType
                checkDefinitionWith False isPartial context name elabDeclared (compileClauses elabDeclared clauses)

elaborateDeclaredType :: Context -> Expression -> Elab Expression
elaborateDeclaredType = elaborateDeclaredTypeWith elabOps

-- | A type alias is an ordinary definition: its body is elaborated under its
-- parameters and its kind is the type the body actually has.
checkTypeAlias :: Context -> Identifier -> [(Visibility, Identifier, Expression)] -> Expression -> Either TypeDiagnostic Context
checkTypeAlias context name params body =
    runElab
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
    elaborateParameters current [] = pure ([], current)
    elaborateParameters current ((vis, parameter, parameterType) : rest) = do
        (elabType, _) <- checkIsType current parameterType
        (elabRest, finalContext) <- elaborateParameters (extendContextType parameter elabType current) rest
        pure ((vis, parameter, elabType) : elabRest, finalContext)

-- | Work that must happen once a term is fully elaborated: outstanding
-- instance constraints are resolved and inferred types are checked to fit the
-- universes they were inferred at.
finishElaboration :: Elab ()
finishElaboration = finishElaborationWith elabOps

finishElaborationStrict :: Elab ()
finishElaborationStrict = finishElaborationStrictWith elabOps
