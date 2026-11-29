{-# LANGUAGE OverloadedStrings #-}

module TypeChecker.Declarations.Definition
    ( synthesize
    , check
    , checkDefinition
    , checkFunctionDefinition
    , checkTypeAlias
    , generalizeType
    , freeTypeVariables
    , elaborateDeclaredType
    , finishElaboration
    , finishElaborationStrict
    ) where

import AST
import Control.Monad (forM_, unless, when)
import Control.Monad.State.Strict (get, gets, put)
import qualified Data.List as List
import qualified Data.Map.Strict as Map
import Data.Char (isLower)
import qualified Data.Text as Text
import PatternMatch (compileClauses)
import Pretty (prettyExpression, prettyIdentifier)
import TypeChecker.Elaboration (checkElab, checkIsType, synthesizeElab)
import TypeChecker.Meta (collectUnsolvedGoals, freshMeta, generalizeInference, solvePattern, zonk)
import TypeChecker.Termination (checkTerminationElab)
import TypeChecker.Types
    ( Context (..)
    , Goal
    , Elab
    , ElabState (..)
    , MetaInfo (..)
    , TypeDiagnostic (..)
    , TypeError (..)
    , catchElab
    , extendContextDefinition
    , extendContextPartialDefinition
    , extendContextType
    , localTrace
    , runElab
    , throwError
    , weakHeadNormalType
    )
import TypeChecker.Universe (extractUniverseLevel, solveUnivConstraints, universeLevelToInt)
import TypeChecker.Unify (requireNoPendingInstances, solvePendingInstances, unify)

synthesize :: Context -> Expression -> Either TypeDiagnostic (Expression, Expression, [Goal])
synthesize context rawExpr =
    runElab ( do
            (elabExpr, rawType) <- synthesizeElab context rawExpr
            finishElaboration
            zonkedType <- zonk rawType
            zonkedExpr <- zonk elabExpr
            (finalExpr, finalType) <- generalizeInference context zonkedExpr zonkedType
            goals <- collectUnsolvedGoals
            solveUnivConstraints
            pure (finalExpr, finalType, goals)
        )

check :: Context -> Expression -> Expression -> Either TypeDiagnostic (Expression, [Goal])
check context rawExpr expType =
    runElab ( do
            (elabExpected, _) <- synthesizeElab context expType
            zonkedExpected <- zonk elabExpected
            elabExpr <- checkElab context rawExpr zonkedExpected
            finishElaborationStrict
            zonkedExpr <- zonk elabExpr
            goals <- collectUnsolvedGoals
            solveUnivConstraints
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
                                let recursiveContext = extendContextType name elabDeclType context
                                elabBody <- checkElab recursiveContext bodyTerm elabDeclType
                                finishElaborationStrict
                                zonkedBodyTerm <- zonk elabBody
                                unless isPartial (checkTerminationElab name zonkedBodyTerm)
                                zonkedFinalType <- zonk elabDeclType
                                pure (zonkedBodyTerm, zonkedFinalType)
                            Nothing -> do
                                inferredType <- freshMeta context (Universe (UFixed (-1)))
                                let recursiveContext = extendContextType name inferredType context
                                (elabBody, rawType) <- synthesizeElab recursiveContext bodyTerm
                                unify recursiveContext inferredType rawType
                                finishElaboration
                                zonkedType <- zonk rawType
                                zonkedBodyTerm <- zonk elabBody
                                unless isPartial (checkTerminationElab name zonkedBodyTerm)
                                zonkedFinalType <- zonk zonkedType
                                pure (zonkedBodyTerm, zonkedFinalType)
                    (finalBody, generalizedType) <-
                        if maybeDeclaredType == Nothing
                            then generalizeInference context zonkedBody finalType
                            else pure (zonkedBody, finalType)
                    goals <- collectUnsolvedGoals
                    solveUnivConstraints
                    let updatedContext =
                            if isPartial
                                then extendContextPartialDefinition name generalizedType finalBody context
                                else extendContextDefinition name generalizedType finalBody context
                    pure (updatedContext, generalizedType, goals)
            )

checkFunctionDefinition :: Bool -> Context -> Identifier -> Maybe Expression -> [Clause] -> Either TypeDiagnostic (Context, Expression, [Goal])
checkFunctionDefinition isPartial context name maybeDeclaredType clauses =
    case clauses of
        [] -> Left (TypeDiagnostic Nothing [] (CannotSynthesizeType (Variable name)))
        firstClause : _
            | Just clause <- List.find ((/= length (clausePats firstClause)) . length . clausePats) clauses ->
                Left (TypeDiagnostic Nothing [] (ArityMismatch name (length (clausePats firstClause)) (length (clausePats clause))))
            | otherwise -> do
                elabDeclared <- traverse (runElab . elaborateDeclaredType context) maybeDeclaredType
                checkDefinitionWith False isPartial context name elabDeclared (compileClauses elabDeclared clauses)

elaborateDeclaredType :: Context -> Expression -> Elab Expression
elaborateDeclaredType context declaredType = do
    let freeVars = freeTypeVariables context declaredType
    kindMetas <- mapM (\_ -> freshMeta context (Universe (UFixed 0))) freeVars
    let wrapped =
            foldr
                (\(ident, kMeta) body -> Pi Implicit ident kMeta body)
                declaredType
                (zip freeVars kindMetas)
    (elabType, typeUniverse) <- checkIsType context wrapped
    _ <- extractUniverseLevel context typeUniverse
    forM_ kindMetas $ \kMeta -> case kMeta of
        MetaVar mId -> do
            subst <- gets metaSubst
            when (Map.notMember mId subst) $
                solvePattern context mId [] (Universe (UFixed (-1)))
        _ -> pure ()
    zonk elabType

generalizeType :: Context -> Expression -> Expression
generalizeType context signature =
    foldr (\ident body -> Pi Implicit ident (Universe (UFixed (-1))) body)
        signature
        (freeTypeVariables context signature)

freeTypeVariables :: Context -> Expression -> [Identifier]
freeTypeVariables context expression =
    List.nub [ident | ident <- orderedFreeVars expression, isCandidate ident]
  where
    isCandidate ident@(Identifier name) =
        case Text.uncons name of
            Just (firstChar, _) -> isLower firstChar && Map.notMember ident (contextTypes context)
            Nothing -> False

    orderedFreeVars expr = case expr of
        Variable ident -> [ident]
        Pi _ parameter domain codomain ->
            orderedFreeVars domain ++ filter (/= parameter) (orderedFreeVars codomain)
        Application _ function argument -> orderedFreeVars function ++ orderedFreeVars argument
        Annotation term ty -> orderedFreeVars term ++ orderedFreeVars ty
        Tuple terms -> concatMap orderedFreeVars terms
        Located _ inner -> orderedFreeVars inner
        _ -> []

-- | A type alias is an ordinary definition: its body is elaborated under its
-- parameters and its kind is the type the body actually has.
checkTypeAlias :: Context -> Identifier -> [(Visibility, Identifier, Expression)] -> Expression -> Either TypeDiagnostic Context
checkTypeAlias context name params body =
    runElab
        ( localTrace ("while checking type alias '" <> prettyIdentifier name <> "'") $ do
            (elabParams, paramContext) <- elaborateParameters context params
            (elabBody, bodyKind) <- checkIsType paramContext body
            finishElaborationStrict
            zonkedBody <- zonk elabBody
            zonkedKind <- zonk bodyKind
            solveUnivConstraints
            let aliasValue = foldr (\(vis, parameter, parameterType) inner -> Lambda vis parameter (Just parameterType) inner) zonkedBody elabParams
                aliasKind = foldr (\(_, parameter, parameterType) codomain -> Pi Explicit parameter parameterType codomain) zonkedKind elabParams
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
finishElaboration = solvePendingInstances >> checkMetaUniverses

finishElaborationStrict :: Elab ()
finishElaborationStrict = solvePendingInstances >> requireNoPendingInstances >> checkMetaUniverses

-- | Unification solves a metavariable standing for a type without looking at
-- the universe of its solution, so `f _ f` could instantiate a `Type`-bound
-- variable with a type from a larger universe.  Every solved metavariable that
-- was created at a universe is therefore re-checked here.
checkMetaUniverses :: Elab ()
checkMetaUniverses = do
    solutions <- gets metaSubst
    registry <- gets metaRegistry
    forM_ (Map.toList solutions) $ \(metaId, solution) ->
        forM_ (Map.lookup metaId registry) $ \info -> do
            let context = metaInfoContext info
            expected <- zonk (metaInfoExpected info)
            case weakHeadNormalType context expected of
                Universe expectedLevel -> do
                    zonkedSolution <- zonk solution
                    actual <- solutionUniverse context zonkedSolution
                    forM_ actual $ \actualLevel ->
                        when (universeLevelToInt actualLevel > universeLevelToInt expectedLevel) $
                            throwError
                                ( UniverseInconsistency
                                    ( "inferred type '"
                                        <> prettyExpression zonkedSolution
                                        <> "' lives in a larger universe than the one it is used at"
                                    )
                                )
                _ -> pure ()
  where
    solutionUniverse context solution = do
        saved <- get
        result <-
            catchElab
                ( do
                    (_, solutionType) <- synthesizeElab context solution
                    zonkedType <- zonk solutionType
                    pure $ case weakHeadNormalType context zonkedType of
                        Universe level -> Just level
                        _ -> Nothing
                )
                (const (pure Nothing))
        put saved
        pure result
