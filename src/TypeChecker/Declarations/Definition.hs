{-# LANGUAGE OverloadedStrings #-}

module TypeChecker.Declarations.Definition
    ( synthesize
    , check
    , checkDefinition
    , checkFunctionDefinition
    , generalizeType
    , freeTypeVariables
    ) where

import AST
import Control.Monad (unless)
import qualified Data.List as List
import qualified Data.Map.Strict as Map
import Data.Char (isLower)
import qualified Data.Text as Text
import PatternMatch (compileClauses)
import Pretty (prettyIdentifier)
import TypeChecker.Elaboration (checkElab, checkIsType, synthesizeElab)
import TypeChecker.Meta (collectUnsolvedGoals, freshMeta, generalizeInference, zonk)
import TypeChecker.Termination (checkTerminationElab)
import TypeChecker.Types
    ( Context (..)
    , Goal
    , TypeDiagnostic (..)
    , TypeError (..)
    , extendContextDefinition
    , extendContextPartialDefinition
    , extendContextType
    , localTrace
    , runElab
    )
import TypeChecker.Universe (extractUniverseLevel, solveUnivConstraints)
import TypeChecker.Unify (solvePendingInstances, unify)

synthesize :: Context -> Expression -> Either TypeDiagnostic (Expression, Expression, [Goal])
synthesize context rawExpr =
    runElab ( do
            (elabExpr, rawType) <- synthesizeElab context rawExpr
            solvePendingInstances
            zonkedType <- zonk rawType
            zonkedExpr <- zonk elabExpr
            goals <- collectUnsolvedGoals
            solveUnivConstraints
            pure (zonkedExpr, zonkedType, goals)
        )

check :: Context -> Expression -> Expression -> Either TypeDiagnostic (Expression, [Goal])
check context rawExpr expType =
    runElab ( do
            (elabExpected, _) <- synthesizeElab context expType
            zonkedExpected <- zonk elabExpected
            elabExpr <- checkElab context rawExpr zonkedExpected
            solvePendingInstances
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
    let traceMsg = "while checking definition '" <> prettyIdentifier name <> "'"
     in runElab ( localTrace traceMsg $
                do
                    (zonkedBody, finalType) <-
                        case maybeDeclaredType of
                            Just declaredType -> do
                                let generalizedType = generalizeType context declaredType
                                (elabDeclType, typeUniverse) <- checkIsType context generalizedType
                                _ <- extractUniverseLevel context typeUniverse
                                zonkedDeclType <- zonk elabDeclType
                                -- The name is in scope for its own body (so it can
                                -- refer to itself recursively), but only in
                                -- contextTypes, not contextValues, so it stays
                                -- neutral during typechecking and cannot diverge
                                -- the elaboration.
                                let recursiveContext = extendContextType name elabDeclType context
                                elabBody <- checkElab recursiveContext bodyTerm zonkedDeclType
                                solvePendingInstances
                                zonkedBodyTerm <- zonk elabBody
                                unless isPartial (checkTerminationElab name zonkedBodyTerm)
                                zonkedFinalType <- zonk zonkedDeclType
                                pure (zonkedBodyTerm, zonkedFinalType)
                            Nothing -> do
                                inferredType <- freshMeta context (Universe (UFixed (-1)))
                                let recursiveContext = extendContextType name inferredType context
                                (elabBody, rawType) <- synthesizeElab recursiveContext bodyTerm
                                unify recursiveContext inferredType rawType
                                solvePendingInstances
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
            | otherwise ->
                let generalizedType = fmap (generalizeType context) maybeDeclaredType
                 in checkDefinition isPartial context name generalizedType (compileClauses generalizedType clauses)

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
