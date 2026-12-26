{-# LANGUAGE OverloadedStrings #-}

{-
author: Walter Linhares
created: 2026-11-29
modified: 2026-12-25
-}

module TypeChecker.CaseSplit (
    caseSplitGoal,
) where

import AST (
    BindingKey,
    Expression (..),
    Identifier (..),
    Pattern (..),
    PrimType (..),
    UniverseLevel (..),
    Visibility (..),
    bindingKey,
    identifierForBindingKey,
    identifierLocalId,
 )
import Control.Monad (filterM)
import Data.Char (isDigit)
import Data.List (find)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import Pretty (prettyExpression, prettyIdentifier, prettyPattern)
import Substitution (freshIdentifier, substituteAll)
import TypeChecker.Diagnostics (renderTypeDiagnostic)
import TypeChecker.Meta (unfoldApp)
import TypeChecker.PatternCheck (isConNonAbsurd, isIdentityReflPossible)
import TypeChecker.Types (
    Context (..),
    DataInfo (..),
    Goal (..),
    extendContextDefinition,
    extendContextType,
    resolveAlias,
    reserveNumbers,
    runElab,
    weakHeadNormalType,
 )

{- | builds pattern-match suggestions from one goal's local telescope.
absurd constructors are omitted from the returned alternatives.
-}
caseSplitGoal :: Context -> Goal -> Identifier -> Either Text [Text]
caseSplitGoal context goal targetVar = do
    rawVarType <-
        case lookupGoalLocalType targetVar (goalLocals goal) of
            Just ty -> pure ty
            Nothing ->
                Left ("Variable '" <> prettyIdentifier targetVar <> "' is not in scope of this goal.")
    let goalCtx = buildGoalContext context goal
        varType = weakHeadNormalType goalCtx rawVarType
        (headExpr, typeArgs) = unfoldApp varType
        usedNames = Set.fromList (map (identifierForBindingKey . fst) (goalLocals goal))
    case headExpr of
        Identity
            | [(_, typeA), (_, lhs), (_, rhs)] <- typeArgs ->
                case runElab goalCtx (reserveNumbers (contextLocals goalCtx) >> isIdentityReflPossible goalCtx typeA lhs rhs) of
                    Left diag -> Left (renderTypeDiagnostic Nothing Nothing diag)
                    Right True ->
                        Right
                            [ "case " <> prettyIdentifier targetVar <> " of"
                            , "  Refl -> ?"
                            ]
                    Right False ->
                        Right ["case " <> prettyIdentifier targetVar <> " of {}"]
        Variable dataTypeName ->
            splitDataType goalCtx usedNames targetVar varType dataTypeName typeArgs
        VoidType ->
            splitDataType goalCtx usedNames targetVar varType (Identifier "Void") typeArgs
        _ ->
            Left
                ( "Cannot case-split on '"
                    <> prettyIdentifier targetVar
                    <> "' of non-data type '"
                    <> prettyExpression varType
                    <> "'."
                )

{- | resolves a source name at the case-split boundary, then returns its type.
resolved inputs use their typed key; source spellings select the nearest local.
-}
lookupGoalLocalType :: Identifier -> [(BindingKey, Expression)] -> Maybe Expression
lookupGoalLocalType identifier locals = case identifierLocalId identifier of
    Just _ -> lookup (bindingKey identifier) locals
    Nothing ->
        snd
            <$> find
                (\(key, _) -> unIdentifier (identifierForBindingKey key) == unIdentifier identifier)
                locals

buildGoalContext :: Context -> Goal -> Context
buildGoalContext baseCtx goal =
    let withLocals =
            foldr
                (\(key, ty) ctx -> extendContextType (identifierForBindingKey key) ty ctx)
                baseCtx
                (goalLocals goal)
     in foldl
            ( \ctx (key, val) ->
                let v = identifierForBindingKey key
                    vTy = Map.findWithDefault (Universe TypeLevel) v (contextTypes ctx)
                 in extendContextDefinition v vTy val ctx
            )
            withLocals
            (goalRefinements goal)

splitDataType ::
    Context ->
    Set Identifier ->
    Identifier ->
    Expression ->
    Identifier ->
    [(Visibility, Expression)] ->
    Either Text [Text]
splitDataType goalCtx usedNames targetVar varType dataTypeName typeArgs =
    case Map.lookup (resolveAlias goalCtx dataTypeName) (contextData goalCtx) of
        Nothing ->
            Left
                ( "Cannot case-split on '"
                    <> prettyIdentifier targetVar
                    <> "' of non-data type '"
                    <> prettyExpression varType
                    <> "'."
                )
        Just dataInfo -> do
            let numParams = length (dataParams dataInfo)
                (paramArgs, indexArgs) = splitAt numParams typeArgs
                paramExprs = map snd paramArgs
                indexExprs = map snd indexArgs
                constructors = dataConstructors dataInfo
            nonAbsurd <-
                case runElab
                    goalCtx
                    ( reserveNumbers (contextLocals goalCtx)
                        >> filterM
                            (\(cName, _) -> isConNonAbsurd goalCtx dataInfo paramExprs indexExprs dataTypeName cName)
                            constructors
                    ) of
                    Left diag -> Left (renderTypeDiagnostic Nothing Nothing diag)
                    Right cons -> pure cons
            if null nonAbsurd
                then Right ["case " <> prettyIdentifier targetVar <> " of {}"]
                else do
                    branches <- traverse (formatBranch goalCtx usedNames dataInfo paramExprs) nonAbsurd
                    Right (("case " <> prettyIdentifier targetVar <> " of") : branches)

formatBranch ::
    Context ->
    Set Identifier ->
    DataInfo ->
    [Expression] ->
    (Identifier, Expression) ->
    Either Text Text
formatBranch goalCtx usedNames dataInfo paramExprs (cName, localConType) = do
    let paramNames = map (\(_, p, _) -> p) (dataParams dataInfo)
        instantiated =
            substituteAll (Map.fromList (zip paramNames paramExprs)) localConType
        explicitFields = collectExplicitFields goalCtx instantiated
        argNames = pickFieldNames usedNames explicitFields
        pat = PatCon cName (map PatVar argNames)
    pure ("  " <> prettyPattern pat <> " -> ?")

collectExplicitFields :: Context -> Expression -> [(Identifier, Expression)]
collectExplicitFields ctx expr = case weakHeadNormalType ctx expr of
    Pi Explicit param dom codom ->
        (param, dom) : collectExplicitFields ctx codom
    Pi _ _ _ codom ->
        collectExplicitFields ctx codom
    _ -> []

pickFieldNames :: Set Identifier -> [(Identifier, Expression)] -> [Identifier]
pickFieldNames initialUsed = go initialUsed
  where
    go _ [] = []
    go used ((param, dom) : rest) =
        let base = suggestFieldName param dom
            chosen = freshIdentifier base used
         in chosen : go (Set.insert chosen used) rest

suggestFieldName :: Identifier -> Expression -> Identifier
suggestFieldName ident@(Identifier raw) dom
    | not (isSyntheticName raw) = ident
    | otherwise = case fst (unfoldApp dom) of
        Variable (Identifier "List") -> Identifier "xs"
        Variable (Identifier "Vec") -> Identifier "xs"
        Variable (Identifier "Vec2") -> Identifier "xs"
        Variable (Identifier "Vec3") -> Identifier "xs"
        Variable (Identifier "Nat") -> Identifier "n"
        Variable (Identifier "Fin") -> Identifier "k"
        Variable (Identifier "Bool") -> Identifier "b"
        Variable (Identifier "Maybe") -> Identifier "m"
        PrimType PTInt -> Identifier "i"
        PrimType PTFloat -> Identifier "f"
        PrimType PTChar -> Identifier "c"
        _ -> Identifier "x"
  where
    isSyntheticName t =
        t == "_"
            || Text.isPrefixOf "_" t
            || (Text.isPrefixOf "arg" t && Text.all isDigit (Text.drop 3 t))
