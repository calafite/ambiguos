{-# LANGUAGE OverloadedStrings #-}

{-
author: Walter Linhares
created: 2026-11-29
modified: 2026-12-23
-}

module Substitution.FreeVariables (
    freeVariables,
    freeVariablesStmt,
    freeVariablesRhs,
    statementBindings,
    patternBindings,
    freshIdentifier,
    freshLocalIdentifier,
) where

import AST (CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), LocalId (..), Pattern (..), Statement (..), localIdentifier)
import Data.Set (Set)
import qualified Data.Set as Set
import qualified Data.Text as Text

{- | computes the free local and global names in an expression.
each binder removes only its exact identifier, keeping shadowed ids distinct.
-}
freeVariables :: Expression -> Set Identifier
freeVariables expression = case expression of
    Variable identifier -> Set.singleton identifier
    Universe _ -> Set.empty
    Identity -> Set.empty
    Reflexivity -> Set.empty
    J -> Set.empty
    Quotient _ -> Set.empty
    Axiom _ -> Set.empty
    VoidType -> Set.empty
    Abort -> Set.empty
    ByRun e -> freeVariables e
    Hole _ -> Set.empty
    MetaVar _ -> Set.empty
    Located _ e -> freeVariables e
    Projection term _ -> freeVariables term
    RecordLiteral _ fields -> Set.unions (map (freeVariables . snd) fields)
    Tuple elements -> Set.unions (map freeVariables elements)
    Literal _ -> Set.empty
    PrimType _ -> Set.empty
    PrimOp _ -> Set.empty
    Case target (Just (mv, mtype)) branches ->
        let targetVars = freeVariables target
            motiveVars = Set.delete mv (freeVariables mtype)
         in Set.unions (targetVars : motiveVars : map branchFreeVars branches)
    Case target Nothing branches ->
        let targetVars = freeVariables target
         in Set.unions (targetVars : map branchFreeVars branches)
    Let param maybeParamType defExpr body ->
        let typeFreeVars = maybe Set.empty freeVariables maybeParamType
            defFreeVars = freeVariables defExpr
            bodyFreeVars = Set.delete param (freeVariables body)
         in Set.unions [typeFreeVars, defFreeVars, bodyFreeVars]
    Lambda _ parameter maybeParameterType body ->
        let typeFreeVariables = case maybeParameterType of
                Just parameterType -> freeVariables parameterType
                Nothing -> Set.empty
            bodyFreeVariables = Set.delete parameter (freeVariables body)
         in Set.union typeFreeVariables bodyFreeVariables
    Application _ function argument ->
        Set.union (freeVariables function) (freeVariables argument)
    Pi _ parameter domain codomain ->
        Set.union (freeVariables domain) (Set.delete parameter (freeVariables codomain))
    Annotation term annotationType ->
        Set.union (freeVariables term) (freeVariables annotationType)

-- | computes names used by a branch outside its pattern and local declarations.
branchFreeVars :: CaseBranch -> Set Identifier
branchFreeVars (CaseBranch pat rhss wheres) =
    let localNames = Set.fromList (concatMap statementBindings wheres)
        bodyAndWhereVars = Set.unions (map freeVariablesRhs rhss ++ map freeVariablesStmt wheres)
     in foldr Set.delete (Set.difference bodyAndWhereVars localNames) (patternBindings pat)

-- | computes the free names of a statement and its nested clauses.
freeVariablesStmt :: Statement -> Set Identifier
freeVariablesStmt (TypeSignature _ ty) = freeVariables ty
freeVariablesStmt (Definition _ _ mty expr) =
    Set.union (maybe Set.empty freeVariables mty) (freeVariables expr)
freeVariablesStmt (FunctionDefinition _ _ mty clauses) =
    Set.unions (maybe Set.empty freeVariables mty : map freeVariablesClause clauses)
  where
    -- \| computes free names for a branch after removing its local binders.
    freeVariablesClause (Clause _ pats rhss wheres) =
        let bodyVars = Set.unions (map freeVariablesRhs rhss ++ map freeVariablesStmt wheres)
         in foldr Set.delete bodyVars (concatMap patternBindings pats)
freeVariablesStmt (Evaluation expr) = freeVariables expr
freeVariablesStmt _ = Set.empty

-- | returns names introduced by one local statement.
statementBindings :: Statement -> [Identifier]
statementBindings (Definition _ name _ _) = [name]
statementBindings (FunctionDefinition _ name _ _) = [name]
statementBindings (FunctionClause (Clause name _ _ _)) = [name]
statementBindings _ = []

{- | computes free names in a guarded right-hand side.
each pattern guard extends the scope of later guards and the final body.
-}
freeVariablesRhs :: GuardedRhs -> Set Identifier
freeVariablesRhs (GuardedRhs guards body) = go guards
  where
    -- \| computes the remaining guard and body names under prior guards.
    go [] = freeVariables body
    go (BoolGuard expr : gs) = Set.union (freeVariables expr) (go gs)
    go (PatGuard pat expr : gs) =
        Set.union (freeVariables expr) (foldr Set.delete (go gs) (patternBindings pat))

{- | creates a fresh identifier without changing its identity namespace.
source identifiers receive an unused display spelling; local identifiers
receive a typed id above the used high-water mark and retain their spelling.
-}
freshIdentifier :: Identifier -> Set Identifier -> Identifier
freshIdentifier base usedIdentifiers = case identifierLocalId base of
    Just _ -> findLocal (nextLocalIndex usedLocalIds)
    Nothing -> findSource candidateIdentifiers
  where
    baseName = unIdentifier base
    candidateIdentifiers =
        Identifier baseName
            : [ Identifier (baseName <> Text.pack (show index))
              | index <- [(1 :: Integer) ..]
              ]

    usedLocalIds = Set.union baseLocalIds (Set.fromList [localId | identifier <- Set.toList usedIdentifiers, Just localId <- [identifierLocalId identifier]])
    baseLocalIds = maybe Set.empty Set.singleton (identifierLocalId base)

    -- \| selects the first source spelling absent from the used-name set.
    findSource (candidate : remaining)
        | Set.notMember candidate usedIdentifiers = candidate
        | otherwise = findSource remaining
    findSource [] = Identifier (baseName <> "_fresh")

    -- \| selects the first local number absent from the used-id set.
    findLocal index
        | Set.member (LocalId index) usedLocalIds = findLocal (index + 1)
        | otherwise = localIdentifier (LocalId index) base

{- | allocates a fresh typed identity for a generated local binder.
the display spelling is retained, and allocation advances beyond known ids.
-}
freshLocalIdentifier :: Identifier -> Set Identifier -> Identifier
freshLocalIdentifier base usedIdentifiers = findLocal (nextLocalIndex usedLocalIds)
  where
    usedLocalIds =
        maybe Set.empty Set.singleton (identifierLocalId base)
            `Set.union` Set.fromList [localId | identifier <- Set.toList usedIdentifiers, Just localId <- [identifierLocalId identifier]]

    -- \| selects the first local number absent from the used-id set.
    findLocal index
        | Set.member localId usedLocalIds = findLocal (index + 1)
        | otherwise = localIdentifier localId base
      where
        localId = LocalId index

-- | returns the next local index after every known identity.
nextLocalIndex :: Set LocalId -> Integer
nextLocalIndex usedLocalIds = case Set.lookupMax usedLocalIds of
    Nothing -> 0
    Just (LocalId maximumIndex) -> maximumIndex + 1

-- | returns the identifiers bound by a pattern in source order.
patternBindings :: Pattern -> [Identifier]
patternBindings (PatVar v) = [v]
patternBindings PatWild = []
patternBindings (PatAs v p) = v : patternBindings p
patternBindings (PatLit _) = []
patternBindings (PatCon _ ps) = concatMap patternBindings ps
patternBindings (PatTuple ps) = concatMap patternBindings ps
patternBindings (PatList ps) = concatMap patternBindings ps
