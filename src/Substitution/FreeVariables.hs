{-# LANGUAGE OverloadedStrings #-}

{-
author: Walter Linhares
created: 2026-11-29
modified: 2026-12-26
-}

module Substitution.FreeVariables (
    freeVariables,
    freeVariablesStmt,
    freeVariablesRhs,
    statementBindings,
    patternBindings,
    freshIdentifier,
    freshLocalIdentifier,
    freshLocalIdentifiers,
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
    Access _ -> Set.empty
    VoidType -> Set.empty
    Abort -> Set.empty
    ByRun e -> freeVariables e
    Hole _ -> Set.empty
    MetaVar _ -> Set.empty
    Located _ e -> freeVariables e
    Projection term _ -> freeVariables term
    RecordLiteral subject fields -> Set.insert subject (Set.unions (map (freeVariables . snd) fields))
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
freeVariablesStmt (FunctionClause clause) = freeVariablesClause clause
freeVariablesStmt (Evaluation expr) = freeVariables expr
freeVariablesStmt _ = Set.empty

-- | computes the free names of a clause after removing what its patterns and local declarations bind.
freeVariablesClause :: Clause -> Set Identifier
freeVariablesClause (Clause _ pats rhss wheres) =
    foldr Set.delete bodyVars (concatMap patternBindings pats ++ concatMap statementBindings wheres)
  where
    bodyVars = Set.unions (map freeVariablesRhs rhss ++ map freeVariablesStmt wheres)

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
receive a number that no used name has and retain their spelling.
-}
freshIdentifier :: Identifier -> Set Identifier -> Identifier
freshIdentifier base usedIdentifiers = case identifierLocalId base of
    Just _ -> freshLocalIdentifier base usedIdentifiers
    Nothing -> findSource candidateIdentifiers
  where
    baseName = unIdentifier base
    candidateIdentifiers =
        Identifier baseName
            : [ Identifier (baseName <> Text.pack (show index))
              | index <- [(1 :: Integer) ..]
              ]

    -- \| selects the first source spelling absent from the used-name set.
    findSource (candidate : remaining)
        | Set.notMember candidate usedIdentifiers = candidate
        | otherwise = findSource remaining
    findSource [] = Identifier (baseName <> "_fresh")

{- | gives a generated binder a number below every number the used names have, and always below zero.
the binders of a source text and those that the elaborator adds have numbers from zero up, so a
renamed binder never meets a variable that an elaboration has in scope, also when that variable is
not among the used names. the display spelling is retained.
-}
freshLocalIdentifier :: Identifier -> Set Identifier -> Identifier
freshLocalIdentifier base usedIdentifiers = localIdentifier (LocalId (lowest - 1)) base
  where
    lowest = minimum (0 : [value | Just (LocalId value) <- map identifierLocalId (base : maybe [] pure (firstNumbered usedIdentifiers))])

-- | gives each of several generated binders a number of its own, by the rule for one.
freshLocalIdentifiers :: [Identifier] -> Set Identifier -> [Identifier]
freshLocalIdentifiers bases usedIdentifiers = case bases of
    [] -> []
    base : rest ->
        let fresh = freshLocalIdentifier base usedIdentifiers
         in fresh : freshLocalIdentifiers rest (Set.insert fresh usedIdentifiers)

-- | the used name with the lowest number, when any has one. names without a number come first in the order of names.
firstNumbered :: Set Identifier -> Maybe Identifier
firstNumbered = Set.lookupMin . Set.dropWhileAntitone (null . identifierLocalId)

-- | returns the identifiers bound by a pattern in source order.
patternBindings :: Pattern -> [Identifier]
patternBindings (PatVar v) = [v]
patternBindings PatWild = []
patternBindings (PatAs v p) = v : patternBindings p
patternBindings (PatLit _) = []
patternBindings (PatCon _ ps) = concatMap patternBindings ps
patternBindings (PatTuple ps) = concatMap patternBindings ps
patternBindings (PatList ps) = concatMap patternBindings ps
patternBindings (PatHidden v) = [v]
