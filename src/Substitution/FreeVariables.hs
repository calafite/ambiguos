{-# LANGUAGE OverloadedStrings #-}

module Substitution.FreeVariables
    ( freeVariables
    , freeVariablesStmt
    , freeVariablesRhs
    , statementBindings
    , patternBindings
    , freshIdentifier
    ) where

import AST (CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), Pattern (..), Statement (..))
import Data.Set (Set)
import qualified Data.Set as Set
import qualified Data.Text as Text

freeVariables :: Expression -> Set Identifier
freeVariables expression = case expression of
    Variable identifier -> Set.singleton identifier
    Universe _ -> Set.empty
    Identity -> Set.empty
    Reflexivity -> Set.empty
    J -> Set.empty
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

branchFreeVars :: CaseBranch -> Set Identifier
branchFreeVars (CaseBranch pat rhss wheres) =
    let localNames = Set.fromList (concatMap statementBindings wheres)
        bodyAndWhereVars = Set.unions (map freeVariablesRhs rhss ++ map freeVariablesStmt wheres)
     in foldr Set.delete (Set.difference bodyAndWhereVars localNames) (patternBindings pat)

freeVariablesStmt :: Statement -> Set Identifier
freeVariablesStmt (TypeSignature _ ty) = freeVariables ty
freeVariablesStmt (Definition _ _ mty expr) =
    Set.union (maybe Set.empty freeVariables mty) (freeVariables expr)
freeVariablesStmt (FunctionDefinition _ _ mty clauses) =
    Set.unions (maybe Set.empty freeVariables mty : map freeVariablesClause clauses)
  where
    freeVariablesClause (Clause _ pats rhss wheres) =
        let bodyVars = Set.unions (map freeVariablesRhs rhss ++ map freeVariablesStmt wheres)
         in foldr Set.delete bodyVars (concatMap patternBindings pats)
freeVariablesStmt (Evaluation expr) = freeVariables expr
freeVariablesStmt _ = Set.empty

statementBindings :: Statement -> [Identifier]
statementBindings (Definition _ name _ _) = [name]
statementBindings (FunctionDefinition _ name _ _) = [name]
statementBindings (FunctionClause (Clause name _ _ _)) = [name]
statementBindings _ = []

freeVariablesRhs :: GuardedRhs -> Set Identifier
freeVariablesRhs (GuardedRhs guards body) = go guards
  where
    go [] = freeVariables body
    go (BoolGuard expr : gs) = Set.union (freeVariables expr) (go gs)
    go (PatGuard pat expr : gs) =
        Set.union (freeVariables expr) (foldr Set.delete (go gs) (patternBindings pat))

freshIdentifier :: Identifier -> Set Identifier -> Identifier
freshIdentifier (Identifier baseName) usedIdentifiers =
    findUnused candidateIdentifiers
  where
    candidateIdentifiers =
        Identifier baseName
            : [ Identifier (baseName <> Text.pack (show index))
              | index <- [(1 :: Integer) ..]
              ]

    findUnused (candidate : remaining)
        | Set.notMember candidate usedIdentifiers = candidate
        | otherwise = findUnused remaining
    findUnused [] = Identifier (baseName <> "_fresh")

patternBindings :: Pattern -> [Identifier]
patternBindings (PatVar v) = [v]
patternBindings PatWild = []
patternBindings (PatAs v p) = v : patternBindings p
patternBindings (PatLit _) = []
patternBindings (PatCon _ ps) = concatMap patternBindings ps
patternBindings (PatTuple ps) = concatMap patternBindings ps
patternBindings (PatList ps) = concatMap patternBindings ps
