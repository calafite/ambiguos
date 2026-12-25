{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-29
-- modified: 2026-12-24

module Substitution.Substitute
    ( substitute
    , substituteBranch
    , substituteRhs
    , substituteStmt
    , substituteClause
    ) where

import AST (CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), Pattern (..), Statement (..))
import Data.List (nub)
import qualified Data.Set as Set
import Substitution.FreeVariables (freeVariables, freeVariablesRhs, freeVariablesStmt, freshIdentifier, patternBindings, statementBindings)

substitute :: Identifier -> Expression -> Expression -> Expression
substitute targetVariable replacementExpression sourceExpression =
    case sourceExpression of
        Variable identifier
            | identifier == targetVariable -> replacementExpression
            | otherwise -> Variable identifier
        Universe n -> Universe n
        Identity -> Identity
        Reflexivity -> Reflexivity
        J -> J
        Quotient constant -> Quotient constant
        Axiom constant -> Axiom constant
        VoidType -> VoidType
        Abort -> Abort
        ByRun e -> ByRun (substitute targetVariable replacementExpression e)
        Projection term field -> Projection (substitute targetVariable replacementExpression term) field
        RecordLiteral name fields -> substituteRecordSubject targetVariable replacementExpression name [(f, substitute targetVariable replacementExpression e) | (f, e) <- fields]
        Tuple elements -> Tuple (map (substitute targetVariable replacementExpression) elements)
        Literal literal -> Literal literal
        PrimType primitiveType -> PrimType primitiveType
        PrimOp operation -> PrimOp operation
        Hole h -> Hole h
        MetaVar i -> MetaVar i
        Located sp e -> Located sp (substitute targetVariable replacementExpression e)
        Case target mMotive branches ->
            Case
                (substitute targetVariable replacementExpression target)
                (fmap substituteMotive mMotive)
                (map (substituteBranch targetVariable replacementExpression) branches)
          where
            substituteMotive (mv, mt)
                | mv == targetVariable = (mv, mt)
                | Set.member mv replacementFreeVars && Set.notMember targetVariable mtFreeVars = (mv, mt)
                | Set.member mv replacementFreeVars =
                    let fresh =
                            freshIdentifier
                                mv
                                (Set.unions [replacementFreeVars, mtFreeVars, Set.singleton targetVariable])
                        renamedMt = substitute mv (Variable fresh) mt
                     in (fresh, substitute targetVariable replacementExpression renamedMt)
                | otherwise = (mv, substitute targetVariable replacementExpression mt)
              where
                replacementFreeVars = freeVariables replacementExpression
                mtFreeVars = freeVariables mt
        Let param maybeParamType defExpr body ->
            let substType = fmap (substitute targetVariable replacementExpression) maybeParamType
                substDef = substitute targetVariable replacementExpression defExpr
                typeFreeVars = maybe Set.empty freeVariables maybeParamType
             in substituteUnderBinder targetVariable replacementExpression param typeFreeVars body
                    (\name newBody -> Let name substType substDef newBody)
        Application vis function argument ->
            Application vis (substitute targetVariable replacementExpression function) (substitute targetVariable replacementExpression argument)
        Annotation term annotationType ->
            Annotation (substitute targetVariable replacementExpression term) (substitute targetVariable replacementExpression annotationType)
        Lambda vis parameter maybeParameterType body ->
            let substitutedType = fmap (substitute targetVariable replacementExpression) maybeParameterType
                typeFreeVariables = case maybeParameterType of
                    Just parameterType -> freeVariables parameterType
                    Nothing -> Set.empty
             in substituteUnderBinder targetVariable replacementExpression parameter typeFreeVariables body
                    (\name newBody -> Lambda vis name substitutedType newBody)
        Pi vis parameter domain codomain ->
            let substitutedDomain = substitute targetVariable replacementExpression domain
             in substituteUnderBinder targetVariable replacementExpression parameter Set.empty codomain
                    (\name newCodomain -> Pi vis name substitutedDomain newCodomain)

{- | replaces the record that an update starts from. the fields are already substituted.
the syntax has room for a name only, so any other expression gets a name around the update.
-}
substituteRecordSubject :: Identifier -> Expression -> Identifier -> [(Identifier, Expression)] -> Expression
substituteRecordSubject target replacement subject fields
    | subject /= target = RecordLiteral subject fields
    | otherwise = case replacement of
        Variable name -> RecordLiteral name fields
        Located _ inner -> substituteRecordSubject target inner subject fields
        _ -> Let bound Nothing replacement (RecordLiteral bound fields)
  where
    bound = freshIdentifier subject (Set.unions (freeVariables replacement : map (freeVariables . snd) fields))

-- | substitutes in what a binder scopes over, renaming the binder when it would capture a free name of the replacement.
substituteUnderBinder ::
    Identifier ->
    Expression ->
    Identifier ->
    Set.Set Identifier ->
    Expression ->
    (Identifier -> Expression -> Expression) ->
    Expression
substituteUnderBinder target replacement binder additionalFreeVariables body rebuild
    | binder == target = rebuild binder body
    | Set.member binder replacementFreeVariables && Set.notMember target bodyFreeVariables =
        rebuild binder body
    | Set.member binder replacementFreeVariables =
        let fresh =
                freshIdentifier
                    binder
                    (Set.unions
                        [ replacementFreeVariables
                        , bodyFreeVariables
                        , additionalFreeVariables
                        , Set.singleton target
                        ])
            renamedBody = substitute binder (Variable fresh) body
         in rebuild fresh (substitute target replacement renamedBody)
    | otherwise = rebuild binder (substitute target replacement body)
  where
    replacementFreeVariables = freeVariables replacement
    bodyFreeVariables = freeVariables body

-- | substitutes in a case branch, leaving it alone when the branch rebinds the name and renaming its binders that would capture a free name of the replacement.
substituteBranch :: Identifier -> Expression -> CaseBranch -> CaseBranch
substituteBranch target replacement (CaseBranch pat rhss wheres)
    | target `elem` patternBindings pat || target `elem` concatMap statementBindings wheres =
        CaseBranch pat rhss wheres
    | otherwise =
        let collisions = filter (`Set.member` replacementFreeVariables) (nub (patternBindings pat ++ concatMap statementBindings wheres))
            (_, pat', rhss', wheres') = foldl renameOne (used, pat, rhss, wheres) collisions
         in CaseBranch pat'
                (map (substituteRhs target replacement) rhss')
                (map (substituteStmt target replacement) wheres')
  where
    replacementFreeVariables = freeVariables replacement
    used =
        Set.unions
            ( replacementFreeVariables
                : Set.singleton target
                : Set.fromList (patternBindings pat)
                : Set.fromList (concatMap statementBindings wheres)
                : map freeVariablesRhs rhss
                ++ map freeVariablesStmt wheres
            )
    renameOne (currentUsed, currentPat, currentRhss, currentWheres) name =
        let fresh = freshIdentifier name currentUsed
         in ( Set.insert fresh currentUsed
            , renamePattern name fresh currentPat
            , map (substituteRhs name (Variable fresh)) currentRhss
            , map (renameWhereStmt name fresh) currentWheres
            )

renameWhereStmt :: Identifier -> Identifier -> Statement -> Statement
renameWhereStmt old new stmt = case stmt of
    TypeSignature name ty ->
        TypeSignature (if name == old then new else name) (substitute old (Variable new) ty)
    Definition partial name mType expr ->
        Definition
            partial
            (if name == old then new else name)
            (fmap (substitute old (Variable new)) mType)
            (substitute old (Variable new) expr)
    FunctionDefinition partial name mType clauses ->
        FunctionDefinition
            partial
            (if name == old then new else name)
            (fmap (substitute old (Variable new)) mType)
            (map renameWhereClause clauses)
    FunctionClause clause ->
        FunctionClause (renameWhereClause clause)
    other -> substituteStmt old (Variable new) other
  where
    renameWhereClause (Clause cName pats rhss ws) =
        let cName' = if cName == old then new else cName
         in if old `elem` concatMap patternBindings pats
                then Clause cName' pats rhss ws
                else
                    Clause
                        cName'
                        pats
                        (map (substituteRhs old (Variable new)) rhss)
                        (map (renameWhereStmt old new) ws)

substituteRhs :: Identifier -> Expression -> GuardedRhs -> GuardedRhs
substituteRhs target replacement (GuardedRhs guards body) = go guards body
  where
    replacementFreeVariables = freeVariables replacement
    go [] rhsBody = GuardedRhs [] (substitute target replacement rhsBody)
    go (BoolGuard expr : rest) rhsBody =
        let GuardedRhs rest' body' = go rest rhsBody
         in GuardedRhs (BoolGuard (substitute target replacement expr) : rest') body'
    go (PatGuard pat expr : rest) rhsBody =
        let expr' = substitute target replacement expr
         in if target `elem` patternBindings pat
                then GuardedRhs (PatGuard pat expr' : rest) rhsBody
                else
                    let collisions = filter (`Set.member` replacementFreeVariables) (nub (patternBindings pat))
                        (pat', rest', rhsBody') = foldl renameOne (pat, rest, rhsBody) collisions
                        GuardedRhs rest'' body'' = go rest' rhsBody'
                     in GuardedRhs (PatGuard pat' expr' : rest'') body''
    renameOne (currentPat, laterGuards, rhsBody) name =
        let used =
                Set.unions
                    [ replacementFreeVariables
                    , freeVariables rhsBody
                    , Set.singleton target
                    , Set.fromList (concatMap guardBindings laterGuards)
                    ]
            fresh = freshIdentifier name used
            GuardedRhs laterGuards' body' =
                substituteRhs name (Variable fresh) (GuardedRhs laterGuards rhsBody)
         in (renamePattern name fresh currentPat, laterGuards', body')
    guardBindings (PatGuard p _) = patternBindings p
    guardBindings _ = []

substituteStmt :: Identifier -> Expression -> Statement -> Statement
substituteStmt target replacement stmt = case stmt of
    TypeSignature name ty -> TypeSignature name (substitute target replacement ty)
    Definition partial name mType expr
        | name == target -> Definition partial name mType expr
        | name `Set.member` freeVariables replacement ->
            let fresh = freshIdentifier name (Set.unions [freeVariables replacement, freeVariables expr, Set.singleton target])
                expr' = substitute name (Variable fresh) expr
             in Definition partial fresh (fmap (substitute target replacement) mType) (substitute target replacement expr')
        | otherwise -> Definition partial name (fmap (substitute target replacement) mType) (substitute target replacement expr)
    FunctionDefinition partial name mType clauses
        | name == target -> FunctionDefinition partial name mType clauses
        | otherwise ->
            let (name', clauses') =
                    if name `Set.member` freeVariables replacement
                        then
                            let clausesUsed =
                                    Set.unions
                                        ( maybe Set.empty freeVariables mType
                                            : map clauseNames clauses
                                        )
                                fresh = freshIdentifier name (Set.unions [freeVariables replacement, Set.singleton target, clausesUsed])
                             in (fresh, map (renameClause name fresh) clauses)
                        else (name, clauses)
             in FunctionDefinition partial name' (fmap (substitute target replacement) mType)
                    (map (substituteClause target replacement) clauses')
    FunctionClause clause@(Clause name _ _ _)
        | name == target -> FunctionClause clause
        | otherwise -> FunctionClause (substituteClause target replacement clause)
    Evaluation expr -> Evaluation (substitute target replacement expr)
    other -> other
  where
    renameClause old new (Clause _ pats rhss wheres) =
        Clause new pats
            (map (substituteRhs old (Variable new)) rhss)
            (map (substituteStmt old (Variable new)) wheres)
    clauseNames (Clause _ pats rhss wheres) =
        Set.unions
            ( Set.fromList (concatMap patternBindings pats)
                : Set.fromList (concatMap statementBindings wheres)
                : map freeVariablesRhs rhss
                ++ map freeVariablesStmt wheres
            )

substituteClause :: Identifier -> Expression -> Clause -> Clause
substituteClause target replacement (Clause name pats rhss wheres)
    | target `elem` concatMap patternBindings pats || target `elem` concatMap statementBindings wheres =
        Clause name pats rhss wheres
    | otherwise =
        let collisions = nub (filter (`Set.member` freeVariables replacement) (concatMap patternBindings pats ++ concatMap statementBindings wheres))
            (pats', rhss', wheres') = foldl renameOne (pats, rhss, wheres) collisions
         in Clause name pats'
                (map (substituteRhs target replacement) rhss')
                (map (substituteStmt target replacement) wheres')
  where
    used =
        Set.unions
            ( freeVariables replacement
                : Set.singleton target
                : Set.fromList (concatMap patternBindings pats)
                : Set.fromList (concatMap statementBindings wheres)
                : map freeVariablesRhs rhss
                ++ map freeVariablesStmt wheres
            )
    renameOne (currentPats, currentRhss, currentWheres) old =
        let fresh = freshIdentifier old used
         in ( map (renamePattern old fresh) currentPats
            , map (substituteRhs old (Variable fresh)) currentRhss
            , map (renameWhereStmt old fresh) currentWheres
            )

renamePattern :: Identifier -> Identifier -> Pattern -> Pattern
renamePattern old new pat = case pat of
    PatVar name | name == old -> PatVar new
    PatVar _ -> pat
    PatWild -> PatWild
    PatAs name inner -> PatAs (if name == old then new else name) (renamePattern old new inner)
    PatLit _ -> pat
    PatCon con ps -> PatCon con (map (renamePattern old new) ps)
    PatTuple ps -> PatTuple (map (renamePattern old new) ps)
    PatList ps -> PatList (map (renamePattern old new) ps)
    PatHidden name -> PatHidden (if name == old then new else name)
