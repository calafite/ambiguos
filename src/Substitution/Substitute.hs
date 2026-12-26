-- author: Walter Linhares
-- created: 2026-11-29
-- modified: 2026-12-26

{- | substitution of expressions for variables, for several variables at once.

every variable is replaced in one pass, so an expression that is put in is never searched for another of
the variables. where a binder has a name that occurs free in what is put in below it, the binder gets a
new name in the same pass. all binders of one scope, which are those of a pattern together with the local
definitions beside it, get their names together, each different from every other binder of the scope.
-}
module Substitution.Substitute (
    substitute,
    substituteAll,
    substituteBranch,
    substituteClause,
) where

import AST (CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier, Pattern (..), Statement (..))
import Data.List (nub)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set
import Substitution.FreeVariables (freeVariables, freeVariablesRhs, freeVariablesStmt, freshIdentifier, patternBindings, statementBindings)

-- | what to put in for each variable, with every name that is free in one of these expressions.
data Replacement = Replacement
    { replacementOf :: !(Map Identifier Expression)
    , replacementNames :: Set Identifier
    }

-- | a replacement with the free names of its expressions.
replacing :: Map Identifier Expression -> Replacement
replacing expressions = Replacement expressions (Set.unions (map freeVariables (Map.elems expressions)))

-- | puts an expression in for a variable.
substitute :: Identifier -> Expression -> Expression -> Expression
substitute target = substituteAll . Map.singleton target

-- | puts an expression in for each of several variables at once.
substituteAll :: Map Identifier Expression -> Expression -> Expression
substituteAll = inExpression . replacing

-- | puts an expression in for a variable in a case branch.
substituteBranch :: Identifier -> Expression -> CaseBranch -> CaseBranch
substituteBranch target = inBranch . replacing . Map.singleton target

-- | puts an expression in for a variable in a clause, whose own name is a use of the function.
substituteClause :: Identifier -> Expression -> Clause -> Clause
substituteClause target = inClause . replacing . Map.singleton target

{- | the replacement for the inside of a scope, given its binders and the names that occur free in it.
a binder hides an outer variable of its name. a binder whose name is put in below it is replaced by a
new name, for which the result has an entry. when nothing is put in below, no binder changes.
-}
enter :: [Identifier] -> Set Identifier -> Replacement -> Replacement
enter binders occurring outer
    | Map.null visible = outer{replacementOf = Map.empty}
    | null colliding = outer{replacementOf = visible}
    | null captured = needed
    | otherwise = replacing (Map.union (Map.map Variable renamed) (replacementOf needed))
  where
    visible = foldr Map.delete (replacementOf outer) binders
    colliding = filter (`Set.member` replacementNames outer) (nub binders)
    needed = replacing (Map.restrictKeys visible occurring)
    captured = filter (`Set.member` replacementNames needed) colliding
    taken = Set.unions [replacementNames needed, occurring, Set.fromList binders, Map.keysSet (replacementOf outer)]
    renamed = snd (foldl choose (taken, Map.empty) captured)
    choose (used, chosen) binder =
        let fresh = freshIdentifier binder used
         in (Set.insert fresh used, Map.insert binder fresh chosen)

-- | the name of a binder inside its scope, which is another one when the scope renames it.
binderIn :: Replacement -> Identifier -> Identifier
binderIn replacement name = case Map.lookup name (replacementOf replacement) of
    Just (Variable fresh) -> fresh
    _ -> name

-- | replaces variables in an expression.
inExpression :: Replacement -> Expression -> Expression
inExpression replacement expression
    | Map.null (replacementOf replacement) = expression
    | otherwise = case expression of
        Variable name -> Map.findWithDefault expression name (replacementOf replacement)
        Universe _ -> expression
        Identity -> expression
        Reflexivity -> expression
        J -> expression
        Quotient _ -> expression
        Axiom _ -> expression
        Access _ -> expression
        VoidType -> expression
        Abort -> expression
        Literal _ -> expression
        PrimType _ -> expression
        PrimOp _ -> expression
        Hole _ -> expression
        MetaVar _ -> expression
        ByRun term -> ByRun (go term)
        Projection term field -> Projection (go term) field
        RecordLiteral subject fields -> updateOf subject (Map.lookup subject (replacementOf replacement)) [(field, go value) | (field, value) <- fields]
        Tuple elements -> Tuple (map go elements)
        Located position term -> Located position (go term)
        Case target motive branches -> Case (go target) (fmap (uncurry (under (,))) motive) (map (inBranch replacement) branches)
        Let name annotation definition body -> under (\bound -> Let bound (fmap go annotation) (go definition)) name body
        Application visibility function argument -> Application visibility (go function) (go argument)
        Annotation term annotation -> Annotation (go term) (go annotation)
        Lambda visibility name annotation body -> under (\bound -> Lambda visibility bound (fmap go annotation)) name body
        Pi visibility name domain codomain -> under (\bound -> Pi visibility bound (go domain)) name codomain
  where
    go = inExpression replacement
    under rebuild name body =
        let inner = enter [name] (freeVariables body) replacement
         in rebuild (binderIn inner name) (inExpression inner body)

{- | replaces the record that an update starts from, given its new value and the fields, which are done already.
the syntax has room for a name only, so any other expression gets a name around the update.
-}
updateOf :: Identifier -> Maybe Expression -> [(Identifier, Expression)] -> Expression
updateOf subject value fields = case value of
    Nothing -> RecordLiteral subject fields
    Just (Variable name) -> RecordLiteral name fields
    Just (Located _ inner) -> updateOf subject (Just inner) fields
    Just other ->
        let bound = freshIdentifier subject (Set.unions (freeVariables other : map (freeVariables . snd) fields))
         in Let bound Nothing other (RecordLiteral bound fields)

-- | replaces variables in a case branch, whose pattern and local definitions make one scope.
inBranch :: Replacement -> CaseBranch -> CaseBranch
inBranch replacement (CaseBranch pattern bodies locals) =
    CaseBranch (renamePattern inner pattern) (map (inGuarded inner) bodies) (map (inStatement inner) locals)
  where
    inner = enterScope [pattern] bodies locals replacement

-- | replaces variables in a clause, whose patterns and local definitions make one scope.
inClause :: Replacement -> Clause -> Clause
inClause replacement (Clause name patterns bodies locals) =
    Clause (binderIn replacement name) (map (renamePattern inner) patterns) (map (inGuarded inner) bodies) (map (inStatement inner) locals)
  where
    inner = enterScope patterns bodies locals replacement

-- | the replacement inside the scope of patterns and local definitions.
enterScope :: [Pattern] -> [GuardedRhs] -> [Statement] -> Replacement -> Replacement
enterScope patterns bodies locals =
    enter
        (concatMap patternBindings patterns ++ concatMap statementBindings locals)
        (Set.unions (map freeVariablesRhs bodies ++ map freeVariablesStmt locals ++ map (Set.fromList . statementBindings) locals))

-- | replaces variables in a guarded body. the pattern of a guard binds for the guards after it and for the body.
inGuarded :: Replacement -> GuardedRhs -> GuardedRhs
inGuarded replacement (GuardedRhs guards body) = case guards of
    [] -> GuardedRhs [] (inExpression replacement body)
    BoolGuard condition : rest -> BoolGuard (inExpression replacement condition) `before` inGuarded replacement (GuardedRhs rest body)
    PatGuard pattern value : rest ->
        let inner = enter (patternBindings pattern) (freeVariablesRhs (GuardedRhs rest body)) replacement
         in PatGuard (renamePattern inner pattern) (inExpression replacement value) `before` inGuarded inner (GuardedRhs rest body)
  where
    before guard (GuardedRhs rest result) = GuardedRhs (guard : rest) result

-- | replaces variables in a local statement. the scope around it has already chosen the name that the statement defines.
inStatement :: Replacement -> Statement -> Statement
inStatement replacement statement = case statement of
    TypeSignature name annotation -> TypeSignature (binderIn replacement name) (go annotation)
    Definition partial name annotation body -> Definition partial (binderIn replacement name) (fmap go annotation) (go body)
    FunctionDefinition partial name annotation clauses -> FunctionDefinition partial (binderIn replacement name) (fmap go annotation) (map (inClause replacement) clauses)
    FunctionClause clause -> FunctionClause (inClause replacement clause)
    Evaluation expression -> Evaluation (go expression)
    _ -> statement
  where
    go = inExpression replacement

-- | gives the variables of a pattern the names that they have inside its scope.
renamePattern :: Replacement -> Pattern -> Pattern
renamePattern replacement pattern = case pattern of
    PatVar name -> PatVar (binderIn replacement name)
    PatHidden name -> PatHidden (binderIn replacement name)
    PatAs name inner -> PatAs (binderIn replacement name) (go inner)
    PatCon constructor fields -> PatCon constructor (map go fields)
    PatTuple fields -> PatTuple (map go fields)
    PatList elements -> PatList (map go elements)
    PatWild -> pattern
    PatLit _ -> pattern
  where
    go = renamePattern replacement
