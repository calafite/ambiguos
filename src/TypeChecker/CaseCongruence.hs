{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-24

{- | pairing the branches of two case expressions so they can be compared.

two stuck case expressions are equal when their scrutinees are equal and their
branches are equal under the variables each pattern binds. these helpers do the
pure part: they check that the branches have the same shape and give both sides
the same fresh names for the bound variables, so the unifier can compare the
bodies directly.
-}
module TypeChecker.CaseCongruence (
    AlignedBranch (..),
    alignBranches,
) where

import AST (CaseBranch (..), Expression (..), GuardedRhs (..), Identifier (..), Pattern (..))
import Control.Monad (guard, zipWithM)
import Data.Set (Set)
import qualified Data.Set as Set
import Substitution (freeVariables, freshIdentifier, patternBindings, substitute)

{- | one pair of branches whose bodies use the same fresh binder names.

the binders are listed in the order the pattern binds them.
-}
data AlignedBranch = AlignedBranch
    { alignedBinders :: [Identifier]
    , alignedLeft :: Expression
    , alignedRight :: Expression
    }
    deriving (Eq, Show)

{- | pair the branches of two case expressions position by position.

every pair must have patterns of one shape that differ at most in the names of
their variables, and each branch must be a single unguarded body without local
declarations. any other shape answers nothing, so the caller compares the cases
by unfolding them instead.
-}
alignBranches :: [CaseBranch] -> [CaseBranch] -> Maybe [AlignedBranch]
alignBranches left right = do
    guard (length left == length right)
    zipWithM alignBranch left right

-- | pair two branches and rename their bound variables to shared fresh names.
alignBranch :: CaseBranch -> CaseBranch -> Maybe AlignedBranch
alignBranch left right = do
    leftBody <- plainBody left
    rightBody <- plainBody right
    guard (patternShape (branchPattern left) == patternShape (branchPattern right))
    let leftNames = patternBindings (branchPattern left)
        rightNames = patternBindings (branchPattern right)
        avoided = Set.unions [freeVariables leftBody, freeVariables rightBody, Set.fromList leftNames, Set.fromList rightNames]
        fresh = freshNames avoided leftNames
    pure
        AlignedBranch
            { alignedBinders = fresh
            , alignedLeft = renameBinders leftNames fresh leftBody
            , alignedRight = renameBinders rightNames fresh rightBody
            }

-- | the body of a branch that has one unguarded right-hand side and no local declarations.
plainBody :: CaseBranch -> Maybe Expression
plainBody branch = case (branchRhss branch, branchWhere branch) of
    ([GuardedRhs [] body], []) -> Just body
    _ -> Nothing

-- | choose one new name per old name, none of them used before or chosen twice.
freshNames :: Set Identifier -> [Identifier] -> [Identifier]
freshNames _ [] = []
freshNames avoided (name : rest) = chosen : freshNames (Set.insert chosen avoided) rest
  where
    chosen = freshIdentifier name avoided

-- | replace each old name by the new name at the same position.
renameBinders :: [Identifier] -> [Identifier] -> Expression -> Expression
renameBinders oldNames newNames body = foldl rename body (zip oldNames newNames)
  where
    rename expression (oldName, newName) = substitute oldName (Variable newName) expression

-- | a pattern with every bound name replaced by one placeholder, keeping its structure.
patternShape :: Pattern -> Pattern
patternShape pattern = case pattern of
    PatVar _ -> PatVar placeholder
    PatAs _ inner -> PatAs placeholder (patternShape inner)
    PatCon name inner -> PatCon name (map patternShape inner)
    PatTuple inner -> PatTuple (map patternShape inner)
    PatList inner -> PatList (map patternShape inner)
    PatHidden _ -> PatHidden placeholder
    other -> other
  where
    placeholder = Identifier "_"
