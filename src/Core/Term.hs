-- author: Walter Linhares
-- created: 2026-12-08
-- modified: 2026-12-26

-- | de bruijn operations on core terms: shifting, substitution and application
-- spines. case alternatives bind as many variables as their binder count.
module Core.Term
    ( shift
    , substituteTop
    , applicationSpine
    , applyMany
    , isClosedCore
    , freeIndices
    ) where

import AST (Visibility)
import Core.Level (levelParameters)
import Core.Syntax (Term (..), alternativeBinders, alternativeBody, withAlternativeBody)
import Data.Set (Set)
import qualified Data.Set as Set

-- | shift free de bruijn indices at or above a cutoff. entering a binder raises
-- the cutoff, while closed constants and sorts remain unchanged.
shift :: Int -> Int -> Term -> Term
shift 0 _ term = term
shift amount cutoff term = case term of
    Bound i
        | i >= cutoff -> Bound (i + amount)
        | otherwise -> term
    Lambda v d b -> Lambda v (shift amount cutoff d) (shift amount (cutoff + 1) b)
    Application v f a -> Application v (shift amount cutoff f) (shift amount cutoff a)
    Pi v d b -> Pi v (shift amount cutoff d) (shift amount (cutoff + 1) b)
    Let t v b -> Let (shift amount cutoff t) (shift amount cutoff v) (shift amount (cutoff + 1) b)
    Case scrutinee motive alternatives ->
        Case (shift amount cutoff scrutinee) (shift amount cutoff motive) [withAlternativeBody alternative (shift amount (cutoff + alternativeBinders alternative) (alternativeBody alternative)) | alternative <- alternatives]
    Global _ -> term
    Prop -> term
    Sort _ -> term
    Literal _ -> term
    PrimitiveType _ -> term
    PrimitiveOp _ -> term
    Identity -> term
    Reflexivity -> term
    J -> term
    Quotient _ -> term
    Axiom _ -> term
    Access _ -> term
    Void -> term
    Abort -> term
    ByRun body -> ByRun (shift amount cutoff body)

-- | instantiate index zero of a body with a replacement and close the gap left by the binder.
substituteTop :: Term -> Term -> Term
substituteTop = instantiate 0

{- | put a replacement for one index and lower every index above it by one, in a single walk.
the depth counts the binders entered so far, so it is the index that is replaced, and the replacement
is moved under those binders only where it is put. no term is evaluated.
-}
instantiate :: Int -> Term -> Term -> Term
instantiate depth replacement term = case term of
    Bound i
        | i == depth -> shift depth 0 replacement
        | i > depth -> Bound (i - 1)
        | otherwise -> term
    Lambda v d b -> Lambda v (go d) (under b)
    Application v f a -> Application v (go f) (go a)
    Pi v d b -> Pi v (go d) (under b)
    Let t v b -> Let (go t) (go v) (under b)
    Case scrutinee motive alternatives ->
        Case (go scrutinee) (go motive) [withAlternativeBody alternative (instantiate (depth + alternativeBinders alternative) replacement (alternativeBody alternative)) | alternative <- alternatives]
    Global _ -> term
    Prop -> term
    Sort _ -> term
    Literal _ -> term
    PrimitiveType _ -> term
    PrimitiveOp _ -> term
    Identity -> term
    Reflexivity -> term
    J -> term
    Quotient _ -> term
    Axiom _ -> term
    Access _ -> term
    Void -> term
    Abort -> term
    ByRun body -> ByRun (go body)
  where
    go = instantiate depth replacement
    under = instantiate (depth + 1) replacement

-- | return the head with its arguments, ordered from outermost to innermost.
applicationSpine :: Term -> (Term, [(Visibility, Term)])
applicationSpine = go []
  where
    go arguments term = case term of
        Application visibility function argument -> go ((visibility, argument) : arguments) function
        _ -> (term, arguments)

-- | apply a head term to arguments from left to right, keeping each visibility.
applyMany :: Term -> [(Visibility, Term)] -> Term
applyMany = foldl (\function (visibility, argument) -> Application visibility function argument)

-- | the variables that a term mentions and does not bind, by their index outside of the term.
freeIndices :: Term -> Set Int
freeIndices = go 0
  where
    go depth term = case term of
        Bound place
            | place >= depth -> Set.singleton (place - depth)
            | otherwise -> Set.empty
        Lambda _ domain body -> go depth domain <> go (depth + 1) body
        Application _ function argument -> go depth function <> go depth argument
        Pi _ domain codomain -> go depth domain <> go (depth + 1) codomain
        Let annotation value body -> go depth annotation <> go depth value <> go (depth + 1) body
        Case scrutinee motive alternatives ->
            Set.unions (go depth scrutinee : go depth motive : [go (depth + alternativeBinders alternative) (alternativeBody alternative) | alternative <- alternatives])
        ByRun body -> go depth body
        _ -> Set.empty

-- | report whether every bound index resolves inside the current binder depth.
-- the traversal accounts for each alternative's field binders and never unfolds globals.
isClosedCore :: Term -> Bool
isClosedCore = go 0
  where
    go depth term = case term of
        Bound i -> i >= 0 && i < depth
        Global _ -> True
        Sort level -> Set.null (levelParameters level)
        Lambda _ domain body -> go depth domain && go (depth + 1) body
        Application _ function argument -> go depth function && go depth argument
        Pi _ domain codomain -> go depth domain && go (depth + 1) codomain
        Let annotation value body -> go depth annotation && go depth value && go (depth + 1) body
        Literal _ -> True
        PrimitiveType _ -> True
        PrimitiveOp _ -> True
        Identity -> True
        Reflexivity -> True
        J -> True
        Quotient _ -> True
        Axiom _ -> True
        Access _ -> True
        Void -> True
        Abort -> True
        ByRun body -> go depth body
        Case scrutinee motive alternatives ->
            go depth scrutinee
                && go depth motive
                && all (\alternative -> go (depth + alternativeBinders alternative) (alternativeBody alternative)) alternatives
