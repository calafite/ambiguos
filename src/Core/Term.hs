-- author: Walter Linhares
-- created: 2026-12-08
-- modified: 2026-12-23

-- | de bruijn operations on core terms: shifting, substitution and application
-- spines. case alternatives bind as many variables as their binder count.
module Core.Term
    ( shift
    , substituteTop
    , applicationSpine
    , applyMany
    , isClosedCore
    ) where

import AST (Visibility)
import Core.Syntax (Term (..), alternativeBinders, alternativeBody, withAlternativeBody)

-- | shift free de bruijn indices at or above a cutoff. entering a binder raises
-- the cutoff, while closed constants and sorts remain unchanged.
shift :: Int -> Int -> Term -> Term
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
    Void -> term
    Abort -> term
    ByRun body -> ByRun (shift amount cutoff body)

-- | replace one free de bruijn index and shift the replacement under binders.
-- the depth is relative to the current scope and no term is evaluated.
substitute :: Int -> Term -> Term -> Term
substitute depth replacement term = case term of
    Bound i
        | i == depth -> replacement
        | otherwise -> term
    Lambda v d b -> Lambda v (go d) (under b)
    Application v f a -> Application v (go f) (go a)
    Pi v d b -> Pi v (go d) (under b)
    Let t v b -> Let (go t) (go v) (under b)
    Case scrutinee motive alternatives ->
        Case (go scrutinee) (go motive) [withAlternativeBody alternative (substitute (depth + alternativeBinders alternative) (shift (alternativeBinders alternative) 0 replacement) (alternativeBody alternative)) | alternative <- alternatives]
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
    Void -> term
    Abort -> term
    ByRun body -> ByRun (go body)
  where
    go = substitute depth replacement
    under = substitute (depth + 1) (shift 1 0 replacement)

-- | instantiate index zero of the body and close the gap left by the binder.
substituteTop :: Term -> Term -> Term
substituteTop replacement body = shift (-1) 0 (substitute 0 (shift 1 0 replacement) body)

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

-- | report whether every bound index resolves inside the current binder depth.
-- the traversal accounts for each alternative's field binders and never unfolds globals.
isClosedCore :: Term -> Bool
isClosedCore = go 0
  where
    go depth term = case term of
        Bound i -> i >= 0 && i < depth
        Global _ -> True
        Prop -> True
        Sort _ -> True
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
        Void -> True
        Abort -> True
        ByRun body -> go depth body
        Case scrutinee motive alternatives ->
            go depth scrutinee
                && go depth motive
                && all (\alternative -> go (depth + alternativeBinders alternative) (alternativeBody alternative)) alternatives
