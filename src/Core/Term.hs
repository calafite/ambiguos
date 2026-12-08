-- | De Bruijn operations on Core terms: shifting, substitution and application
-- spines. Case alternatives bind as many variables as their binder count.
module Core.Term
    ( shift
    , substituteTop
    , applicationSpine
    , applyMany
    ) where

import AST (Visibility)
import Core.Syntax (Term (..), alternativeBinders, alternativeBody, withAlternativeBody)

-- | Add @amount@ to every index at or above @cutoff@.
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
    Sort _ -> term
    Literal _ -> term
    PrimitiveType _ -> term
    PrimitiveOp _ -> term
    Identity -> term
    Reflexivity -> term
    J -> term
    Void -> term
    Abort -> term

-- | Replace index @depth@ by @replacement@; the replacement is shifted each
-- time the traversal passes under a binder.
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
    Sort _ -> term
    Literal _ -> term
    PrimitiveType _ -> term
    PrimitiveOp _ -> term
    Identity -> term
    Reflexivity -> term
    J -> term
    Void -> term
    Abort -> term
  where
    go = substitute depth replacement
    under = substitute (depth + 1) (shift 1 0 replacement)

-- | Instantiate index 0 of @body@ and close the gap left by the binder.
substituteTop :: Term -> Term -> Term
substituteTop replacement body = shift (-1) 0 (substitute 0 (shift 1 0 replacement) body)

-- | A head with its arguments, outermost application last.
applicationSpine :: Term -> (Term, [(Visibility, Term)])
applicationSpine = go []
  where
    go arguments term = case term of
        Application visibility function argument -> go ((visibility, argument) : arguments) function
        _ -> (term, arguments)

applyMany :: Term -> [(Visibility, Term)] -> Term
applyMany = foldl (\function (visibility, argument) -> Application visibility function argument)
