{-# LANGUAGE OverloadedStrings #-}

module Substitution.AlphaEquivalence
    ( alphaEquivalent
    ) where

import AST (CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier, Literal (..), Pattern (..), Statement (..))
import qualified Data.Set as Set
import Substitution.FreeVariables (freeVariables, freeVariablesRhs, freeVariablesStmt, freshIdentifier, patternBindings)
import Substitution.Substitute (substitute, substituteStmt)

alphaPattern :: Pattern -> Pattern -> Bool
alphaPattern p1 p2 =
    shape p1 p2 && length vs1 == length vs2
  where
    vs1 = patternBindings p1
    vs2 = patternBindings p2
    shape (PatVar _) (PatVar _) = True
    shape PatWild PatWild = True
    shape (PatAs _ x) (PatAs _ y) = shape x y
    shape (PatLit x) (PatLit y) = sameLiteral x y
    shape (PatCon c xs) (PatCon d ys) = c == d && length xs == length ys && and (zipWith shapeOnly xs ys)
    shape (PatTuple xs) (PatTuple ys) = length xs == length ys && and (zipWith shapeOnly xs ys)
    shape (PatList xs) (PatList ys) = length xs == length ys && and (zipWith shapeOnly xs ys)
    shape _ _ = False
    shapeOnly (PatVar _) (PatVar _) = True
    shapeOnly PatWild PatWild = True
    shapeOnly (PatAs _ x) (PatAs _ y) = shapeOnly x y
    shapeOnly (PatLit x) (PatLit y) = sameLiteral x y
    shapeOnly (PatCon c xs) (PatCon d ys) = c == d && length xs == length ys && and (zipWith shapeOnly xs ys)
    shapeOnly (PatTuple xs) (PatTuple ys) = length xs == length ys && and (zipWith shapeOnly xs ys)
    shapeOnly (PatList xs) (PatList ys) = length xs == length ys && and (zipWith shapeOnly xs ys)
    shapeOnly _ _ = False


sameLiteral :: Literal -> Literal -> Bool
sameLiteral (LitFloat a) (LitFloat b) = (isNaN a && isNaN b) || a == b
sameLiteral l1 l2 = l1 == l2

alphaEquivalent :: Expression -> Expression -> Bool
alphaEquivalent leftExpression rightExpression =
    case (leftExpression, rightExpression) of
        (Variable id1, Variable id2) -> id1 == id2
        (Universe i, Universe j) -> i == j
        (Identity, Identity) -> True
        (Reflexivity, Reflexivity) -> True
        (J, J) -> True
        (VoidType, VoidType) -> True
        (Abort, Abort) -> True
        (ByRun e1, ByRun e2) -> alphaEquivalent e1 e2
        (Hole _, Hole _) -> True
        (MetaVar i, MetaVar j) -> i == j
        (Literal (LitFloat a), Literal (LitFloat b)) -> (isNaN a && isNaN b) || a == b
        (Literal l1, Literal l2) -> l1 == l2
        (PrimType pt1, PrimType pt2) -> pt1 == pt2
        (PrimOp op1, PrimOp op2) -> op1 == op2
        (Projection e1 f1, Projection e2 f2) -> f1 == f2 && alphaEquivalent e1 e2
        (RecordLiteral n1 fs1, RecordLiteral n2 fs2) ->
            n1 == n2
                && length fs1 == length fs2
                && and [f1 == f2 && alphaEquivalent e1 e2 | ((f1, e1), (f2, e2)) <- zip fs1 fs2]
        (Case t1 (Just (mv1, mtype1)) bs1, Case t2 (Just (mv2, mtype2)) bs2) ->
            alphaEquivalent t1 t2
                && alphaUnderBinder mv1 mtype1 mv2 mtype2
                && length bs1 == length bs2
                && and (zipWith branchEq bs1 bs2)
        (Case t1 Nothing bs1, Case t2 Nothing bs2) ->
            alphaEquivalent t1 t2 && length bs1 == length bs2 && and (zipWith branchEq bs1 bs2)
        (Case _ (Just _) _, Case _ Nothing _) -> False
        (Case _ Nothing _, Case _ (Just _) _) -> False
        (Let p1 ty1 d1 b1, Let p2 ty2 d2 b2) ->
            maybeAlpha alphaEquivalent ty1 ty2
                && alphaEquivalent d1 d2
                && alphaUnderBinder p1 b1 p2 b2
        (Application v1 f1 a1, Application v2 f2 a2) ->
            v1 == v2 && alphaEquivalent f1 f2 && alphaEquivalent a1 a2
        (Annotation t1 ty1, Annotation t2 ty2) ->
            alphaEquivalent t1 t2 && alphaEquivalent ty1 ty2
        (Tuple es1, Tuple es2) -> length es1 == length es2 && and (zipWith alphaEquivalent es1 es2)
        (Lambda v1 param1 type1 body1, Lambda v2 param2 type2 body2) ->
            if v1 /= v2 || not (maybeAlpha alphaEquivalent type1 type2)
                    then False
                    else alphaUnderBinder param1 body1 param2 body2
        (Pi v1 param1 dom1 codom1, Pi v2 param2 dom2 codom2)
            | v1 /= v2 || not (alphaEquivalent dom1 dom2) -> False
            | otherwise -> alphaUnderBinder param1 codom1 param2 codom2
        (Located _ e1, e2) -> alphaEquivalent e1 e2
        (e1, Located _ e2) -> alphaEquivalent e1 e2
        _ -> False
  where
    branchEq (CaseBranch p1 rhss1 wheres1) (CaseBranch p2 rhss2 wheres2) =
        alphaPattern p1 p2
            && length rhss1 == length rhss2
            && length wheres1 == length wheres2
            && let (rhss1', rhss2') = renameBinders (patternBindings p1) (patternBindings p2) rhss1 rhss2
                   (wheres1', wheres2') = renameStatementBinders (patternBindings p1) (patternBindings p2) wheres1 wheres2
                in and (zipWith rhsEq rhss1' rhss2') && and (zipWith statementEq wheres1' wheres2')

    renameBinders [] [] r1 r2 = (r1, r2)
    renameBinders (v1 : vs1) (v2 : vs2) r1 r2
        | v1 == v2 = renameBinders vs1 vs2 r1 r2
        | otherwise =
            let used = Set.unions (map freeVariablesRhs r1 ++ map freeVariablesRhs r2)
                fresh = freshIdentifier v1 used
                r1' = map (substRhsBinder v1 fresh) r1
                r2' = map (substRhsBinder v2 fresh) r2
             in renameBinders vs1 vs2 r1' r2'
    renameBinders _ _ r1 r2 = (r1, r2)

    renameStatementBinders [] [] s1 s2 = (s1, s2)
    renameStatementBinders (v1 : vs1) (v2 : vs2) s1 s2
        | v1 == v2 = renameStatementBinders vs1 vs2 s1 s2
        | otherwise =
            let used = Set.unions (map freeVariablesStmt (s1 ++ s2))
                fresh = freshIdentifier v1 used
             in renameStatementBinders vs1 vs2
                    (map (substituteStmt v1 (Variable fresh)) s1)
                    (map (substituteStmt v2 (Variable fresh)) s2)
    renameStatementBinders _ _ s1 s2 = (s1, s2)

    statementEq (TypeSignature n1 t1) (TypeSignature n2 t2) =
        n1 == n2 && alphaEquivalent t1 t2
    statementEq (Definition p1 n1 t1 e1) (Definition p2 n2 t2 e2) =
        p1 == p2 && n1 == n2 && maybeExprEq t1 t2 && alphaEquivalent e1 e2
    statementEq (FunctionDefinition p1 n1 t1 cs1) (FunctionDefinition p2 n2 t2 cs2) =
        p1 == p2 && n1 == n2 && maybeExprEq t1 t2 && length cs1 == length cs2 && and (zipWith clauseEq cs1 cs2)
    statementEq (FunctionClause c1) (FunctionClause c2) = clauseEq c1 c2
    statementEq (Evaluation e1) (Evaluation e2) = alphaEquivalent e1 e2
    statementEq s1 s2 = s1 == s2

    clauseEq (Clause n1 ps1 rs1 ws1) (Clause n2 ps2 rs2 ws2) =
        n1 == n2
            && length ps1 == length ps2
            && and (zipWith alphaPattern ps1 ps2)
            && length rs1 == length rs2
            && length ws1 == length ws2
            && let (rs1', rs2') = renameBinders (concatMap patternBindings ps1) (concatMap patternBindings ps2) rs1 rs2
                in and (zipWith rhsEq rs1' rs2') && and (zipWith statementEq ws1 ws2)

    maybeExprEq Nothing Nothing = True
    maybeExprEq (Just x) (Just y) = alphaEquivalent x y
    maybeExprEq _ _ = False

    substRhsBinder v fresh (GuardedRhs guards body) =
        let (guards', shadowed) = substGuardsBinder v fresh guards
            body' = if shadowed then body else substitute v (Variable fresh) body
         in GuardedRhs guards' body'

    substGuardsBinder _ _ [] = ([], False)
    substGuardsBinder v fresh (BoolGuard e : gs) =
        let (gs', shadowed) = substGuardsBinder v fresh gs
         in (BoolGuard (substitute v (Variable fresh) e) : gs', shadowed)
    substGuardsBinder v fresh (PatGuard pat e : gs) =
        let e' = substitute v (Variable fresh) e
         in if elem v (patternBindings pat)
                then (PatGuard pat e' : gs, True)
                else
                    let (gs', shadowed) = substGuardsBinder v fresh gs
                     in (PatGuard pat e' : gs', shadowed)

    rhsEq (GuardedRhs g1 b1) (GuardedRhs g2 b2) =
        goGuards g1 b1 g2 b2

    goGuards [] b1 [] b2 = alphaEquivalent b1 b2
    goGuards (BoolGuard e1 : gs1) b1 (BoolGuard e2 : gs2) b2 =
        alphaEquivalent e1 e2 && goGuards gs1 b1 gs2 b2
    goGuards (PatGuard p1 e1 : gs1) b1 (PatGuard p2 e2 : gs2) b2 =
        alphaPattern p1 p2
            && alphaEquivalent e1 e2
            && let (gs1', b1', gs2', b2') = renameGuardBinders (patternBindings p1) (patternBindings p2) gs1 b1 gs2 b2
                in goGuards gs1' b1' gs2' b2'
    goGuards _ _ _ _ = False

    renameGuardBinders [] [] gs1 b1 gs2 b2 = (gs1, b1, gs2, b2)
    renameGuardBinders (v1 : vs1) (v2 : vs2) gs1 b1 gs2 b2
        | v1 == v2 = renameGuardBinders vs1 vs2 gs1 b1 gs2 b2
        | otherwise =
            let used =
                    Set.unions
                        [ freeVariables b1
                        , freeVariables b2
                        , freeVariablesRhs (GuardedRhs gs1 b1)
                        , freeVariablesRhs (GuardedRhs gs2 b2)
                        ]
                fresh = freshIdentifier v1 used
                GuardedRhs gs1' b1' = substRhsBinder v1 fresh (GuardedRhs gs1 b1)
                GuardedRhs gs2' b2' = substRhsBinder v2 fresh (GuardedRhs gs2 b2)
             in renameGuardBinders vs1 vs2 gs1' b1' gs2' b2'
    renameGuardBinders _ _ gs1 b1 gs2 b2 = (gs1, b1, gs2, b2)

maybeAlpha :: (a -> b -> Bool) -> Maybe a -> Maybe b -> Bool
maybeAlpha _ Nothing Nothing = True
maybeAlpha compareValues (Just left) (Just right) = compareValues left right
maybeAlpha _ _ _ = False

alphaUnderBinder :: Identifier -> Expression -> Identifier -> Expression -> Bool
alphaUnderBinder leftName leftBody rightName rightBody
    | leftName == rightName = alphaEquivalent leftBody rightBody
    | otherwise =
        let fresh = freshIdentifier leftName (Set.union (freeVariables leftBody) (freeVariables rightBody))
         in alphaEquivalent
                (substitute leftName (Variable fresh) leftBody)
                (substitute rightName (Variable fresh) rightBody)
