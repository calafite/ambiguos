{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-16
-- modified: 2026-12-23

module TypeChecker.Universe
    ( freshUnivVar
    , addUnivConstraint
    , extractUniverse
    , extractUniverseLevel
    , extractSort
    , simplifyUMax
    , levelValue
    , universeLevelToInt
    , isPropLevel
    , sortsComparable
    , checkConstructorUniverse
    , peelIndexTelescope
    , solveUnivConstraints
    , solveConstraints
    , checkConstraints
    ) where

import AST
    ( Expression (..)
    , Identifier (..)
    , UniverseLevel (..)
    , typeRank
    , Visibility (..)
    )
import Control.Monad (foldM, void)
import Control.Monad.State.Strict (gets, modify)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import TypeChecker.Meta (solvePattern, zonk)
import TypeChecker.Types
    ( Context (..)
    , Elab
    , ElabState (..)
    , TypeError (..)
    , UnivConstraint (..)
    , throwError
    , weakHeadNormalType
    )

-- | allocate a fresh universe level variable.
freshUnivVar :: Elab Int
freshUnivVar = do
    idx <- gets nextUnivVar
    modify (\s -> s{nextUnivVar = idx + 1})
    pure idx

-- | record a universe constraint to be solved when elaboration finishes.
addUnivConstraint :: UnivConstraint -> Elab ()
addUnivConstraint c = modify (\s -> s{univConstraints = c : univConstraints s})

{- | read the sort a type lives in, looking through function types so that a
kind returning a sort reports that sort. unsolved metas get a fresh level.
-}
extractUniverse :: Context -> Expression -> Elab UniverseLevel
extractUniverse context expr = do
    z <- zonk expr
    let w = weakHeadNormalType context z
    case w of
        Universe lvl -> pure lvl
        MetaVar i -> do
            u <- freshUnivVar
            solvePattern context i [] (Universe (UVar u))
            pure (UVar u)
        Pi _ _ _ codom -> extractUniverse context codom
        _ -> throwError (ExpectedUniverse w)

{- | read the sort a type lives in without looking through function types.
the type of a type must itself be a sort, so an unapplied family, whose type is
a function into a sort, is not a type. an unsolved meta is given a fresh level.
failure reports the offending kind as an expected universe error.
-}
extractSort :: Context -> Expression -> Elab UniverseLevel
extractSort context expr = do
    z <- zonk expr
    case weakHeadNormalType context z of
        Universe lvl -> pure lvl
        MetaVar i -> do
            u <- freshUnivVar
            solvePattern context i [] (Universe (UVar u))
            pure (UVar u)
        w -> throwError (ExpectedUniverse w)

-- | like the sort reader, but returns the numeric rank of the level.
extractUniverseLevel :: Context -> Expression -> Elab Int
extractUniverseLevel context expr = universeLevelToInt <$> extractUniverse context expr

-- | combine two levels into their maximum, dropping redundant operands.
simplifyUMax :: UniverseLevel -> UniverseLevel -> UniverseLevel
simplifyUMax (UFixed a) (UFixed b) = UFixed (max a b)
simplifyUMax TypeLevel l = l
simplifyUMax l TypeLevel = l
simplifyUMax l1 l2
    | l1 == l2 = l1
    | l1 == USucc l2 = l1
    | USucc l1 == l2 = l2
    | otherwise = UMax l1 l2

-- | evaluate a level to a number when it contains no variables.
levelValue :: UniverseLevel -> Maybe Int
levelValue (UFixed n) = Just n
levelValue (UVar _) = Nothing
levelValue (UMax l1 l2) = max <$> levelValue l1 <*> levelValue l2
levelValue (USucc l) = (+ 1) <$> levelValue l

-- | approximate a level as a number, treating variables as the lowest type universe.
universeLevelToInt :: UniverseLevel -> Int
universeLevelToInt level = case level of
    UFixed n -> n
    UVar _ -> typeRank
    UMax l1 l2 -> max (universeLevelToInt l1) (universeLevelToInt l2)
    USucc l -> universeLevelToInt l + 1

{- | tell whether a level is the proposition sort, which sits beside the type
universes rather than below or above them.
-}
isPropLevel :: UniverseLevel -> Bool
isPropLevel level = level == PropLevel

{- | tell whether two sorts may be related by cumulativity. the proposition sort
is only comparable with itself, so mixing it with a type universe is never
comparable even though its numeric rank is lower.
-}
sortsComparable :: UniverseLevel -> UniverseLevel -> Bool
sortsComparable left right = isPropLevel left == isPropLevel right

{- | a constructor may only store fields that live in the universe of the type
it constructs; otherwise a small type could contain a larger universe.
-}
checkConstructorUniverse :: Context -> Identifier -> Identifier -> UniverseLevel -> Expression -> Elab ()
checkConstructorUniverse context typeName constructorName declaredLevel constructorUniverse = do
    conLvl <- extractUniverse context constructorUniverse
    addUnivConstraint (ULeq conLvl declaredLevel)
    case (levelValue conLvl, levelValue declaredLevel) of
        (Just constructorLevel, Just declared)
            | constructorLevel > declared ->
                throwError
                    ( UniverseInconsistency
                        ( "constructor '"
                            <> unIdentifier constructorName
                            <> "' has fields in "
                            <> levelName constructorLevel
                            <> ", which does not fit in '"
                            <> unIdentifier typeName
                            <> " :: "
                            <> levelName declared
                            <> "'"
                        )
                    )
        _ -> pure ()
  where
    levelName rank
        | rank == typeRank = "Type"
        | otherwise = "Type " <> Text.pack (show (rank - typeRank))

{- | peel function binders from the declared universe of a datatype until a
sort is reached, returning the index binders and the universe level.
-}
peelIndexTelescope :: Context -> Expression -> Elab ([(Visibility, Identifier, Expression)], UniverseLevel)
peelIndexTelescope ctx expr = go expr []
  where
    go e acc = do
        let w = weakHeadNormalType ctx e
        case w of
            Pi vis p ty codom -> go codom ((vis, p, ty) : acc)
            Universe lvl -> pure (reverse acc, lvl)
            other -> throwError (ExpectedUniverse other)

{- | solve universe level constraints. collects all constraints from the
elaboration state, flattens maximum and successor levels into difference
constraints, and reports inconsistencies such as a type living inside itself.
-}
solveUnivConstraints :: Elab ()
solveUnivConstraints = do
    constraints <- gets univConstraints
    case solveConstraints constraints of
        Left msg -> throwError (UniverseInconsistency msg)
        Right uSubst -> modify (\s -> s{univSubst = uSubst, univSolved = True})

{- | check a list of universe constraints. fails with a message when any
constraint is violated.
-}
checkConstraints :: [UnivConstraint] -> Either Text ()
checkConstraints constraints = void (solveConstraints constraints)

{- | solve constraints into an assignment of numbers to level variables, or
report why no assignment exists.
-}
solveConstraints :: [UnivConstraint] -> Either Text (Map.Map Int Int)
solveConstraints rawConstraints = do
    let normalized = map normalizeConstraint rawConstraints
        vars = collectVars normalized
        constraints = [ULeq TypeLevel (UVar u) | u <- vars] ++ normalized
    branches <- foldM addConstraint [[]] constraints
    checkAnyBranch vars branches
  where
    zeroNode = minBound
    maxBranches = 256

    normalizeConstraint (ULeq l r) = ULeq (normalizeLevel l) (normalizeLevel r)
    normalizeConstraint (ULt l r) = ULt (normalizeLevel l) (normalizeLevel r)

    normalizeLevel level = case level of
        UFixed n -> UFixed n
        UVar u -> UVar u
        UMax l1 l2 -> UMax (normalizeLevel l1) (normalizeLevel l2)
        USucc inner -> case normalizeLevel inner of
            UMax a b -> UMax (normalizeLevel (USucc a)) (normalizeLevel (USucc b))
            normInner -> USucc normInner

    collectVars = Set.toList . Set.fromList . concatMap constraintVars
    constraintVars (ULeq l r) = levelVars l ++ levelVars r
    constraintVars (ULt l r) = levelVars l ++ levelVars r
    levelVars level = case level of
        UFixed _ -> []
        UVar u -> [u]
        UMax l1 l2 -> levelVars l1 ++ levelVars l2
        USucc inner -> levelVars inner

    addConstraint acc constraint = do
        alts <- constraintInequalities constraint
        combineAnd acc alts

    combineOr xs ys
        | length xs + length ys > maxBranches =
            Left "Universe level constraints exceeded branching limit"
        | otherwise = Right (xs ++ ys)

    combineAnd xs ys
        | length xs * length ys > maxBranches =
            Left "Universe level constraints exceeded branching limit"
        | otherwise = Right [x ++ y | x <- xs, y <- ys]

    checkAnyBranch _ [] = Left "Universe level inconsistency"
    checkAnyBranch vars (b : bs) = case checkBranch vars b of
        Right assignment -> Right assignment
        Left err -> case bs of
            [] -> Left err
            _ -> case checkAnyBranch vars bs of
                Right assignment -> Right assignment
                Left _ -> Left err

    checkBranch vars inequalities = do
        mapM_ checkPair inequalities
        let edges = concatMap toEdges inequalities
            nodes = Set.toList (Set.fromList (zeroNode : concat [[from, to] | (from, to, _) <- edges]))
            start = Map.fromList [(node, 0) | node <- nodes]
            rounds = length nodes
            distances = iterate (relax edges) start
            hasNegativeCycle = distances !! rounds /= distances !! (rounds - 1)
        if hasNegativeCycle
            then Left "Universe level constraints contain a negative cycle"
            else
                let negStart = Map.fromList [(node, if node == zeroNode then 0 else 1000000) | node <- nodes]
                    negDist = iterate (relaxNeg edges) negStart !! rounds
                    zeroBase = Map.findWithDefault 0 zeroNode negDist
                    val u = -(Map.findWithDefault 1 u negDist - zeroBase)
                 in Right (Map.fromList [(u, val u) | u <- vars])

    checkPair (left, right, offset) = case (levelValue left, levelValue right) of
        (Just leftValue, Just rightValue)
            | leftValue > rightValue + offset ->
                Left ("Universe level inconsistency: " <> prettyUnivLevel left <> " <= " <> prettyUnivLevel right)
        _ -> Right ()

    constraintInequalities (ULeq left right) = expand left right 0
    constraintInequalities (ULt left right) = expand left right (-1)

    expand left (UMax r1 r2) offset = do
        b1 <- expand left r1 offset
        b2 <- expand left r2 offset
        combineOr b1 b2
    expand (UMax l1 l2) right offset = do
        b1 <- expand l1 right offset
        b2 <- expand l2 right offset
        combineAnd b1 b2
    expand left right offset = Right [[(left, right, offset)]]

    linear level = case level of
        UFixed value -> Just (Nothing, value)
        UVar variable -> Just (Just variable, 0)
        USucc inner -> do
            (variable, offset) <- linear inner
            pure (variable, offset + 1)
        UMax _ _ -> Nothing

    toEdges (left, right, offset) = case (linear left, linear right) of
        (Just (leftVar, leftOffset), Just (rightVar, rightOffset)) ->
            let leftNode = maybe zeroNode id leftVar
                rightNode = maybe zeroNode id rightVar
                weight = rightOffset + offset - leftOffset
             in [(rightNode, leftNode, weight)]
        _ -> []

    relax edges distances =
        foldl
            (\current (from, to, weight) ->
                let candidate = Map.findWithDefault 0 from current + weight
                 in Map.insertWith min to candidate current)
            distances
            edges

    relaxNeg edges distances =
        foldl
            (\current (from, to, weight) ->
                let candidate = Map.findWithDefault 1000000 to current + weight
                 in Map.insertWith min from candidate current)
            distances
            edges

    -- render a universe level for error messages.
    prettyUnivLevel :: UniverseLevel -> Text
    prettyUnivLevel (UFixed n) = Text.pack (show n)
    prettyUnivLevel (UVar u) = "?u" <> Text.pack (show u)
    prettyUnivLevel (UMax l1 l2) = "max(" <> prettyUnivLevel l1 <> "," <> prettyUnivLevel l2 <> ")"
    prettyUnivLevel (USucc l) = "succ(" <> prettyUnivLevel l <> ")"
