{-# LANGUAGE OverloadedStrings #-}

module TypeChecker.Universe
    ( freshUnivVar
    , addUnivConstraint
    , extractUniverseLevel
    , universeLevelToInt
    , checkConstructorUniverse
    , peelIndexTelescope
    , solveUnivConstraints
    , checkConstraints
    ) where

import AST
    ( Expression (..)
    , Identifier (..)
    , UniverseLevel (..)
    , Visibility (..)
    )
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

freshUnivVar :: Elab Int
freshUnivVar = do
    idx <- gets nextUnivVar
    modify (\s -> s{nextUnivVar = idx + 1})
    pure idx

addUnivConstraint :: UnivConstraint -> Elab ()
addUnivConstraint c = modify (\s -> s{univConstraints = c : univConstraints s})

extractUniverseLevel :: Context -> Expression -> Elab Int
extractUniverseLevel context expr = do
    z <- zonk expr
    let w = weakHeadNormalType context z
    case w of
        Universe lvl -> pure (levelToInt lvl)
        MetaVar i -> do
            solvePattern context i [] (Universe (UFixed (-1)))
            pure (-1)
        Pi _ _ _ codom -> extractUniverseLevel context codom
        -- For other type expressions (e.g. `Pair a b`), the universe level is
        -- determined by checking the kind of the expression.  Data type
        -- applications like `Pair a b` live at universe level -1 (i.e. Type).
        _ -> pure (-1)
  where
    levelToInt = universeLevelToInt

universeLevelToInt :: UniverseLevel -> Int
universeLevelToInt level = case level of
    UFixed n -> n
    UVar _ -> -1
    UMax l1 l2 -> max (universeLevelToInt l1) (universeLevelToInt l2)
    USucc l -> universeLevelToInt l + 1

-- | A constructor may only store fields that live in the universe of the type
-- it constructs; otherwise a small type could contain a larger universe.
checkConstructorUniverse :: Context -> Identifier -> Identifier -> UniverseLevel -> Expression -> Elab ()
checkConstructorUniverse context typeName constructorName declaredLevel constructorUniverse = do
    constructorLevel <- extractUniverseLevel context constructorUniverse
    let declared = universeLevelToInt declaredLevel
    if constructorLevel > declared
        then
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
        else pure ()
  where
    levelName (-1) = "Type"
    levelName n = "Type " <> Text.pack (show n)

-- | Peel Pi binders from a data's declared universe until reaching `Universe lvl`,
-- returning the index binders and the universe level.
peelIndexTelescope :: Context -> Expression -> Elab ([(Visibility, Identifier, Expression)], UniverseLevel)
peelIndexTelescope ctx expr = go expr []
  where
    go e acc = do
        let w = weakHeadNormalType ctx e
        case w of
            Pi vis p ty codom -> go codom ((vis, p, ty) : acc)
            Universe lvl -> pure (reverse acc, lvl)
            other -> throwError (ExpectedUniverse other)

-- | Solve universe level constraints. Collects all constraints from the
-- elaboration state, flattens UMax/USucc into difference constraints, and
-- checks for inconsistencies (e.g., Type : Type would create 0 <= -1).
solveUnivConstraints :: Elab ()
solveUnivConstraints = do
    constraints <- gets univConstraints
    case checkConstraints constraints of
        Left msg -> throwError (UniverseInconsistency msg)
        Right () -> pure ()

-- | Check a list of universe constraints. Returns Left with an error message
-- if any constraint is violated.
checkConstraints :: [UnivConstraint] -> Either Text ()
checkConstraints constraints = do
    mapM_ checkFixed constraints
    let inequalities = concatMap constraintInequalities constraints
        edges = concatMap toEdges inequalities
        nodes = Set.toList (Set.fromList (zeroNode : concat [[from, to] | (from, to, _) <- edges]))
        start = Map.fromList [(node, 0) | node <- nodes]
        rounds = length nodes
        distances = iterate (relax edges) start
        hasNegativeCycle = distances !! rounds /= distances !! (rounds - 1)
    if hasNegativeCycle
        then Left "Universe level constraints contain a negative cycle"
        else Right ()
  where
    zeroNode = minBound
    checkFixed constraint = mapM_ checkPair (constraintInequalities constraint)
    checkPair (left, right, offset) = case (levelValue left, levelValue right) of
        (Just leftValue, Just rightValue)
            | leftValue > rightValue + offset ->
                Left ("Universe level inconsistency: " <> prettyUnivLevel left <> " <= " <> prettyUnivLevel right)
        _ -> Right ()

    constraintInequalities (ULeq left right) = expand left right 0
    constraintInequalities (ULt left right) = expand left right (-1)

    expand (UMax left right) target offset =
        expand left target offset ++ expand right target offset
    expand _ (UMax _ _) _ = []
    expand left right offset = [(left, right, offset)]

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

    -- | Compute the integer value of a universe level, if fully determined.
    levelValue :: UniverseLevel -> Maybe Int
    levelValue (UFixed n) = Just n
    levelValue (UVar _) = Nothing
    levelValue (UMax l1 l2) = max <$> levelValue l1 <*> levelValue l2
    levelValue (USucc l) = (+1) <$> levelValue l

    -- | Pretty-print a universe level for error messages.
    prettyUnivLevel :: UniverseLevel -> Text
    prettyUnivLevel (UFixed n) = Text.pack (show n)
    prettyUnivLevel (UVar u) = "?u" <> Text.pack (show u)
    prettyUnivLevel (UMax l1 l2) = "max(" <> prettyUnivLevel l1 <> "," <> prettyUnivLevel l2 <> ")"
    prettyUnivLevel (USucc l) = "succ(" <> prettyUnivLevel l <> ")"
