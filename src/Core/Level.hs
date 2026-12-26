-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-26
module Core.Level
    ( Level (..)
    , LevelError (..)
    , levelEquivalent
    , levelAtMost
    , levelEquivalentChecked
    , levelAtMostChecked
    , levelIsZero
    , levelNeverZero
    , instantiateLevel
    , levelParameters
    , levelNumeral
    ) where

import AST (Identifier)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Numeric.Natural (Natural)

-- | a universe level, possibly depending on a named parameter.
data Level
    = LevelZero
    | LevelNumeral !Natural
    | LevelSucc !Level
    | LevelMax !Level !Level
    | LevelIMax !Level !Level
    | LevelParameter !Identifier
    deriving (Eq, Ord, Show)

-- | the comparison could not be decided within the guard limit.
data LevelError = LevelDecisionLimit
    deriving (Eq, Show)

-- | a maximum of a constant and parameter offsets.
data Bound = Bound !Integer !(Map.Map Identifier Integer)

-- | evaluate a closed universe level as a numeral.
levelNumeral :: Level -> Maybe Integer
levelNumeral level = case level of
    LevelZero -> Just 0
    LevelNumeral numeral -> Just (toInteger numeral)
    LevelSucc inner -> (+ 1) <$> levelNumeral inner
    LevelMax left right -> max <$> levelNumeral left <*> levelNumeral right
    LevelIMax left right -> do
        leftValue <- levelNumeral left
        rightValue <- levelNumeral right
        pure (if rightValue == 0 then 0 else max leftValue rightValue)
    LevelParameter _ -> Nothing

-- | collect the parameters mentioned by a level.
levelParameters :: Level -> Set.Set Identifier
levelParameters level = case level of
    LevelZero -> Set.empty
    LevelNumeral _ -> Set.empty
    LevelSucc inner -> levelParameters inner
    LevelMax left right -> Set.union (levelParameters left) (levelParameters right)
    LevelIMax left right -> Set.union (levelParameters left) (levelParameters right)
    LevelParameter name -> Set.singleton name

-- | collect parameters that can decide an imax branch.
guardParameters :: Level -> Set.Set Identifier
guardParameters level = case level of
    LevelZero -> Set.empty
    LevelNumeral _ -> Set.empty
    LevelSucc inner -> guardParameters inner
    LevelMax left right -> Set.union (guardParameters left) (guardParameters right)
    LevelIMax left right -> Set.union (guardParameters left) (levelParameters right)
    LevelParameter _ -> Set.empty

-- | collect the guards shared by both sides of a comparison.
comparisonGuards :: Level -> Level -> Set.Set Identifier
comparisonGuards left right = Set.union (guardParameters left) (guardParameters right)

-- | the largest number of independent guards a comparison may enumerate.
guardLimit :: Int
guardLimit = 12

-- | interpret a level on a region with fixed zero and positive parameters.
boundUnder :: Set.Set Identifier -> Set.Set Identifier -> Level -> Bound
boundUnder zeros positives level = case level of
    LevelZero -> Bound 0 Map.empty
    LevelNumeral numeral -> Bound (toInteger numeral) Map.empty
    LevelSucc inner -> case boundUnder zeros positives inner of
        Bound constant offsets -> Bound (constant + 1) (Map.map (+ 1) offsets)
    LevelMax left right -> joinBounds (boundUnder zeros positives left) (boundUnder zeros positives right)
    LevelIMax left right ->
        let result = boundUnder zeros positives right
         in if boundZero result then Bound 0 Map.empty else joinBounds (boundUnder zeros positives left) result
    LevelParameter name
        | Set.member name zeros -> Bound 0 Map.empty
        | Set.member name positives -> Bound 1 (Map.singleton name 0)
        | otherwise -> Bound 0 (Map.singleton name 0)

-- | take the maximum of two bounds.
joinBounds :: Bound -> Bound -> Bound
joinBounds (Bound left leftOffsets) (Bound right rightOffsets) =
    Bound (max left right) (Map.unionWith max leftOffsets rightOffsets)

-- | decide whether a bound is identically zero on its region.
boundZero :: Bound -> Bool
boundZero (Bound constant offsets) = constant == 0 && Map.null offsets

-- | decide whether one bound is covered by another over the region.
covered :: Set.Set Identifier -> Bound -> Bound -> Bool
covered positives (Bound constant offsets) (Bound limit limits) =
    constant <= maximum (limit : [offset + if Set.member name positives then 1 else 0 | (name, offset) <- Map.toList limits])
        && all coveredOffset (Map.toList offsets)
  where
    -- | compare the offset of one parameter against its matching bound.
    coveredOffset (name, offset) = maybe False (offset <=) (Map.lookup name limits)

{- | decide order under all assignments, refusing comparisons with too many guards.
every assignment belongs to exactly one region determined by which guard parameters
are zero. within a region every imax chooses the same branch, leaving a maximum of
a constant and independent parameter offsets. comparing those offsets and the least
possible constant is necessary and sufficient, since any parameter can grow without
bound. there are at most 4096 regions; beyond twelve guards the answer is false,
which refuses a potentially valid comparison but never accepts a false one.
-}
levelAtMost :: Level -> Level -> Bool
levelAtMost left right
    | Set.size guards > guardLimit = False
    | otherwise = all holds (Set.toList (Set.powerSet guards))
  where
    guards = comparisonGuards left right
    -- | check one region of the parameter space.
    holds zeros =
        let positives = Set.difference guards zeros
         in covered positives (boundUnder zeros positives left) (boundUnder zeros positives right)

-- | decide equality under all assignments, refusing when the work limit is reached.
levelEquivalent :: Level -> Level -> Bool
levelEquivalent left right = left == right || (levelAtMost left right && levelAtMost right left)

-- | decide an order or report that the comparison limit was reached.
levelAtMostChecked :: Level -> Level -> Either LevelError Bool
levelAtMostChecked left right
    | Set.size (comparisonGuards left right) > guardLimit = Left LevelDecisionLimit
    | otherwise = Right (levelAtMost left right)

-- | decide equality or report that the comparison limit was reached.
levelEquivalentChecked :: Level -> Level -> Either LevelError Bool
levelEquivalentChecked left right
    | left == right = Right True
    | otherwise = do
        forward <- levelAtMostChecked left right
        if forward then levelAtMostChecked right left else Right False

-- | decide whether every assignment makes a level zero.
levelIsZero :: Level -> Bool
levelIsZero level = case level of
    LevelZero -> True
    LevelNumeral numeral -> numeral == 0
    LevelSucc _ -> False
    LevelMax left right -> levelIsZero left && levelIsZero right
    LevelIMax _ right -> levelIsZero right
    LevelParameter _ -> False

-- | decide whether every assignment makes a level positive.
levelNeverZero :: Level -> Bool
levelNeverZero level = case level of
    LevelZero -> False
    LevelNumeral numeral -> numeral /= 0
    LevelSucc _ -> True
    LevelMax left right -> levelNeverZero left || levelNeverZero right
    LevelIMax _ right -> levelNeverZero right
    LevelParameter _ -> False

-- | replace parameters simultaneously, leaving other parameters unchanged.
instantiateLevel :: Map.Map Identifier Level -> Level -> Level
instantiateLevel levels level = case level of
    LevelZero -> LevelZero
    LevelNumeral numeral -> LevelNumeral numeral
    LevelSucc inner -> LevelSucc (instantiateLevel levels inner)
    LevelMax left right -> LevelMax (instantiateLevel levels left) (instantiateLevel levels right)
    LevelIMax left right -> LevelIMax (instantiateLevel levels left) (instantiateLevel levels right)
    LevelParameter name -> Map.findWithDefault level name levels
