-- author: Walter Linhares
-- created: 2026-12-24
-- modified: 2026-12-24

{- | the criteria that turn facts about the sizes of arguments into termination.

nothing here knows what a size is. a relation says that an argument of a call is smaller than, or not
larger than, a parameter of the caller, and the two criteria answer whether such facts leave room for
an infinite chain of calls. whether a fact is true is the business of the module that reads the
program.
-}
module TypeChecker.SizeChange (
    SizeRelation (..),
    SizeMatrix,
    sizeMatrix,
    relationsAtSamePositions,
    withoutLexicographicOrder,
    loopsWithoutDecrease,
    makesSmaller,
) where

import AST (Identifier)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

-- | how an argument compares with a parameter of the caller.
data SizeRelation
    = StrictlySmaller
    | NotLarger
    deriving (Eq, Ord, Show)

-- | the relations one call gives, from the parameters of the caller to the parameters of the callee.
data SizeMatrix = SizeMatrix !Int !Int !(Map.Map (Int, Int) SizeRelation)
    deriving (Eq, Ord)

-- | builds the matrix of a call from the number of parameters on each side and the relations known.
sizeMatrix :: Int -> Int -> [((Int, Int), SizeRelation)] -> SizeMatrix
sizeMatrix rows columns entries = SizeMatrix rows columns (Map.fromListWith bestRelation entries)

-- | the stronger of two relations that both hold.
bestRelation :: SizeRelation -> SizeRelation -> SizeRelation
bestRelation = min

-- | the relation of each argument of a call to the parameter of the caller at the same position.
relationsAtSamePositions :: SizeMatrix -> [Maybe SizeRelation]
relationsAtSamePositions (SizeMatrix rows columns entries) =
    [Map.lookup (position, position) entries | position <- [0 .. min rows columns - 1]]

{- | the calls of one function that decrease in no lexicographic order of its positions.
a position that no call makes larger and that some call makes smaller can always come first, because
the calls it makes smaller are then settled and leaving them out never spoils another position. so
positions are taken for as long as one qualifies, and the calls that remain are the answer, which is
empty when the function terminates.
-}
withoutLexicographicOrder :: (call -> [Maybe SizeRelation]) -> [call] -> [call]
withoutLexicographicOrder relationsOf calls = case filter descends [0 .. maximum (0 : map (length . relationsOf) calls) - 1] of
    position : _ -> withoutLexicographicOrder relationsOf (filter ((/= Just StrictlySmaller) . relationAt position) calls)
    [] -> calls
  where
    relationAt position call = case drop position (relationsOf call) of
        relation : _ -> relation
        [] -> Nothing
    descends position =
        let relations = map (relationAt position) calls
         in Nothing `notElem` relations && Just StrictlySmaller `elem` relations

{- | the functions of a group that may call themselves for ever, by the size-change principle.
the matrices are closed under composition, and a function is listed when one of its loops repeats
itself without making any parameter smaller.
-}
loopsWithoutDecrease :: [(Identifier, Identifier, SizeMatrix)] -> Set.Set Identifier
loopsWithoutDecrease edges =
    Set.fromList
        [ source
        | (source, target, matrix) <- Set.toList (closeEdges (Set.fromList edges))
        , source == target
        , composeMatrix matrix matrix == matrix
        , not (hasDecrease matrix)
        ]

-- | whether a call gives at least one argument that is smaller than a parameter of the caller.
makesSmaller :: SizeMatrix -> Bool
makesSmaller (SizeMatrix _ _ entries) = StrictlySmaller `elem` Map.elems entries

-- | whether some parameter gets smaller every time a loop is taken.
hasDecrease :: SizeMatrix -> Bool
hasDecrease (SizeMatrix rows _ entries) =
    any (\position -> Map.lookup (position, position) entries == Just StrictlySmaller) [0 .. rows - 1]

-- | the relations of two calls made one after the other. a parameter that nothing relates is left out.
composeMatrix :: SizeMatrix -> SizeMatrix -> SizeMatrix
composeMatrix (SizeMatrix rows _ first) (SizeMatrix _ columns second) =
    sizeMatrix
        rows
        columns
        [ ((origin, position), bestRelation left right)
        | ((origin, middle), left) <- Map.toList first
        , ((middle', position), right) <- Map.toList second
        , middle == middle'
        ]

-- | every call the edges allow, however many steps it takes.
closeEdges :: Set.Set (Identifier, Identifier, SizeMatrix) -> Set.Set (Identifier, Identifier, SizeMatrix)
closeEdges current
    | Set.size next == Set.size current = current
    | otherwise = closeEdges next
  where
    edges = Set.toList current
    composed =
        [ (source, target, composeMatrix first second)
        | (source, middle, first) <- edges
        , (middle', target, second) <- edges
        , middle == middle'
        ]
    next = Set.union current (Set.fromList composed)
