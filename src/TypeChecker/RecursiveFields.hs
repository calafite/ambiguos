{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-24
-- modified: 2026-12-24

{- | which values have a size, and which fields of a constructor are smaller than the value it builds.

the only sizes the kernel can justify are those of the recursors: a member of a datatype is a tree,
and its immediate subtrees are the fields whose declared type is the datatype itself or a partner of
its mutual group. a value of a type variable has no size, because a proof that two types are equal
may identify a type of small values with a type of large ones. everything here is therefore read
from declared types, before any match has refined a variable, and a field whose declared type is a
parameter is never a subtree, whatever the parameter is instantiated by.
-}
module TypeChecker.RecursiveFields (
    FieldRole (..),
    Measure (..),
    DataSizes,
    dataSizes,
    datatypeGroup,
    explicitRoles,
    hidesRecursiveField,
    measureOf,
    comparableMeasures,
) where

import AST (Expression (..), Identifier, PrimType (..), Visibility (..))
import Data.Map.Lazy (Map)
import qualified Data.Map.Lazy as Map
import Data.Maybe (mapMaybe)
import Data.Set (Set)
import qualified Data.Set as Set
import TypeChecker.Meta (unfoldApp)
import TypeChecker.Types (Context (..), DataInfo (..), extendContextType, resolveAlias, weakHeadNormalType)

-- | what the recursor of a datatype says of one field of a constructor.
data FieldRole
    = -- | a member of the group, smaller than the value that holds it.
      RecursiveField
    | -- | a function into the datatype, whose results are smaller than the value that holds it.
      RecursiveFunction
    | -- | anything else, about whose size nothing is known.
      UnrelatedField
    deriving (Eq, Show)

-- | the kind of size the values of a declared type have.
data Measure
    = IntegerMeasure
    | DatatypeMeasure !Identifier
    deriving (Eq, Show)

-- | what the declarations of a context say about sizes: the roles of the fields of each constructor, and the datatypes each datatype reaches through its fields.
data DataSizes = DataSizes
    { sizeRoles :: Map Identifier [(Visibility, FieldRole)]
    , sizeReach :: Map Identifier (Set Identifier)
    }

-- | where the type of a field ends: at a datatype directly, at a datatype behind a function, or elsewhere.
data FieldHead
    = DirectHead !Identifier
    | FunctionHead !Identifier
    | NoHead

-- | reads the sizes of every datatype of a context. the tables are lazy, so a check only pays for the datatypes it meets.
dataSizes :: Context -> DataSizes
dataSizes context = DataSizes{sizeRoles = roles, sizeReach = reach}
  where
    heads =
        Map.fromList
            [ (dataName, constructorHeads info)
            | (dataName, info) <- Map.toList (contextData context)
            ]
    constructorHeads info =
        [ (constructor, fieldHeads context declared)
        | (constructor, _) <- dataConstructors info
        , Just declared <- [Map.lookup constructor (contextTypes context)]
        ]
    successors = Map.map (Set.fromList . mapMaybe (headDatatype . snd) . concatMap snd) heads
    reach = Map.mapWithKey (\dataName _ -> reachableFrom successors dataName) successors
    roles =
        Map.fromList
            [ (constructor, [(visibility, fieldRole reach dataName fieldHead) | (visibility, fieldHead) <- fields])
            | (dataName, constructors) <- Map.toList heads
            , (constructor, fields) <- constructors
            ]

-- | a datatype and its partners: the datatypes that its fields lead to and whose fields lead back to it.
datatypeGroup :: DataSizes -> Identifier -> Set Identifier
datatypeGroup sizes name = Set.insert name (Set.filter leadsBack (Map.findWithDefault Set.empty name (sizeReach sizes)))
  where
    leadsBack partner = leadsTo (sizeReach sizes) partner name

-- | the roles of the explicit fields of a constructor, in the order a pattern lists them.
explicitRoles :: DataSizes -> Identifier -> [FieldRole]
explicitRoles sizes constructor = [role | (Explicit, role) <- Map.findWithDefault [] constructor (sizeRoles sizes)]

{- | whether a constructor has a recursive field that a pattern does not show.
a value rebuilt from the fields a pattern shows may then hold another subtree in the hidden one.
-}
hidesRecursiveField :: DataSizes -> Identifier -> Bool
hidesRecursiveField sizes constructor =
    or [visibility /= Explicit && role /= UnrelatedField | (visibility, role) <- Map.findWithDefault [] constructor (sizeRoles sizes)]

{- | the role of a field, given the datatype that declares it.
a direct field counts when the datatype it holds leads back to the one that declares it, which makes
both members of one group. a function field counts only when it returns the declaring datatype.
-}
fieldRole :: Map Identifier (Set Identifier) -> Identifier -> FieldHead -> FieldRole
fieldRole reach owner fieldHead = case fieldHead of
    DirectHead held | held == owner || leadsTo reach held owner -> RecursiveField
    FunctionHead returned | returned == owner -> RecursiveFunction
    _ -> UnrelatedField

-- | whether the fields of one datatype lead to another one.
leadsTo :: Map Identifier (Set Identifier) -> Identifier -> Identifier -> Bool
leadsTo reach from to = Set.member to (Map.findWithDefault Set.empty from reach)

-- | the datatypes a chain of fields leads to from a datatype.
reachableFrom :: Map Identifier (Set Identifier) -> Identifier -> Set Identifier
reachableFrom successors start = grow Set.empty (following start)
  where
    following name = Set.toList (Map.findWithDefault Set.empty name successors)
    grow known pending = case pending of
        [] -> known
        name : rest
            | Set.member name known -> grow known rest
            | otherwise -> grow (Set.insert name known) (following name ++ rest)

-- | the datatype a field ends at, when it ends at one.
headDatatype :: FieldHead -> Maybe Identifier
headDatatype fieldHead = case fieldHead of
    DirectHead name -> Just name
    FunctionHead name -> Just name
    NoHead -> Nothing

-- | the visibility and the head of every argument of a constructor type.
fieldHeads :: Context -> Expression -> [(Visibility, FieldHead)]
fieldHeads context declared = case weakHeadNormalType context declared of
    Pi visibility name domain codomain ->
        (visibility, fieldHeadOf context domain) : fieldHeads (extendContextType name domain context) codomain
    _ -> []

{- | the head of the type of one field.
the type is read through its weak-head form, as strict positivity and the recursor of Lean read it, so
a definition that unfolds to a function or to a datatype counts as what it unfolds to.
-}
fieldHeadOf :: Context -> Expression -> FieldHead
fieldHeadOf context field = case weakHeadNormalType context field of
    Pi _ name domain codomain -> maybe NoHead FunctionHead (resultDatatype (extendContextType name domain context) codomain)
    other -> maybe NoHead DirectHead (datatypeOf context other)

-- | the datatype a function type returns after all its arguments.
resultDatatype :: Context -> Expression -> Maybe Identifier
resultDatatype context result = case weakHeadNormalType context result of
    Pi _ name domain codomain -> resultDatatype (extendContextType name domain context) codomain
    other -> datatypeOf context other

-- | the datatype a type in weak-head form is an application of. a local variable is never one.
datatypeOf :: Context -> Expression -> Maybe Identifier
datatypeOf context ty = case unfoldApp ty of
    (Variable name, _)
        | name `notElem` contextLocals context
        , Map.member (resolveAlias context name) (contextData context) ->
            Just (resolveAlias context name)
    _ -> Nothing

{- | the size the values of a declared type have, if any.
a type variable, a function type, a stuck computation, a quotient and an identity give none.
-}
measureOf :: Context -> Expression -> Maybe Measure
measureOf context ty = case weakHeadNormalType context ty of
    PrimType PTInt -> Just IntegerMeasure
    other -> DatatypeMeasure <$> datatypeOf context other

-- | whether two sizes can be compared: both integers, or members of one group of datatypes.
comparableMeasures :: DataSizes -> Measure -> Measure -> Bool
comparableMeasures sizes left right = case (left, right) of
    (IntegerMeasure, IntegerMeasure) -> True
    (DatatypeMeasure first, DatatypeMeasure second) ->
        first == second || (leadsTo (sizeReach sizes) first second && leadsTo (sizeReach sizes) second first)
    _ -> False
