{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-25

{- | how a match on an equation is made from simpler matches.

the eliminator of an equation puts the left end in the place of the right one, so it can only read a
match whose right end is a variable. any other match is written with it here: an equation with a
variable on the left is turned round, one between two values of the same constructor gives the equations
between their fields, and one between two different constructors has no proof. these are ordinary terms
built from the eliminator, and nothing here is trusted: the core checks each of them like any other.
-}
module Core.IndexEquation (
    Equation (..),
    ConstructorShape (..),
    equationType,
    reflexivityMatch,
    simplerMatch,
) where

import AST (CaseBranch (..), Expression (..), GuardedRhs (..), Identifier (..), Literal (..), Pattern (..), Visibility (..))
import Data.Set (Set)
import qualified Data.Set as Set
import Substitution (alphaEquivalent, freshLocalIdentifier, freshLocalIdentifiers, substitute)

-- | a proof that two values of a type are equal.
data Equation = Equation
    { equationDomain :: !Expression
    , equationLeft :: !Expression
    , equationRight :: !Expression
    , equationProof :: !Expression
    }
    deriving (Eq, Show)

-- | the declared type of a constructor and the number of its arguments that are parameters of the datatype.
data ConstructorShape = ConstructorShape
    { shapeType :: !Expression
    , shapeParameters :: !Int
    }

-- | the proposition that an equation proves.
equationType :: Equation -> Expression
equationType equation = applied Identity [equationDomain equation, equationLeft equation, equationRight equation]

-- | a match on a proof of an equation whose one branch has a body.
reflexivityMatch :: Expression -> Expression -> Expression
reflexivityMatch proof body = Case proof Nothing [CaseBranch (PatCon (Identifier "Refl") []) [GuardedRhs [] body] []]

{- | a match that does the same as a match on an equation and is closer to the eliminator, if there is one.
the first argument gives the shape of a constructor, the second the variables that a match may replace,
and the third every name in scope. both ends are in weak head normal form. the equations between fields
are matched one below the other, since one of them may be impossible only after the ones before it.
-}
simplerMatch :: (Identifier -> Maybe ConstructorShape) -> Set Identifier -> Set Identifier -> Equation -> [CaseBranch] -> Maybe Expression
simplerMatch shapeOf replaceable names equation branches
    | isReplaceable left
    , not (isReplaceable right) =
        Just (matchOn (flipped names equation))
    | Literal leftLiteral <- left
    , Literal rightLiteral <- right
    , differ leftLiteral rightLiteral =
        Just (Case (refuted names (PatLit leftLiteral) equation) Nothing [])
    | Just (leftName, leftArguments, shape) <- constructed left
    , Just (rightName, rightArguments, _) <- constructed right =
        if leftName == rightName
            then inFields (fieldEquations names leftName shape leftArguments rightArguments equation)
            else Just (Case (refuted names (PatCon leftName (fieldPatterns names shape leftArguments Nothing)) equation) Nothing [])
    | otherwise = Nothing
  where
    left = equationLeft equation
    right = equationRight equation
    matchOn proof = Case proof Nothing branches
    constructed term = case spine term of
        (Variable name, arguments) -> (,,) name arguments <$> shapeOf name
        _ -> Nothing
    isReplaceable end = case end of
        Variable name -> Set.member name replaceable
        _ -> False
    inFields equations = case reverse equations of
        [] -> Nothing
        final : earlier -> Just (foldl (flip reflexivityMatch) (matchOn final) earlier)

-- | two literals that a match can tell apart. floats are left out, since equal ones may differ as literals.
differ :: Literal -> Literal -> Bool
differ left right = case (left, right) of
    (LitInt leftValue, LitInt rightValue) -> leftValue /= rightValue
    (LitChar leftValue, LitChar rightValue) -> leftValue /= rightValue
    _ -> False

-- | the proof of an equation turned round.
flipped :: Set Identifier -> Equation -> Expression
flipped names equation = eliminated names equation motive (applied Reflexivity [equationDomain equation, equationLeft equation])
  where
    motive end = applied Identity [equationDomain equation, end, equationLeft equation]

{- | a proof of the empty type from an equation whose left end fits a pattern that the right end does not fit.
the motive is a true proposition at the left end and the empty type at every other value.
-}
refuted :: Set Identifier -> Pattern -> Equation -> Expression
refuted names pattern equation = eliminated (Set.insert unused names) equation motive (Lambda Explicit unused (Just VoidType) (Variable unused))
  where
    unused = freshLocalIdentifier (Identifier "_v") names
    motive end = Case end Nothing [CaseBranch pattern [GuardedRhs [] (Pi Explicit unused VoidType VoidType)] [], CaseBranch PatWild [GuardedRhs [] VoidType] []]

{- | the proofs that the fields of two values of one constructor are equal, for the fields that differ.
each is read off the equation between the values by a function that takes the field out. fields that agree
need no equation, and leaving them out keeps the terms short.
-}
fieldEquations :: Set Identifier -> Identifier -> ConstructorShape -> [(Visibility, Expression)] -> [(Visibility, Expression)] -> Equation -> [Expression]
fieldEquations names constructor shape leftArguments rightArguments equation =
    [ eliminated (Set.insert taken names) equation (motive position domain field) (applied Reflexivity [domain, field])
    | (position, domain, (_, field), (_, other)) <- drop (shapeParameters shape) (zip4 [0 :: Int ..] (argumentDomains (shapeType shape) leftArguments) leftArguments rightArguments)
    , not (alphaEquivalent field other)
    ]
  where
    zip4 positions domains lefts rights = [(position, domain, left, right) | ((position, domain), (left, right)) <- zip (zip positions domains) (zip lefts rights)]
    taken = freshLocalIdentifier (Identifier "_field") names
    motive position domain field end =
        applied Identity [domain, field, Case end Nothing [CaseBranch (PatCon constructor (fieldPatterns names shape leftArguments (Just (position, taken)))) [GuardedRhs [] (Variable taken)] [], CaseBranch PatWild [GuardedRhs [] field] []]]

{- | the patterns for the fields of a constructor, with a name for the argument at one position, if any.
the hidden fields of a pattern are named all or not at all, since their names are read in order.
-}
fieldPatterns :: Set Identifier -> ConstructorShape -> [(Visibility, Expression)] -> Maybe (Int, Identifier) -> [Pattern]
fieldPatterns names shape arguments named = concat (zipWith pattern [0 ..] (drop (shapeParameters shape) arguments))
  where
    pattern position (visibility, _) = case (visibility, named) of
        (Explicit, Just (wanted, name)) | wanted == position + shapeParameters shape -> [PatVar name]
        (Explicit, _) -> [PatWild]
        (_, Just (wanted, name)) -> [PatHidden (if wanted == position + shapeParameters shape then name else other) | other <- take 1 (drop position (others name))]
        (_, Nothing) -> []
    others name = freshLocalIdentifiers (map (const (Identifier "_other")) arguments) (Set.insert name names)

-- | the types that a function type gives to the arguments of an application.
argumentDomains :: Expression -> [(Visibility, Expression)] -> [Expression]
argumentDomains functionType arguments = case (functionType, arguments) of
    (Located _ inner, _) -> argumentDomains inner arguments
    (Pi _ name domain codomain, (_, argument) : rest) -> domain : argumentDomains (substitute name argument codomain) rest
    _ -> []

{- | the eliminator of an equation at a motive that depends on the right end alone, with the proof at the left end.
the motive is given as a function of the right end, which is a variable there.
-}
eliminated :: Set Identifier -> Equation -> (Expression -> Expression) -> Expression -> Expression
eliminated names equation motive base =
    applied J [equationDomain equation, equationLeft equation, Lambda Explicit end (Just (equationDomain equation)) (Lambda Explicit proof (Just (equationType equation{equationRight = Variable end})) (motive (Variable end))), base, equationRight equation, equationProof equation]
  where
    end = freshLocalIdentifier (Identifier "_end") names
    proof = freshLocalIdentifier (Identifier "_proof") (Set.insert end names)

-- | a function applied to explicit arguments.
applied :: Expression -> [Expression] -> Expression
applied = foldl (Application Explicit)

-- | the head of an application and its arguments in order.
spine :: Expression -> (Expression, [(Visibility, Expression)])
spine expression = case expression of
    Located _ inner -> spine inner
    Application visibility function argument -> let (function', arguments) = spine function in (function', arguments ++ [(visibility, argument)])
    _ -> (expression, [])
