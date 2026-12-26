{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-25

{- | recursive local functions as definitions of their own.

a core term has no recursion inside, only global definitions call themselves. a local function that calls
itself becomes a global one that takes the variables it captured as its first arguments, and its name stands
for that function at those variables. the result is an ordinary definition, so the core checks its type and
its termination by the rules for all others, and nothing here has to be trusted. two such functions
are equal exactly when they come from one block and captured equal values.
-}
module Core.Lift (
    LocalGroup,
    localGroup,
    groupAt,
    liftedDefinitions,
    replaceMembers,
) where

import AST (Identifier, Visibility (..))
import Core.Syntax (GlobalRef (..), Term (..))
import Core.Term (applyMany, freeIndices, shift, substituteTop)
import Data.Set (Set)
import qualified Data.Set as Set

{- | some local functions that call each other, closed over the variables that they capture.
the types are functions of the captured variables, and the bodies are functions of these and then of the
members, so a group says all there is to know of a block and two groups with the same terms are the same.
-}
data LocalGroup = LocalGroup
    { groupCaptured :: !Int
    , groupTypes :: ![Term]
    , groupBodies :: ![Term]
    }
    deriving (Eq, Show)

{- | closes local functions over what they capture.
the scope lists the types of the variables around the block, innermost first. each member has its type in that
scope and its body in the scope that has all members too, the last one innermost. the result has the captured
variables, outermost first. there is none when the type of a captured variable is not known.
-}
localGroup :: [Maybe Term] -> [(Term, Term)] -> Maybe ([Int], LocalGroup)
localGroup scope members = do
    let count = length members
        types = map fst members
        functions = [foldr (Lambda Explicit) body [shift place 0 memberType | (place, memberType) <- zip [0 ..] types] | (_, body) <- members]
        mentioned = Set.unions (map (freeIndices) (types ++ functions))
        captured = foldl (withTypeOf scope) mentioned [0 .. length scope - 1]
    closedTypes <- traverse (closeOver Pi scope captured) types
    closedBodies <- traverse (closeOver Lambda scope captured) functions
    if count == 0 then Nothing else Just (Set.toDescList captured, LocalGroup (Set.size captured) closedTypes closedBodies)

-- | adds the variables that the type of a captured variable mentions. the places are visited from the innermost one.
withTypeOf :: [Maybe Term] -> Set Int -> Int -> Set Int
withTypeOf scope captured place = case drop place scope of
    Just variableType : _ | Set.member place captured -> Set.union captured (Set.map (+ (place + 1)) (freeIndices variableType))
    _ -> captured

{- | binds the captured variables of a scope around a term and removes the places of the others.
a variable that is not captured does not occur in the term, so any closed term may take its place.
-}
closeOver :: (Visibility -> Term -> Term -> Term) -> [Maybe Term] -> Set Int -> Term -> Maybe Term
closeOver bind scope captured term = foldl step (Just term) (zip [0 ..] scope)
  where
    step closed (place, variableType)
        | Set.member place captured = bind Explicit <$> variableType <*> closed
        | otherwise = substituteTop Void <$> closed

-- | the members of a lifted group at the captured variables, in the scope that the variables are numbered for.
groupAt :: [Identifier] -> [Int] -> [Term]
groupAt names captured = [applyMany (Global (DefinitionRef name)) [(Explicit, Bound place) | place <- captured] | name <- names]

-- | the type and the value of each member of a group under its global name.
liftedDefinitions :: [Identifier] -> LocalGroup -> [(Identifier, Term, Term)]
liftedDefinitions names group = zip3 names (groupTypes group) (map value (groupBodies group))
  where
    captured = groupCaptured group
    members = groupAt names [captured - 1, captured - 2 .. 0]
    value = underLambdas captured (replaceMembers members . dropLambdas (length names))

-- | puts terms in for the innermost variables of a term, the last one for the innermost variable.
replaceMembers :: [Term] -> Term -> Term
replaceMembers members term = foldr replace term (zip [0 ..] members)
  where
    replace (place, member) = substituteTop (shift place 0 member)

-- | changes the body below the given number of functions.
underLambdas :: Int -> (Term -> Term) -> Term -> Term
underLambdas count change term = case term of
    Lambda visibility domain body | count > 0 -> Lambda visibility domain (underLambdas (count - 1) change body)
    _ -> change term

-- | the body below the given number of functions.
dropLambdas :: Int -> Term -> Term
dropLambdas count term = case term of
    Lambda _ _ body | count > 0 -> dropLambdas (count - 1) body
    _ -> term
