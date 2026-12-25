{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-25

{- | which declared parameters of a datatype are parameters of its inductive definition.

a program lists the parameters of a datatype before its kind, but only those that never change are
parameters for the recursor. as in Lean, a parameter must be repeated in the result of every
constructor and in every field that holds a member of the mutual group, and all the members must
begin with the same parameters. the first one that breaks this rule and all those after it are
indices, which a constructor takes as fields, so their types count for its universe.
-}
module TypeChecker.UniformParameters (
    ParameterLimit (..),
    LimitCause (..),
    uniformPrefix,
    uniformPrefixCount,
) where

import AST (Expression, Identifier, Visibility)
import qualified AST
import Data.List (minimumBy)
import qualified Data.Map.Strict as Map
import Data.Ord (comparing)
import qualified Data.Set as Set
import Substitution (freeVariables, freshLocalIdentifier, substitute)
import TypeChecker.Meta (stripLocated, unfoldApp)
import TypeChecker.RecursiveFields (DataSizes, datatypeGroup)
import TypeChecker.Types (Context (..), DataInfo (..), definitionallyEqual, extendContextType, resolveAlias, typeConstructorContext, weakHeadNormalType)

-- | how many leading parameters are fixed, and what ends them.
data ParameterLimit = ParameterLimit
    { limitCount :: !Int
    , limitCause :: !LimitCause
    }
    deriving (Eq, Show)

-- | why the parameters after the fixed ones are indices.
data LimitCause
    = -- | nothing ends them: every declared parameter is fixed.
      EveryParameterFixed
    | -- | a constructor changes the next one in the type it returns.
      ChangedInResult !Identifier
    | -- | a constructor has a field that applies a member of the group to something else.
      ChangedInField !Identifier !Identifier
    | -- | a partner of the group has another parameter there, or none.
      NotSharedWith !Identifier
    deriving (Eq, Show)

-- | the binders of a constructor type, with names that differ from every name in scope.
type Binders = [(Identifier, Expression)]

{- | how many leading parameters every constructor of a datatype repeats in its result.
a match can fix these to any argument, so the core keeps them as parameters, also when a field
changes them. it checks on its own that their types fit when they are not fixed.
-}
uniformPrefixCount :: Context -> Identifier -> DataInfo -> Int
uniformPrefixCount context dataName info = minimum (length params : map limitCount resultLimits)
  where
    params = dataParams info
    resultLimits =
        [ limit
        | not (null params)
        , (constructor, _) <- dataConstructors info
        , Just constructorType <- [Map.lookup constructor (contextTypes context)]
        , limit <- constructorPrefix context Set.empty dataName params constructor constructorType
        ]

{- | the leading parameters of a datatype that never change.
the group has one answer, so the constructors of every member are read, and the first of the
shortest limits is returned.
-}
uniformPrefix :: DataSizes -> Context -> Identifier -> DataInfo -> ParameterLimit
uniformPrefix sizes context dataName info
    | null (dataParams info) = unlimited
    | otherwise = minimumBy (comparing limitCount) (unlimited : map shared partners ++ concatMap constructorLimits ((dataName, info) : partners))
  where
    unlimited = ParameterLimit (length (dataParams info)) EveryParameterFixed
    group = datatypeGroup sizes dataName
    partners = [(name, partner) | name <- Set.toAscList (Set.delete dataName group), Just partner <- [Map.lookup name (contextData context)]]
    shared (name, partner) = ParameterLimit (sharedPrefix context (dataParams info) (dataParams partner)) (NotSharedWith name)
    constructorLimits (owner, declared) =
        concat [constructorPrefix context group owner (dataParams declared) constructor constructorType | (constructor, _) <- dataConstructors declared, Just constructorType <- [Map.lookup constructor (contextTypes context)]]

-- | how many leading parameters two telescopes have in common, up to the names of the parameters.
sharedPrefix :: Context -> [(Visibility, Identifier, Expression)] -> [(Visibility, Identifier, Expression)] -> Int
sharedPrefix initialContext = go initialContext 0
  where
    go context count ((_, leftName, leftDomain) : left) ((_, rightName, rightDomain) : right)
        | definitionallyEqual context leftDomain rightDomain =
            go (extendContextType leftName leftDomain context) (count + 1) left [(visibility, name, substitute rightName (AST.Variable leftName) domain) | (visibility, name, domain) <- right]
    go _ count _ _ = count

{- | the limits that one constructor sets: what its result repeats, and for each field that holds a
member of the group how many of those parameters the field repeats. the fields are read in the
order of the constructor, and their types are read as strict positivity reads them.
-}
constructorPrefix :: Context -> Set.Set Identifier -> Identifier -> [(Visibility, Identifier, Expression)] -> Identifier -> Expression -> [ParameterLimit]
constructorPrefix context group dataName params constructor conType =
    ParameterLimit repeated (ChangedInResult constructor) : [ParameterLimit (fieldPrefix arguments) (ChangedInField constructor held) | (held, arguments) <- concatMap (heldMember . snd) (drop repeated binders)]
  where
    used =
        Set.unions
            ( Map.keysSet (contextTypes context)
                : freeVariables conType
                : Set.fromList [parameter | (_, parameter, _) <- params]
                : [freeVariables domain | (_, _, domain) <- params]
            )
    (scope, scopeNames, binders, returned) = peelBinders context used [] conType
    (returnedHead, returnedArguments) = unfoldApp (headForm scope returned)
    repeated
        | returnedHead /= AST.Variable dataName || length returnedArguments < length params = 0
        | otherwise = matchingPrefix scope params binders (map snd returnedArguments)
    fieldPrefix arguments = length (takeWhile id (zipWith isParameter (take repeated binders) arguments))
    isParameter (name, _) argument = stripLocated (headForm scope argument) == AST.Variable name
    heldMember field =
        let (fieldScope, _, _, result) = peelBinders scope scopeNames [] field
         in case unfoldApp (headForm fieldScope result) of
                (AST.Variable name, arguments) | Set.member (resolveAlias context name) group -> [(resolveAlias context name, map snd arguments)]
                _ -> []

-- | the binders of a product, opened with names that are not in use, and what they return.
peelBinders :: Context -> Set.Set Identifier -> Binders -> Expression -> (Context, Set.Set Identifier, Binders, Expression)
peelBinders context used opened expression = case weakHeadNormalType context expression of
    AST.Pi _ binder domain codomain ->
        let name = freshLocalIdentifier (if binder == AST.Identifier "_" then AST.Identifier "_p" else binder) used
         in peelBinders (extendContextType name domain context) (Set.insert name used) (opened ++ [(name, domain)]) (substitute binder (AST.Variable name) codomain)
    other -> (context, used, opened, other)

-- | how many leading arguments of a result are the binders of the constructor in their order, each with the type of the parameter.
matchingPrefix :: Context -> [(Visibility, Identifier, Expression)] -> Binders -> [Expression] -> Int
matchingPrefix context = go 0
  where
    go count ((_, parameter, domain) : params) ((name, binderDomain) : binders) (argument : arguments)
        | definitionallyEqual context domain binderDomain
        , stripLocated (headForm context argument) == AST.Variable name =
            go (count + 1 :: Int) [(visibility, later, substitute parameter (AST.Variable name) laterDomain) | (visibility, later, laterDomain) <- params] binders arguments
    go count _ _ _ = count

-- | the weak head form of a type in a context where a datatype has its kind as its type.
headForm :: Context -> Expression -> Expression
headForm context = weakHeadNormalType (typeConstructorContext context)
