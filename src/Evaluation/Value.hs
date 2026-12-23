{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-29
-- modified: 2026-12-23

module Evaluation.Value (
    Environment,
    Closure (..),
    Value (..),
    Neutral (..),
    emptyEnvironment,
    environmentEntries,
    environmentNames,
    environmentFromList,
    environmentLookup,
    environmentUnion,
    insertVar,
    deleteVar,
    lookupVar,
    castErasureKey,
    erasingCasts,
    castsAreErased,
    unwrapGlued,
) where

import AST (BindingKey, CaseBranch (..), Expression (..), Identifier (..), Literal (..), PrimOp (..), PrimType (..), QuotientConstant, UniverseLevel (..), Visibility (..), bindingKey, identifierForBindingKey, isSourceIdentifier)
import qualified Data.Map.Lazy as Map
import Data.Set (Set)
import qualified Data.Set as Set

newtype Environment = Environment (Map.Map BindingKey Value)
    deriving (Eq, Show)

-- | a closure pairs an un-evaluated expression body with its lexical environment.
data Closure = Closure
    { closureParam :: !Identifier
    , closureBody :: !Expression
    , closureEnv :: Environment
    }
    deriving (Eq, Show)

-- | semantic values in the domain of interpretation.
data Value
    = VUniverse UniverseLevel
    | VPi !Visibility !Identifier !Value !Closure
    | VLambda !Visibility !Identifier !(Maybe Value) !Closure
    | VCon !Identifier ![(Visibility, Value)]
    | VId !Value !Value !Value
    | VRefl !Value !Value
    | VVoidType
    | VPrimType !PrimType
    | VLit !Literal
    | VPrimOp !PrimOp ![Value]
    | VHole !(Maybe Identifier)
    | VMetaVar !Int
    | VPrimIdentity ![Value]
    | VPrimReflexivity ![Value]
    | VPrimJ ![Value]
    | VPrimAbort ![Value]
    | VPrimQuotient !QuotientConstant ![Value]
    | VNeutral !Neutral
    | VGlued !Neutral Value
    deriving (Eq, Show)

-- | neutral terms: computations blocked on an unknown variable or unsolved hole.
data Neutral
    = NVar !Identifier
    | NLevel !Int
    | NMetaVar !Int
    | NHole !(Maybe Identifier)
    | NApp !Neutral !Visibility !Value
    | NCase !Neutral ![CaseBranch] !Environment
    | NJ !Value !Value !Value !Value !Value !Neutral
    | NQuotLift !Value !Value !Value !Value !Value !Neutral
    | NAbort !Value !Neutral
    | NStuck !Value
    | NPrimOp !PrimOp ![Value]
    | NByRun Value
    deriving (Eq, Show)

-- | creates an empty lexical environment for expression evaluation.
emptyEnvironment :: Environment
emptyEnvironment = Environment Map.empty

-- | returns environment bindings with their display names restored.
environmentEntries :: Environment -> [(Identifier, Value)]
environmentEntries (Environment bindings) =
    [(identifierForBindingKey key, value) | (key, value) <- Map.toList bindings]

-- | returns the display identifiers for every typed environment key.
environmentNames :: Environment -> Set Identifier
environmentNames = Set.fromList . map fst . environmentEntries

-- | builds an environment by assigning each identifier its typed key.
environmentFromList :: [(Identifier, Value)] -> Environment
environmentFromList entries =
    Environment (Map.fromList [(bindingKey name, value) | (name, value) <- entries])

-- | looks up a typed binding without creating a neutral variable on a miss.
environmentLookup :: Identifier -> Environment -> Maybe Value
environmentLookup name (Environment bindings) =
    Map.lookup (bindingKey name) bindings

-- | unions environments with bindings from the left side taking precedence.
environmentUnion :: Environment -> Environment -> Environment
environmentUnion (Environment left) (Environment right) =
    Environment (Map.union left right)

-- | inserts a binding by local id or unresolved global spelling.
insertVar :: Identifier -> Value -> Environment -> Environment
insertVar name value (Environment bindings) =
    Environment (Map.insert (bindingKey name) value bindings)

-- | removes a binding by local id or unresolved global spelling.
deleteVar :: Identifier -> Environment -> Environment
deleteVar name (Environment bindings) =
    Environment (Map.delete (bindingKey name) bindings)

{- | looks up a local or global variable without conflating local ids with builtins.
constructor shortcuts apply only to unresolved source names; missing ordinary
variables remain neutral so evaluation can proceed under binders.
-}
lookupVar :: Identifier -> Environment -> Value
lookupVar ident (Environment env) =
    case ident of
        Identifier "[]" | isSourceIdentifier ident -> VCon ident []
        Identifier ":" | isSourceIdentifier ident -> VCon ident []
        _ -> case Map.lookup (bindingKey ident) env of
            Just val -> val
            Nothing -> VNeutral (NVar ident)

{- | the reserved name whose presence in an environment makes evaluation erase identity casts.
no source text can spell it, so a program cannot bind or read it.
-}
castErasureKey :: Identifier
castErasureKey = Identifier "run#erase-casts"

{- | marks an environment as the environment of a run.
a run erases identity casts as compiled code and Lean's evaluator do, while the environment of
the checker never carries the mark, so conversion keeps a cast along an assumed proof stuck.
-}
erasingCasts :: Environment -> Environment
erasingCasts = insertVar castErasureKey (VLit (LitInt 0))

-- | tells whether an environment is the environment of a run.
castsAreErased :: Environment -> Bool
castsAreErased env = maybe False (const True) (environmentLookup castErasureKey env)

{- | unwraps outer glued layers to inspect the unfolded value.
each step removes one semantic wrapper and terminates at a non-glued value.
-}
unwrapGlued :: Value -> Value
unwrapGlued (VGlued _ unfolded) = unwrapGlued unfolded
unwrapGlued val = val
