{-# LANGUAGE OverloadedStrings #-}

module Evaluation.Value
    ( Environment
    , Closure (..)
    , Value (..)
    , Neutral (..)
    , emptyEnvironment
    , lookupVar
    , unwrapGlued
    ) where

import AST (CaseBranch (..), Expression (..), Identifier (..), Literal (..), PrimOp (..), PrimType (..), UniverseLevel (..), Visibility (..))
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

type Environment = Map Identifier Value

-- | A closure pairs an un-evaluated expression body with its lexical environment.
data Closure = Closure
    { closureParam :: !Identifier
    , closureBody :: !Expression
    , closureEnv :: Environment
    }
    deriving (Eq, Show)

-- | Semantic values in the domain of interpretation.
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
    | VNeutral !Neutral
    | VGlued !Neutral Value
    deriving (Eq, Show)

-- | Neutral terms: computations blocked on an unknown variable or unsolved hole.
data Neutral
    = NVar !Identifier
    | NLevel !Int
    | NMetaVar !Int
    | NHole !(Maybe Identifier)
    | NApp !Neutral !Visibility !Value
    | NCase !Neutral ![CaseBranch] !Environment
    | NJ !Value !Value !Value !Value !Value !Neutral
    | NAbort !Value !Neutral
    | NStuck !Value
    | NPrimOp !PrimOp ![Value]
    | NByRun Value
    deriving (Eq, Show)

emptyEnvironment :: Environment
emptyEnvironment = Map.empty

lookupVar :: Identifier -> Environment -> Value
lookupVar ident env =
    case ident of
        Identifier "[]" -> VCon ident []
        Identifier ":" -> VCon ident []
        _ -> case Map.lookup ident env of
            Just val -> val
            Nothing -> VNeutral (NVar ident)

-- | Unwrap outer glued layers to inspect the unfolded value.
unwrapGlued :: Value -> Value
unwrapGlued (VGlued _ unfolded) = unwrapGlued unfolded
unwrapGlued val = val
