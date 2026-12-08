-- | Executable low-level IR for the compiler pipeline: erased, first-order
-- calling convention, saturated constructors and primitives, flat case
-- alternatives. This module only defines the syntax; producing it from the
-- elaborated AST (erasure) is a separate step.
module Compiler.LIR
    ( LVar (..)
    , LConTag (..)
    , LPrimOp (..)
    , LAlt (..)
    , LExpr (..)
    , LDecl (..)
    , LModule (..)
    , emptyLModule
    ) where

import AST (Identifier, Literal, PrimOp)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

newtype LVar = LVar {unLVar :: Int}
    deriving (Eq, Ord, Show)

data LConTag = LConTag
    { conTagIndex :: !Int
    , conName :: !Identifier
    , conArity :: !Int
    }
    deriving (Eq, Ord, Show)

data LPrimOp = LPrimPure !PrimOp | LPrimIO !PrimOp
    deriving (Eq, Ord, Show)

data LAlt
    = LAltCon !LConTag ![LVar] !LExpr
    | LAltLit !Literal !LExpr
    | LAltDefault !LExpr
    deriving (Eq, Show)

data LExpr
    = LVarRef !LVar
    | LGlobal !Identifier
    | LLit !Literal
    | LUnitErased
    | LCon !LConTag ![LExpr]
    | LLam !LVar !LExpr
    | LApp !LExpr !LExpr
    | LPrim !LPrimOp ![LExpr]
    | LLet !LVar !LExpr !LExpr
    | LLetRec ![(LVar, LExpr)] !LExpr
    | LCase !LExpr ![LAlt]
    | LUnreachable
    deriving (Eq, Show)

data LDecl = LDecl
    { ldeclName :: !Identifier
    , ldeclDictArity :: !Int
    , ldeclBody :: !LExpr
    }
    deriving (Eq, Show)

data LModule = LModule
    { lmoduleConstructors :: !(Map Identifier LConTag)
    , lmoduleDeclarations :: !(Map Identifier LDecl)
    }
    deriving (Eq, Show)

emptyLModule :: LModule
emptyLModule = LModule Map.empty Map.empty
