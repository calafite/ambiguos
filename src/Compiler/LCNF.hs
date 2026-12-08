-- | Administrative normal form between 'Compiler.LIR' and code generation:
-- every argument is atomic, SSA variables are bound once, and local control
-- flow uses join points. This module defines the syntax only; lowering,
-- evaluation and passes live elsewhere.
module Compiler.LCNF
    ( VarId (..)
    , JoinId (..)
    , Rep (..)
    , Param (..)
    , Arg (..)
    , CtorTag (..)
    , LetVal (..)
    , Alt (..)
    , Code (..)
    , InlineHint (..)
    , FunDecl (..)
    , CModule (..)
    , emptyCModule
    ) where

import AST (Identifier, Literal)
import Compiler.LIR (LPrimOp)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

newtype VarId = VarId {unVarId :: Int}
    deriving (Eq, Ord, Show)

newtype JoinId = JoinId {unJoinId :: Int}
    deriving (Eq, Ord, Show)

-- | Runtime representation. Everything is boxed until the unboxing passes.
data Rep
    = RBoxed
    | RI64
    | RF64
    | RChar
    | RErased
    deriving (Eq, Ord, Show)

data Param = Param
    { paramId :: !VarId
    , paramRep :: !Rep
    , paramBorrowed :: !Bool
    }
    deriving (Eq, Show)

-- | Atomic arguments: safe to duplicate or reorder.
data Arg
    = AVar !VarId
    | AGlobal !Identifier
    | ALit !Literal
    | AErased
    deriving (Eq, Show)

data CtorTag = CtorTag
    { ctorIndex :: !Int
    , ctorName :: !Identifier
    , ctorArity :: !Int
    , ctorIsEnum :: !Bool
    }
    deriving (Eq, Ord, Show)

data LetVal
    = LValArg !Arg
    | LValApp !VarId ![Arg]
    | LValDirect !Identifier ![Arg]
    | LValPap !Identifier ![Arg]
    | LValClosure ![Param] !Code
    | LValCtor !CtorTag ![Arg]
    | LValProj !Int !VarId
    | LValPrim !LPrimOp ![Arg]
    | LValReset !VarId !Int
    | LValReuse !VarId !CtorTag ![Arg]
    deriving (Eq, Show)

data Alt
    = AltCtor !CtorTag ![VarId] !Code
    | AltLit !Literal !Code
    | AltDefault !Code
    deriving (Eq, Show)

data Code
    = CLet !Param !LetVal !Code
    | CLetRec ![(Param, LetVal)] !Code
    | CJoin !JoinId ![Param] !Code !Code
    | CJump !JoinId ![Arg]
    | CCase !VarId ![Alt]
    | CInc !VarId !Code
    | CDec !VarId !Code
    | CReturn !Arg
    | CTailCall !Identifier ![Arg]
    | CUnreachable
    deriving (Eq, Show)

data InlineHint = Never | Always | Small | LoopBreaker
    deriving (Eq, Ord, Show)

data FunDecl = FunDecl
    { funName :: !Identifier
    , funParams :: ![Param]
    , funRetRep :: !Rep
    , funBody :: !Code
    , funIsGlobal :: !Bool
    , funInline :: !InlineHint
    , funDictArity :: !Int
    }
    deriving (Eq, Show)

data CModule = CModule
    { cmoduleConstructors :: !(Map Identifier CtorTag)
    , cmoduleDeclarations :: !(Map Identifier FunDecl)
    }
    deriving (Eq, Show)

emptyCModule :: CModule
emptyCModule = CModule Map.empty Map.empty
