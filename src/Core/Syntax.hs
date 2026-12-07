module Core.Syntax
    ( Term (..)
    , GlobalEnv (..)
    , emptyGlobalEnv
    ) where

import AST (Identifier, Literal, PrimOp, PrimType, Visibility)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

-- | Explicit core terms. Locals are de Bruijn indices, so alpha-equivalence is
-- structural equality. @Sort (-1)@ is source @Type@, @Sort 0@ is @Type 0@.
data Term
    = Bound !Int
    | Global !Identifier
    | Sort !Int
    | Lambda !Visibility !Term !Term
    | Application !Visibility !Term !Term
    | Pi !Visibility !Term !Term
    | Let !Term !Term !Term
    | Literal !Literal
    | PrimitiveType !PrimType
    | PrimitiveOp !PrimOp
    | Identity
    | Reflexivity
    | J
    | Void
    | Abort
    deriving (Eq, Show)

data GlobalEnv = GlobalEnv
    { globalTypes :: !(Map Identifier Term)
    , globalDefinitions :: !(Map Identifier Term)
    }
    deriving (Eq, Show)

emptyGlobalEnv :: GlobalEnv
emptyGlobalEnv = GlobalEnv Map.empty Map.empty
