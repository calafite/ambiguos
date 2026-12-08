module Core.Syntax
    ( Term (..)
    , DataDecl (..)
    , GlobalEnv (..)
    , emptyGlobalEnv
    , globalTypeOf
    ) where

import AST (Identifier, Literal, PrimOp, PrimType, Visibility)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Maybe (listToMaybe, mapMaybe)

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

-- | An inductive family: its closed type, how many leading arguments of that
-- type are uniform parameters, and its constructors' closed types.
data DataDecl = DataDecl
    { coreDataType :: !Term
    , coreDataParameterCount :: !Int
    , coreDataConstructors :: !(Map Identifier Term)
    }
    deriving (Eq, Show)

data GlobalEnv = GlobalEnv
    { globalTypes :: !(Map Identifier Term) -- ordinary constants and definitions
    , globalDefinitions :: !(Map Identifier Term)
    , globalDataDeclarations :: !(Map Identifier DataDecl)
    }
    deriving (Eq, Show)

emptyGlobalEnv :: GlobalEnv
emptyGlobalEnv = GlobalEnv Map.empty Map.empty Map.empty

-- | The type of a global: ordinary constants first, then data types, then
-- constructors. Validation rejects a name in more than one namespace; this
-- order only keeps inference deterministic until it does.
globalTypeOf :: GlobalEnv -> Identifier -> Maybe Term
globalTypeOf env name =
    listToMaybe
        ( mapMaybe id
            [ Map.lookup name (globalTypes env)
            , coreDataType <$> Map.lookup name (globalDataDeclarations env)
            ]
            ++ mapMaybe (Map.lookup name . coreDataConstructors) (Map.elems (globalDataDeclarations env))
        )
