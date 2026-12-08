module Core.Syntax
    ( Term (..)
    , CaseAlt (..)
    , DataDecl (..)
    , GlobalRef (..)
    , GlobalEnv (..)
    , emptyGlobalEnv
    , globalTypeOf
    ) where

import AST (Identifier, Literal, PrimOp, PrimType, Visibility)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

-- | Explicit core terms. Locals are de Bruijn indices, so alpha-equivalence is
-- structural equality. @Sort (-1)@ is source @Type@, @Sort 0@ is @Type 0@.
data Term
    = Bound !Int
    | Global !GlobalRef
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
    | Case !Term !Term ![CaseAlt] -- scrutinee, explicit motive, alternatives
    deriving (Eq, Show)

-- | A constructor alternative: the constructor, how many constructor-field
-- binders scope over the body, and the body.
data CaseAlt
    = ConstructorAlt !GlobalRef !Int !Term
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

-- | An unambiguous reference to a global: a definition or constant, a
-- datatype, or a constructor qualified by its owning datatype.
data GlobalRef
    = DefinitionRef !Identifier
    | DataRef !Identifier
    | ConstructorRef !Identifier !Identifier -- owner datatype, constructor
    deriving (Eq, Ord, Show)

-- | The type of a global, looked up in exactly the namespace the reference names.
globalTypeOf :: GlobalEnv -> GlobalRef -> Maybe Term
globalTypeOf env reference = case reference of
    DefinitionRef name -> Map.lookup name (globalTypes env)
    DataRef name -> coreDataType <$> Map.lookup name (globalDataDeclarations env)
    ConstructorRef owner constructor ->
        Map.lookup owner (globalDataDeclarations env) >>= Map.lookup constructor . coreDataConstructors
