-- author: Walter Linhares
-- created: 2026-12-07
-- modified: 2026-12-22
module Core.Syntax
    ( Term (..)
    , CaseAlt (..)
    , alternativeBinders
    , alternativeBody
    , withAlternativeBody
    , DataDecl (..)
    , GlobalRef (..)
    , GlobalEnv (..)
    , emptyGlobalEnv
    , globalTypeOf
    ) where

import AST (Identifier, Literal, PrimOp, PrimType, Visibility)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

-- | explicit core terms. locals use de Bruijn indices, so alpha-equivalence is
-- structural equality. the lowest sort is source @type@, followed by @type 0@.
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
    | ByRun !Term
    | Case !Term !Term ![CaseAlt] -- scrutinee, explicit motive, alternatives
    deriving (Eq, Show)

-- | a case alternative. only a constructor alternative binds locals: its
-- constructor-field binders scope over the body.
data CaseAlt
    = ConstructorAlt !GlobalRef !Int !Term
    | LiteralAlt !Literal !Term
    | DefaultAlt !Term
    | ReflAlt !Term
    deriving (Eq, Show)

-- | how many variables the alternative binds over its body.
alternativeBinders :: CaseAlt -> Int
alternativeBinders alternative = case alternative of
    ConstructorAlt _ count _ -> count
    _ -> 0

alternativeBody :: CaseAlt -> Term
alternativeBody alternative = case alternative of
    ConstructorAlt _ _ body -> body
    LiteralAlt _ body -> body
    DefaultAlt body -> body
    ReflAlt body -> body

withAlternativeBody :: CaseAlt -> Term -> CaseAlt
withAlternativeBody alternative body = case alternative of
    ConstructorAlt reference count _ -> ConstructorAlt reference count body
    LiteralAlt literal _ -> LiteralAlt literal body
    DefaultAlt _ -> DefaultAlt body
    ReflAlt _ -> ReflAlt body

-- | an inductive family: its closed type, how many leading arguments of that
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
    , globalPartialWitnesses :: !(Map Identifier Term)
    , globalRunFacts :: !(Map Identifier Term)
    }
    deriving (Eq, Show)

emptyGlobalEnv :: GlobalEnv
emptyGlobalEnv = GlobalEnv Map.empty Map.empty Map.empty Map.empty Map.empty

-- | an unambiguous reference to a global: a definition or constant, a
-- datatype, or a constructor qualified by its owning datatype.
data GlobalRef
    = DefinitionRef !Identifier
    | DataRef !Identifier
    | ConstructorRef !Identifier !Identifier -- owner datatype, constructor
    deriving (Eq, Ord, Show)

-- | the type of a global, looked up in exactly the namespace the reference names.
globalTypeOf :: GlobalEnv -> GlobalRef -> Maybe Term
globalTypeOf env reference = case reference of
    DefinitionRef name -> Map.lookup name (globalTypes env)
    DataRef name -> coreDataType <$> Map.lookup name (globalDataDeclarations env)
    ConstructorRef owner constructor ->
        Map.lookup owner (globalDataDeclarations env) >>= Map.lookup constructor . coreDataConstructors
