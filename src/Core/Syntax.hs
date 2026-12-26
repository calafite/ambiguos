{-# LANGUAGE PatternSynonyms #-}

-- author: Walter Linhares
-- created: 2026-12-07
-- modified: 2026-12-26
module Core.Syntax (
    Term (.., Prop),
    CaseAlt (..),
    alternativeBinders,
    alternativeBody,
    withAlternativeBody,
    DataDecl (..),
    GlobalRef (..),
    GlobalEnv (..),
    emptyGlobalEnv,
    defaultReductionBudget,
    globalTypeOf,
    typeSort,
    typeAt,
) where

import AST (AccessConstant, AxiomConstant, Identifier, Literal, PrimOp, PrimType, QuotientConstant, Visibility, typeRank)
import Core.Level (Level (..))
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

{- | explicit core terms. locals use de Bruijn indices, and sorts carry universe
levels. the proposition sort is the sort at level zero.
-}
data Term
    = Bound !Int
    | Global !GlobalRef
    | Sort !Level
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
    | Quotient !QuotientConstant
    | Axiom !AxiomConstant
    | Access !AccessConstant
    | Void
    | Abort
    | ByRun !Term
    | Case !Term !Term ![CaseAlt] -- scrutinee, explicit motive, alternatives
    deriving (Eq, Show)

-- | the proposition sort is the universe at zero.
pattern Prop :: Term
pattern Prop = Sort LevelZero

{- | a case alternative. only a constructor alternative binds locals: its
constructor-field binders scope over the body.
-}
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

-- | replace the body of a case alternative and keep its form and binder count.
withAlternativeBody :: CaseAlt -> Term -> CaseAlt
withAlternativeBody alternative body = case alternative of
    ConstructorAlt reference count _ -> ConstructorAlt reference count body
    LiteralAlt literal _ -> LiteralAlt literal body
    DefaultAlt _ -> DefaultAlt body
    ReflAlt _ -> ReflAlt body

{- | an inductive family: its closed type, how many leading arguments of that
type are uniform parameters, and its constructors' closed types.
-}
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
    , globalDataConstructorOrder :: !(Map Identifier [Identifier])
    -- ^ declaration order for each datatype, retained separately from its lookup map.
    , globalPartialWitnesses :: !(Map Identifier Term)
    , globalPartialBodies :: !(Map Identifier Term) -- the real bodies of partial constants, type checked but never unfolded
    , globalRunFacts :: !(Map Identifier Term)
    , globalReductionBudget :: !Int -- steps one conversion or reduction run may take before it reports exhaustion
    }
    deriving (Eq, Show)

{- | the number of steps a top level conversion or reduction run may take.
a run started from inside another one gets at most half of what is left,
so nested runs cannot add up to more than the budget of the outermost one.
-}
defaultReductionBudget :: Int
defaultReductionBudget = 10000

-- | the environment with no declarations, definitions or facts.
emptyGlobalEnv :: GlobalEnv
emptyGlobalEnv = GlobalEnv Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty defaultReductionBudget

{- | an unambiguous reference to a global: a definition or constant, a
datatype, or a constructor qualified by its owning datatype.
-}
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

-- | the lowest type universe of the core.
typeSort :: Term
typeSort = typeAt 0

{- | the type universe the user writes with the given numeral, so the numeral
zero is the lowest one. a negative numeral names no universe, so it gives a
term that nothing binds and every check refuses.
-}
typeAt :: Int -> Term
typeAt numeral
    | numeral < 0 = Bound (-1)
    | numeral == 0 = Sort (LevelSucc LevelZero)
    | otherwise = Sort (LevelNumeral (fromIntegral numeral + fromIntegral typeRank))
