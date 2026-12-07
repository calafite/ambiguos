-- | The untrusted adapter from surface expressions into 'Core.Syntax'.
--
-- It accepts fully elaborated expressions only: annotations were already
-- checked by the elaborator, so they have no role in Core and are dropped.
-- Forms the kernel cannot check (dependent elimination, unsolved holes and
-- metas, records, tuples, non-fixed universes) are rejected explicitly instead
-- of being partially accepted.
module Core.Lower
    ( LowerError (..)
    , lowerTerm
    , lowerGlobalEnv
    ) where

import AST (Expression, Identifier, UniverseLevel (..))
import qualified AST
import Core.Syntax (GlobalEnv (..), Term)
import qualified Core.Syntax as Core
import Data.List (elemIndex)
import Data.Map.Strict (Map)

data LowerError
    = UnsupportedExpression !Expression
    | UnsupportedUniverse !UniverseLevel
    | MissingLambdaDomain !Identifier
    | MissingLetType !Identifier
    deriving (Eq, Show)

-- | Lower under a local scope listed innermost first.
lowerTerm :: [Identifier] -> Expression -> Either LowerError Term
lowerTerm locals expression = case expression of
    AST.Variable name -> Right (maybe (Core.Global name) Core.Bound (elemIndex name locals))
    AST.Universe (UFixed level) -> Right (Core.Sort level)
    AST.Universe level -> Left (UnsupportedUniverse level)
    AST.Lambda visibility name (Just domain) body ->
        Core.Lambda visibility <$> lowerTerm locals domain <*> lowerTerm (name : locals) body
    AST.Lambda _ name Nothing _ -> Left (MissingLambdaDomain name)
    AST.Application visibility function argument ->
        Core.Application visibility <$> lowerTerm locals function <*> lowerTerm locals argument
    AST.Pi visibility name domain codomain ->
        Core.Pi visibility <$> lowerTerm locals domain <*> lowerTerm (name : locals) codomain
    AST.Let name (Just annotation) value body ->
        Core.Let <$> lowerTerm locals annotation <*> lowerTerm locals value <*> lowerTerm (name : locals) body
    AST.Let name Nothing _ _ -> Left (MissingLetType name)
    AST.Literal literal -> Right (Core.Literal literal)
    AST.PrimType primitive -> Right (Core.PrimitiveType primitive)
    AST.PrimOp operation -> Right (Core.PrimitiveOp operation)
    AST.Identity -> Right Core.Identity
    AST.Reflexivity -> Right Core.Reflexivity
    AST.J -> Right Core.J
    AST.VoidType -> Right Core.Void
    AST.Abort -> Right Core.Abort
    AST.Located _ inner -> lowerTerm locals inner
    AST.Annotation term _ -> lowerTerm locals term
    AST.Case {} -> Left (UnsupportedExpression expression)
    AST.Hole _ -> Left (UnsupportedExpression expression)
    AST.MetaVar _ -> Left (UnsupportedExpression expression)
    AST.Projection {} -> Left (UnsupportedExpression expression)
    AST.RecordLiteral {} -> Left (UnsupportedExpression expression)
    AST.Tuple _ -> Left (UnsupportedExpression expression)

lowerGlobalEnv :: Map Identifier Expression -> Map Identifier Expression -> Either LowerError GlobalEnv
lowerGlobalEnv types definitions =
    GlobalEnv <$> traverse (lowerTerm []) types <*> traverse (lowerTerm []) definitions
