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
    , lowerDataDeclarations
    ) where

import AST (Expression, Identifier, UniverseLevel (..))
import qualified AST
import Core.Syntax (DataDecl (..), GlobalEnv (..), Term)
import qualified Core.Syntax as Core
import Data.List (elemIndex)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import TypeChecker.Types (Context (..), DataInfo (..), emptyContext)

data LowerError
    = UnsupportedExpression !Expression
    | UnsupportedUniverse !UniverseLevel
    | MissingLambdaDomain !Identifier
    | MissingLetType !Identifier
    | MissingDataType !Identifier
    | MissingConstructorType !Identifier !Identifier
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
    (\loweredTypes loweredDefinitions -> GlobalEnv loweredTypes loweredDefinitions Map.empty)
        <$> traverse (lowerTerm []) types
        <*> traverse (lowerTerm []) definitions

-- | The data declarations of a checked context, from its closed full types.
-- Builtin data (@Void@) is a kernel constant with no declared type, so it is
-- not a declaration.
lowerDataDeclarations :: Context -> Either LowerError (Map Identifier DataDecl)
lowerDataDeclarations context =
    traverse lowerDeclaration (Map.mapWithKey (,) (Map.difference (contextData context) (contextData emptyContext)))
  where
    lowerDeclaration (name, info) = do
        dataType <- maybe (Left (MissingDataType name)) (lowerTerm []) (Map.lookup name (contextTypes context))
        constructors <-
            traverse
                ( \(constructor, _) ->
                    (,) constructor <$> maybe (Left (MissingConstructorType name constructor)) (lowerTerm []) (Map.lookup constructor (contextTypes context))
                )
                (dataConstructors info)
        pure (DataDecl dataType (length (dataParams info)) (Map.fromList constructors))
