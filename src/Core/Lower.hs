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
    , lowerContextTerm
    , lowerGlobalEnv
    , lowerDataDeclarations
    ) where

import AST (Expression, Identifier, UniverseLevel (..))
import qualified AST
import Core.Syntax (DataDecl (..), GlobalEnv (..), Term)
import qualified Core.Syntax as Core
import Data.List (elemIndex, sort)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import TypeChecker.Types (Context (..), DataInfo (..), emptyContext)

data LowerError
    = UnsupportedExpression !Expression
    | UnsupportedUniverse !UniverseLevel
    | MissingLambdaDomain !Identifier
    | MissingLetType !Identifier
    | MissingConstructorType !Identifier !Identifier
    | AmbiguousConstructorOwner !Identifier ![Identifier]
    deriving (Eq, Show)

-- | Lower under a local scope listed innermost first. Free names are
-- definitions.
lowerTerm :: [Identifier] -> Expression -> Either LowerError Term
lowerTerm = lowerWith (Right . Core.DefinitionRef)

-- | Lowers a type-oriented expression of a checked context: free names that
-- are datatypes become datatype references, constructors become references
-- qualified by their owner, and everything else is a definition. A name that is
-- both a datatype and a constructor (@Pair@, @Unit@) resolves to the datatype.
-- Telling a same-spelled constructor value in a dependent index apart needs
-- resolved-reference tags from the elaborator, which this untagged helper
-- cannot infer.
lowerContextTerm :: Context -> [Identifier] -> Expression -> Either LowerError Term
lowerContextTerm context locals expression = do
    resolve <- contextResolver context
    lowerWith (Right . resolve) locals expression

contextResolver :: Context -> Either LowerError (Identifier -> Core.GlobalRef)
contextResolver context = do
    let declared = Map.difference (contextData context) (contextData emptyContext)
        owners = Map.fromListWith (++) [(constructor, [owner]) | (owner, info) <- Map.toList declared, (constructor, _) <- dataConstructors info]
    mapM_
        (\(constructor, many) -> Left (AmbiguousConstructorOwner constructor (sort many)))
        (take 1 [(constructor, many) | (constructor, many) <- Map.toAscList owners, length many > 1])
    let dataNames = Map.keysSet declared
    pure $ \name ->
        if Set.member name dataNames
            then Core.DataRef name
            else case Map.lookup name owners of
                Just [owner] -> Core.ConstructorRef owner name
                _ -> Core.DefinitionRef name

lowerWith :: (Identifier -> Either LowerError Core.GlobalRef) -> [Identifier] -> Expression -> Either LowerError Term
lowerWith resolve = go
  where
    go locals expression = case expression of
        AST.Variable name -> case elemIndex name locals of
            Just index -> Right (Core.Bound index)
            Nothing -> Core.Global <$> resolve name
        AST.Universe (UFixed level) -> Right (Core.Sort level)
        AST.Universe level -> Left (UnsupportedUniverse level)
        AST.Lambda visibility name (Just domain) body ->
            Core.Lambda visibility <$> go locals domain <*> go (name : locals) body
        AST.Lambda _ name Nothing _ -> Left (MissingLambdaDomain name)
        AST.Application visibility function argument ->
            Core.Application visibility <$> go locals function <*> go locals argument
        AST.Pi visibility name domain codomain ->
            Core.Pi visibility <$> go locals domain <*> go (name : locals) codomain
        AST.Let name (Just annotation) value body ->
            Core.Let <$> go locals annotation <*> go locals value <*> go (name : locals) body
        AST.Let name Nothing _ _ -> Left (MissingLetType name)
        AST.Literal literal -> Right (Core.Literal literal)
        AST.PrimType primitive -> Right (Core.PrimitiveType primitive)
        AST.PrimOp operation -> Right (Core.PrimitiveOp operation)
        AST.Identity -> Right Core.Identity
        AST.Reflexivity -> Right Core.Reflexivity
        AST.J -> Right Core.J
        AST.VoidType -> Right Core.Void
        AST.Abort -> Right Core.Abort
        AST.Located _ inner -> go locals inner
        AST.Annotation term _ -> go locals term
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

-- | The data declarations of a checked context. A datatype's type is rebuilt
-- from its parameters and universe (which already carries the indices), because
-- @contextTypes@ holds one entry per spelling and a constructor named like its
-- datatype overwrites it. Constructor types come from @contextTypes@. Builtin
-- data (@Void@) is a kernel constant, so it is not a declaration.
lowerDataDeclarations :: Context -> Either LowerError (Map Identifier DataDecl)
lowerDataDeclarations context =
    traverse lowerDeclaration (Map.mapWithKey (,) (Map.difference (contextData context) (contextData emptyContext)))
  where
    lowerDeclaration (name, info) = do
        let surfaceType = foldr (\(visibility, parameter, domain) codomain -> AST.Pi visibility parameter domain codomain) (dataUniverse info) (dataParams info)
        dataType <- lowerContextTerm context [] surfaceType
        constructors <-
            traverse
                ( \(constructor, _) ->
                    (,) constructor <$> maybe (Left (MissingConstructorType name constructor)) (lowerContextTerm context []) (Map.lookup constructor (contextTypes context))
                )
                (dataConstructors info)
        pure (DataDecl dataType (length (dataParams info)) (Map.fromList constructors))
