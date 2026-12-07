module Core.Validate
    ( ValidationError (..)
    , validateGlobalEnv
    ) where

import AST (Identifier)
import Core.Check (CoreError, check, inferSort)
import Core.Syntax (GlobalEnv (..))
import qualified Data.Map.Strict as Map

data ValidationError
    = InvalidGlobalType !Identifier !CoreError
    | DefinitionWithoutType !Identifier
    | InvalidGlobalDefinition !Identifier !CoreError
    deriving (Eq, Show)

-- | Every global type must be a type and every definition must check against
-- its declared type. All globals are in scope throughout, so recursive
-- definitions validate; termination is a separate gate.
validateGlobalEnv :: GlobalEnv -> Either ValidationError ()
validateGlobalEnv env = do
    mapM_ validateType (Map.toAscList (globalTypes env))
    mapM_ validateDefinition (Map.toAscList (globalDefinitions env))
  where
    validateType (name, ty) =
        either (Left . InvalidGlobalType name) (const (Right ())) (inferSort env [] ty)
    validateDefinition (name, body) = case Map.lookup name (globalTypes env) of
        Nothing -> Left (DefinitionWithoutType name)
        Just ty -> either (Left . InvalidGlobalDefinition name) Right (check env [] body ty)
