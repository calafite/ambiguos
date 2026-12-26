-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-25

{- | what the evaluator has to know of a block of local definitions before it evaluates one of them.

a definition that calls itself cannot be written out in full, so its value has to keep the block it comes
from. any other definition is replaced by its body.
-}
module Evaluation.LocalBlock (
    LocalDefinition (..),
    localDefinition,
    recursiveNames,
    statementsBehind,
    typeInBlock,
) where

import AST (Clause (..), Expression, Identifier, Statement (..))
import Control.Applicative ((<|>))
import Data.Graph (SCC (..), stronglyConnComp)
import qualified Data.Map.Strict as Map
import Data.Maybe (listToMaybe, mapMaybe)
import Data.Set (Set)
import qualified Data.Set as Set
import PatternMatch (compileClauses, noKnownGuard)
import Substitution (freeVariables)

-- | one definition of a block, with its clauses compiled to an expression.
data LocalDefinition = LocalDefinition
    { localIsPartial :: !Bool
    , localName :: !Identifier
    , localType :: !(Maybe Expression)
    , localBody :: Expression
    }

-- | the definition that a statement makes, or nothing for a signature or another statement.
localDefinition :: Statement -> Maybe LocalDefinition
localDefinition statement = case statement of
    Definition isPartial name declared body -> Just (LocalDefinition isPartial name declared body)
    FunctionDefinition isPartial name declared clauses -> Just (LocalDefinition isPartial name declared (compileClauses noKnownGuard declared clauses))
    FunctionClause clause -> Just (LocalDefinition False (clauseName clause) Nothing (compileClauses noKnownGuard Nothing [clause]))
    _ -> Nothing

-- | the names of a block that their own definition uses, directly or through other definitions of the block.
recursiveNames :: [Statement] -> Set Identifier
recursiveNames statements = Set.fromList (concat [names | CyclicSCC names <- stronglyConnComp [(name, name, Set.toList used) | (name, used) <- Map.toList (blockUses statements)]])

{- | the statements of a block that one of its definitions needs, in the written order.
a definition that is not needed is left out, since what it captures says nothing about this one.
-}
statementsBehind :: Identifier -> [Statement] -> [Statement]
statementsBehind start statements = [statement | statement <- statements, maybe False (`Set.member` reached) (statementName statement)]
  where
    uses = blockUses statements
    reached = grow Set.empty [start]
    grow seen [] = seen
    grow seen (name : rest)
        | Set.member name seen = grow seen rest
        | otherwise = grow (Set.insert name seen) (Set.toList (Map.findWithDefault Set.empty name uses) ++ rest)

-- | the type that a block declares for one of its names.
typeInBlock :: Identifier -> [Statement] -> Maybe Expression
typeInBlock name statements = listToMaybe [declared | TypeSignature signed declared <- statements, signed == name] <|> listToMaybe [declared | definition <- mapMaybe localDefinition statements, localName definition == name, Just declared <- [localType definition]]

-- | the names of the block that the type and the body of each definition mention.
blockUses :: [Statement] -> Map.Map Identifier (Set Identifier)
blockUses statements = Map.map (Set.intersection names) mentioned
  where
    definitions = mapMaybe localDefinition statements
    names = Set.fromList (map localName definitions)
    mentioned = Map.fromListWith Set.union [(localName definition, maybe Set.empty freeVariables (localType definition) <> freeVariables (localBody definition)) | definition <- definitions]

-- | the name that a definition or a signature is about.
statementName :: Statement -> Maybe Identifier
statementName statement = case statement of
    TypeSignature name _ -> Just name
    _ -> localName <$> localDefinition statement
