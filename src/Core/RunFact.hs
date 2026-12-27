{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-26

{- | the check of a recorded run.

a proof by a run leaves the statement that a closed term is true, and the core takes that statement as a
fact when it meets the proof. the record comes from the elaborator, which made it at some place of a body,
so the core does not believe it: it repeats the run on the recorded statement with the definitions of the
finished module, where no branch and no local definition is in force. the statement that ran here is the one that is
lowered and compared with the proof, so a fact always speaks of the term that was run.
-}
module Core.RunFact (
    factFailure,
) where

import AST (Expression, Identifier (..))
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation.Strict (StrictValue (..), defaultByRunStepLimit, evalStrictClosedCounted, renderStrictError, renderStrictValue)
import Pretty (prettyExpression, prettyIdentifier)
import Substitution (freeVariables)
import TypeChecker.ProofErasure (strictErasure)
import TypeChecker.Types (Context (..), DataInfo (..), resolveAlias)

{- | why a statement is not a fact of a finished module, or nothing when its run gives true.
every name in it must be one of the module, so a term with a variable, or with a definition that is
still being checked, has no run.
-}
factFailure :: Context -> Expression -> Maybe Text
factFailure context statement
    | not (null open) = Just (subject <> " is not closed: " <> Text.intercalate ", " (map prettyIdentifier open))
    | otherwise = case evalStrictClosedCounted (strictErasure context) defaultByRunStepLimit (contextValues context) constructors statement of
        Right (SValCon (Identifier "True") [], _) -> Nothing
        Right (value, _) -> Just (subject <> " gives " <> renderStrictValue value <> " in the finished module and not True")
        Left failure -> Just (subject <> " has no value in the finished module: " <> renderStrictError failure)
  where
    subject = "the recorded run of " <> prettyExpression statement
    open = [name | name <- Set.toList (reachableNames (freeVariables statement)), not (isGlobal name)]
    reachableNames pending = go Set.empty (Set.toList pending)
      where
        go visited [] = visited
        go visited (name : rest)
            | Set.member name visited = go visited rest
            | otherwise =
                let canonical = resolveAlias context name
                    extra = case Map.lookup canonical (contextValues context) of
                        Just body | isGlobal name -> Set.toList (freeVariables body)
                        _ -> []
                 in go (Set.insert name visited) (extra ++ rest)
    isGlobal name =
        let canonical = resolveAlias context name
         in Map.member canonical (contextTypes context)
                && hasJustification canonical
                && name `notElem` contextLocals context
                && Set.notMember name (contextActiveDefinitions context)
    hasJustification canonical =
        Map.member canonical (contextValues context)
            || Map.member canonical (contextPartialWitnesses context)
            || Map.member canonical (contextData context)
            || Map.member canonical (contextRecords context)
    constructors = Set.fromList [constructor | info <- Map.elems (contextData context), (constructor, _) <- dataConstructors info]
