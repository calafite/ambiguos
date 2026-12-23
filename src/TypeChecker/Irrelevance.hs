{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-23

{- | elaborator side of definitional proof irrelevance.

proofs of one proposition are interchangeable, so the elaborator must never
treat two distinct proofs as provably different. these helpers recognise
proposition datatypes from their declared sort; they read only the context and
never guess, so an unknown name or an unsolved sort answers no.
-}
module TypeChecker.Irrelevance (
    declaresProposition,
    isPropConstructor,
) where

import AST (Expression (..), Identifier)
import TypeChecker.Types (Context (..), DataInfo (..), resolveAlias, weakHeadNormalType)
import TypeChecker.Universe (isPropLevel)

{- | tell whether a datatype declaration lives in the proposition sort.

the sort is read from the end of the declared kind, looking through index
binders and definitions that hide the sort. an unsolved level is not a
proposition.
-}
declaresProposition :: Context -> DataInfo -> Bool
declaresProposition context info = endsInProposition (dataUniverse info)
  where
    endsInProposition kind = case weakHeadNormalType context kind of
        Pi _ _ _ codomain -> endsInProposition codomain
        Universe level -> isPropLevel level
        _ -> False

{- | tell whether a name is a constructor of a proposition datatype.

two distinct constructors of a proposition are proofs of one statement, so
they are not provably different and an index clash between them proves nothing.
-}
isPropConstructor :: Context -> Identifier -> Bool
isPropConstructor context name = any ownsName (contextData context)
  where
    resolved = resolveAlias context name
    ownsName info = declaresProposition context info && resolved `elem` map fst (dataConstructors info)
