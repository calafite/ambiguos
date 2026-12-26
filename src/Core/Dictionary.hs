{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-24

{- | the definitions that the termination analysis of the core reads.

an instance of a class is a constant that builds a record of methods, and a method that calls
itself names the instance, so the constant seems to refer to itself with no argument that gets
smaller. an instance that needs other instances takes them as parameters and builds the record under
them. the call is a projection of a field of a record that is known: reading the field of the
constant at its parameters gives the method, which is applied to the arguments of the call. the
analysis therefore reads every field of such a constant as a definition of its own, with the
parameters of the constant before those of the method, and every projection of one of its fields as a
call of that definition, which is the same term after unfolding the constant and the projection. the
definitions of the environment that is checked are never changed.
-}
module Core.Dictionary (
    analysedDefinitions,
) where

import AST (Identifier (..), Visibility)
import Core.Syntax (CaseAlt (..), DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), alternativeBody, withAlternativeBody)
import Core.Term (applicationSpine, applyMany)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text

{- | a function that reads one field of a record: how many arguments it takes before the record, and which field it reads.
a function of this shape has a single alternative, so the record it reads has its only constructor, and the checker has already
required the record that is passed to be of that type.
-}
data Projection = Projection
    { projectionArguments :: !Int
    , projectionField :: !Int
    }

-- | a constant that builds a record: the kind and the type of each of its parameters, outermost first, and the terms of the fields under them.
data Dictionary = Dictionary
    { dictionaryParameters :: ![(Visibility, Term)]
    , dictionaryFields :: ![Term]
    }

{- | the definitions of an environment as the termination analysis reads them.
each field of a constant that builds a record is also a definition named after the constant and the
position, and every projection of a field of such a constant is a call of the definition of that
field, in the fields and in every other definition. a constant that is not fully applied to a
constructor, and a projection of anything else, are read as they are written.
-}
analysedDefinitions :: GlobalEnv -> Map Identifier Term
analysedDefinitions env = Map.union (Map.map rewrite definitions) liftedFields
  where
    definitions = globalDefinitions env
    projections = Map.mapMaybe projectionOf definitions
    dictionaries = Map.mapMaybe (dictionaryOf env) definitions
    rewrite = rewriteProjections projections dictionaries
    liftedFields =
        Map.fromList
            [ (fieldName name position, rewrite (underParameters dictionary field))
            | (name, dictionary) <- Map.toList dictionaries
            , (position, field) <- zip [0 ..] (dictionaryFields dictionary)
            ]

-- | one field of a constant as a function of the parameters of the constant.
underParameters :: Dictionary -> Term -> Term
underParameters dictionary field = foldr (uncurry Lambda) field (dictionaryParameters dictionary)

-- | the name of the definition that holds one field of a constant that builds a record.
fieldName :: Identifier -> Int -> Identifier
fieldName (Identifier name) position = Identifier (name <> "#field" <> Text.pack (show position))

-- | reads a definition as a function that projects one field of a record, when it has that shape exactly.
projectionOf :: Term -> Maybe Projection
projectionOf = go 0
  where
    go count term = case term of
        Lambda _ _ body -> go (count + 1) body
        Case (Bound 0) _ [ConstructorAlt _ fieldCount (Bound position)]
            | count >= 1
            , position < fieldCount ->
                Just (Projection (count - 1) (fieldCount - 1 - position))
        _ -> Nothing

-- | reads a definition as a constant, or a function of some parameters, that builds a record with every argument of its constructor given.
dictionaryOf :: GlobalEnv -> Term -> Maybe Dictionary
dictionaryOf env = go []
  where
    go parameters term = case applicationSpine term of
        (Lambda visibility domain body, []) -> go ((visibility, domain) : parameters) body
        (Global (ConstructorRef owner constructor), arguments)
            | Just declaration <- Map.lookup owner (globalDataDeclarations env)
            , Just constructorType <- Map.lookup constructor (coreDataConstructors declaration)
            , length arguments == productCount constructorType ->
                Just (Dictionary (reverse parameters) (map snd (drop (coreDataParameterCount declaration) arguments)))
        _ -> Nothing
    productCount term = case term of
        Pi _ _ codomain -> 1 + productCount codomain
        _ -> 0 :: Int

{- | replaces every projection of a field of a known record, applied to some arguments, by a call of the definition of that field.
a projection is replaced only when the record it reads is a constant with exactly as many arguments as it has parameters. those
arguments come first in the new call, and the arguments that follow the record are kept.
-}
rewriteProjections :: Map Identifier Projection -> Map Identifier Dictionary -> Term -> Term
rewriteProjections projections dictionaries = rewrite
  where
    rewrite term = case term of
        Application{} -> rewriteApplication term
        Lambda visibility domain body -> Lambda visibility (rewrite domain) (rewrite body)
        Pi visibility domain codomain -> Pi visibility (rewrite domain) (rewrite codomain)
        Let annotation value body -> Let (rewrite annotation) (rewrite value) (rewrite body)
        Case scrutinee motive alternatives -> Case (rewrite scrutinee) (rewrite motive) (map rewriteAlternative alternatives)
        ByRun body -> ByRun (rewrite body)
        _ -> term
    rewriteAlternative alternative = withAlternativeBody alternative (rewrite (alternativeBody alternative))
    rewriteApplication term =
        let (headTerm, arguments) = applicationSpine term
            rewrittenArguments rest = [(visibility, rewrite argument) | (visibility, argument) <- rest]
         in case projectedField headTerm arguments of
                Just (lifted, rest) -> applyMany (Global (DefinitionRef lifted)) (rewrittenArguments rest)
                Nothing -> applyMany (rewrite headTerm) (rewrittenArguments arguments)
    projectedField headTerm arguments = case headTerm of
        Global (DefinitionRef method)
            | Just projection <- Map.lookup method projections
            , (_, (_, record) : rest) <- splitAt (projectionArguments projection) arguments
            , (Global (DefinitionRef constant), recordArguments) <- applicationSpine record
            , Just dictionary <- Map.lookup constant dictionaries
            , map fst recordArguments == map fst (dictionaryParameters dictionary)
            , projectionField projection < length (dictionaryFields dictionary) ->
                Just (fieldName constant (projectionField projection), recordArguments ++ rest)
        _ -> Nothing
