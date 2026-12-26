-- author: Walter Linhares
-- created: 2026-12-24
-- modified: 2026-12-24

{- | the order in which the declarations of a core environment can be made.

the environment is a table without an order, so nothing in it says that a name was declared before
another one uses it. the rules for datatypes need that: the kind of a datatype and the arguments of
the type a constructor returns may only use names that exist before the datatype does. a name exists
before a datatype exactly when it does not reach the datatype through the types and bodies of the
declarations, which is what this module computes. nothing is reduced, so no budget is spent and the
answer does not depend on a normal form.
-}
module Core.DeclarationOrder (
    globalReferences,
    dependentsOf,
) where

import AST (Identifier)
import Core.Syntax (CaseAlt (..), DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), alternativeBody)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set

-- | every datatype and definition a term names. a constructor counts as a use of the datatype that owns it.
globalReferences :: Term -> Set GlobalRef
globalReferences term = case term of
    Global reference -> Set.singleton (declarationOf reference)
    Lambda _ domain body -> Set.union (globalReferences domain) (globalReferences body)
    Application _ function argument -> Set.union (globalReferences function) (globalReferences argument)
    Pi _ domain codomain -> Set.union (globalReferences domain) (globalReferences codomain)
    Let annotation value body -> Set.unions (map globalReferences [annotation, value, body])
    Case scrutinee motive alternatives ->
        Set.unions (globalReferences scrutinee : globalReferences motive : map alternativeReferences alternatives)
    ByRun body -> globalReferences body
    _ -> Set.empty
  where
    alternativeReferences alternative = case alternative of
        ConstructorAlt reference _ body -> Set.insert (declarationOf reference) (globalReferences body)
        _ -> globalReferences (alternativeBody alternative)

-- | the declaration that introduces a name: a constructor is introduced by its datatype.
declarationOf :: GlobalRef -> GlobalRef
declarationOf reference = case reference of
    ConstructorRef owner _ -> DataRef owner
    _ -> reference

{- | every declaration that needs a datatype to exist, directly or through other declarations.
the datatype itself is one of them. a declaration needs what its type, its body, its witness, its
kind and its constructor types name, whether or not a reduction would remove the name.
-}
dependentsOf :: GlobalEnv -> Identifier -> Set GlobalRef
dependentsOf env datatype = grow Set.empty [DataRef datatype]
  where
    users = declarationUsers env
    grow known pending = case pending of
        [] -> known
        reference : rest
            | Set.member reference known -> grow known rest
            | otherwise -> grow (Set.insert reference known) (Set.toList (Map.findWithDefault Set.empty reference users) ++ rest)

-- | for each declaration, the declarations that name it.
declarationUsers :: GlobalEnv -> Map GlobalRef (Set GlobalRef)
declarationUsers env =
    Map.fromListWith
        Set.union
        [ (used, Set.singleton user)
        | (user, term) <- declarationTerms env
        , used <- Set.toList (globalReferences term)
        ]

-- | every term of the environment with the declaration it belongs to.
declarationTerms :: GlobalEnv -> [(GlobalRef, Term)]
declarationTerms env =
    [ (DefinitionRef name, term)
    | table <- [globalTypes env, globalDefinitions env, globalPartialWitnesses env, globalPartialBodies env]
    , (name, term) <- Map.toList table
    ]
        ++ [ (DataRef name, term)
           | (name, declaration) <- Map.toList (globalDataDeclarations env)
           , term <- coreDataType declaration : Map.elems (coreDataConstructors declaration)
           ]
