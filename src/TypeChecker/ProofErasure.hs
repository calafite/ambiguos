{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-23

{- | what the strict evaluator may leave unevaluated, decided by sort.

a value is a proof when its type lives in the proposition sort, and such a value
has no content at run time. this module reads the checked context once and
answers the questions the evaluator asks: which global names are proofs, which
written types are propositions, which constructor fields hold proofs, and which
constructors build a proposition whose fields are all proofs. the answer for a
name or type comes from its declared sort and never from the shape of a term, so
an unknown name, an unsolved sort or a local binder answers no.
-}
module TypeChecker.ProofErasure (
    strictErasure,
    explicitFieldFlags,
) where

import AST (Expression (..), Identifier, Visibility (..))
import qualified Data.Map.Lazy as Map
import qualified Data.Set as Set
import Evaluation.Strict (StrictErasure (..))
import TypeChecker.Irrelevance (declaresProposition, isProposition)
import TypeChecker.Meta (stripLocated)
import TypeChecker.Types (Context (..), DataInfo (..), extendContextType, resolveAlias, weakHeadNormalType)

{- | builds the erasure questions for a checked context.
the tables are lazy and shared, so each global type or constructor telescope is
read at most once however often a run asks about it. a local binder that shares
a name with a global is never a proof name, since its type is not the global one.
-}
strictErasure :: Context -> StrictErasure
strictErasure context =
    StrictErasure
        { erasureNameIsProof = \name -> lookupFlag proofNames name
        , erasureTypeIsProof = isProposition context
        , erasureConstructorFields = \name -> Map.findWithDefault [] (resolveAlias context name) fieldFlags
        , erasureProofConstructor = \name -> Set.member (resolveAlias context name) proofConstructors
        }
  where
    localNames = Set.fromList (contextLocals context)
    globalNames = Set.filter (`Set.notMember` localNames) (Map.keysSet (contextTypes context))
    proofNames = Map.fromSet (nameIsProof context) globalNames
    lookupFlag table name = Map.findWithDefault False name table || Map.findWithDefault False (resolveAlias context name) table
    fieldFlags =
        Map.fromList
            [ (constructor, explicitFieldFlags context constructorType)
            | info <- Map.elems (contextData context)
            , (constructor, constructorType) <- constructorTypes context info
            ]
    proofConstructors =
        Set.fromList
            [ constructor
            | info <- Map.elems (contextData context)
            , declaresProposition context info
            , [(constructor, _)] <- [dataConstructors info]
            , and (Map.findWithDefault [False] constructor fieldFlags)
            ]

{- | tells whether a global name stands for a proof.
its declared type must be a proposition, so a function into a proposition and a
constructor of a proposition are proofs, while data and types are not.
-}
nameIsProof :: Context -> Identifier -> Bool
nameIsProof context name = case Map.lookup name (contextTypes context) of
    Just declared -> isProposition context declared
    Nothing -> False

{- | pairs each constructor of a datatype with its declared type.
a constructor with no recorded type is left out, so it has no proof fields.
-}
constructorTypes :: Context -> DataInfo -> [(Identifier, Expression)]
constructorTypes context info =
    [ (constructor, declared)
    | (constructor, _) <- dataConstructors info
    , Just declared <- [Map.lookup constructor (contextTypes context)]
    ]

{- | one flag per explicit parameter of a declared type, true for a proof.
implicit and instance parameters are skipped, because a constructor keeps only
its explicit fields. each domain is judged in the scope of the parameters before
it, so a parameter that names a proposition makes a field of that name a proof.
-}
explicitFieldFlags :: Context -> Expression -> [Bool]
explicitFieldFlags context declared = case stripLocated (weakHeadNormalType context declared) of
    Pi visibility binder domain codomain ->
        let rest = explicitFieldFlags (extendContextType binder domain context) codomain
         in if visibility == Explicit then isProposition context domain : rest else rest
    _ -> []
