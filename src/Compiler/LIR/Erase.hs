{-# LANGUAGE OverloadedStrings #-}

-- | First erasure step: which types are computationally irrelevant, and the
-- runtime shape of every constructor. It does not lower terms yet.
module Compiler.LIR.Erase
    ( ErasureClass (..)
    , ConstructorTableError (..)
    , classifyType
    , buildConstructorTable
    ) where

import AST (Expression (..), Identifier, Visibility (..))
import Compiler.LIR (LConTag (..))
import Control.Monad (foldM)
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import TypeChecker.Types
    ( Context (..)
    , DataInfo (..)
    , extendContextType
    , resolveAlias
    , weakHeadNormalType
    )

data ErasureClass
    = Computational
    | ErasedType
    | ErasedProof
    | ErasedEmpty
    deriving (Eq, Show)

data ConstructorTableError
    = MissingConstructorType !Identifier
    | ConflictingConstructorTag !Identifier !LConTag !LConTag
    deriving (Eq, Show)

unlocated :: Expression -> Expression
unlocated expression = case expression of
    Located _ inner -> unlocated inner
    _ -> expression

-- | Peel leading Pis, then classify the head of what remains. A neutral type
-- variable @a :: Type@ is computational: only its own type is a universe.
classifyType :: Context -> Expression -> ErasureClass
classifyType context expression = case unlocated (weakHeadNormalType context expression) of
    Pi _ binder domain codomain -> classifyType (extendContextType binder domain context) codomain
    other -> classifyHead other
  where
    classifyHead term = case applicationHead term [] of
        (Universe _, _) -> ErasedType
        (Identity, arguments) | length arguments == 3 -> ErasedProof
        (VoidType, _) -> ErasedEmpty
        (Variable name, _)
            | Just info <- Map.lookup (resolveAlias context name) (contextData context)
            , null (dataConstructors info) ->
                ErasedEmpty
        _ -> Computational
    applicationHead term arguments = case unlocated term of
        Application _ function argument -> applicationHead function (argument : arguments)
        other -> (other, arguments)

-- | Constructors in data-declaration order get their zero-based index; a field
-- is kept at runtime iff it is explicit and computational.
buildConstructorTable :: Context -> Either ConstructorTableError (Map Identifier LConTag)
buildConstructorTable context = foldM addData Map.empty (Map.toAscList (contextData context))
  where
    addData table (_, info) =
        foldM addConstructor table (zip [0 ..] (dataConstructors info))
    addConstructor table (index, (name, _)) = do
        fullType <- maybe (Left (MissingConstructorType name)) Right (Map.lookup name (contextTypes context))
        let tag = LConTag index name (retainedFields context fullType)
        case Map.lookup name table of
            Just existing
                | existing /= tag -> Left (ConflictingConstructorTag name existing tag)
                | otherwise -> Right table
            Nothing -> Right (Map.insert name tag table)

retainedFields :: Context -> Expression -> Int
retainedFields context expression = case unlocated (weakHeadNormalType context expression) of
    Pi visibility binder domain codomain ->
        let kept = visibility == Explicit && classifyType context domain == Computational
         in fromEnum kept + retainedFields (extendContextType binder domain context) codomain
    _ -> 0
