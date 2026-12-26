{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-26

{- | the datatypes that literals and primitive operations use by name.

the type of a text literal and the types of the primitive operations name datatypes that the program
declares: a text is a list of characters and a comparison returns a truth value. the names are free in
a file without the prelude, so a program can declare them in another way, and then a literal would be a
member that no constructor builds. every place that gives a type to a literal or an operation asks here
first. the evaluator also packs lists of characters by the names of their two constructors, so no other
datatype may have constructors with these names.
-}
module TypeChecker.BuiltinData (
    requireBuiltinData,
    requireOperationData,
    checkListConstructors,
) where

import AST (Expression (..), Identifier (..), UniverseLevel (..), Visibility (..))
import Control.Monad (unless, when)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Substitution (freeVariables)
import TypeChecker.Meta (unfoldApp)
import TypeChecker.Types (Context (..), DataInfo (..), Elab, TypeError (..), throwError)

-- | what a field of a standard constructor holds: a member of the parameter, or of the datatype itself.
data Field
    = Element
    | Itself
    deriving (Eq)

-- | the number of parameters of each standard datatype, with the fields of its constructors.
standardShapes :: Map.Map Identifier (Int, [Identifier], Map.Map Identifier [Field])
standardShapes =
    Map.fromList
        [ (Identifier "Unit", (0, [Identifier "Unit"], Map.fromList [(Identifier "Unit", [])]))
        , (Identifier "Bool", (0, [Identifier "False", Identifier "True"], Map.fromList [(Identifier "False", []), (Identifier "True", [])]))
        , (Identifier "Nat", (0, [Identifier "Zero", Identifier "Succ"], Map.fromList [(Identifier "Zero", []), (Identifier "Succ", [Itself])]))
        , (Identifier "Maybe", (1, [Identifier "Nothing", Identifier "Just"], Map.fromList [(Identifier "Nothing", []), (Identifier "Just", [Element])]))
        , (Identifier "List", (1, [Identifier "[]", Identifier ":"], Map.fromList [(Identifier "[]", []), (Identifier ":", [Element, Itself])]))
        ]

{- | refuse a type of a literal or an operation when a datatype that it names is not the standard one.
a name that is not declared, or that stands for another type, is refused as well.
-}
requireBuiltinData :: Context -> Expression -> Elab ()
requireBuiltinData context builtinType =
    mapM_ requireStandard (Set.toList (Set.intersection (Map.keysSet standardShapes) (freeVariables builtinType)))
  where
    requireStandard name = unless (maybe False (isStandard name) (Map.lookup name (contextData context))) (throwError (NonstandardData name))

-- | the same check for a name with its declared type, when the name stands for a primitive operation.
requireOperationData :: Context -> Identifier -> Expression -> Elab ()
requireOperationData context name declaredType = case Map.lookup name (contextValues context) of
    Just (PrimOp _) -> requireBuiltinData context declaredType
    _ -> pure ()

{- | refuse the constructors of lists in any datatype but the standard list. the evaluator reads them by name
and keeps a list of characters as a text, which has no place for other fields.
-}
checkListConstructors :: Identifier -> DataInfo -> Elab ()
checkListConstructors dataName info =
    unless (dataName == listName && isStandard dataName info) (mapM_ (refuse . fst) (dataConstructors info))
  where
    listName = Identifier "List"
    refuse constructor = when (constructor `elem` [Identifier "[]", Identifier ":"]) (throwError (misuse constructor))
    misuse constructor
        | dataName == listName = NonstandardData dataName
        | otherwise = ReservedListConstructor dataName constructor

{- | tell whether a declaration has the standard shape of a name: its parameters are types, it has no index,
it lives in the lowest universe of types, and it has exactly the standard constructors.
-}
isStandard :: Identifier -> DataInfo -> Bool
isStandard name info = case Map.lookup name standardShapes of
    Nothing -> False
    Just (parameterCount, constructorOrder, constructors) ->
        length (dataParams info) == parameterCount
            && all (\(visibility, _, kind) -> visibility == Explicit && kind == Universe TypeLevel) (dataParams info)
            && null (dataIndices info)
            && dataUniverse info == Universe TypeLevel
            && map fst (dataConstructors info) == constructorOrder
            && Map.fromList [(constructor, constructorFields name parameters constructorType) | (constructor, constructorType) <- dataConstructors info] == Map.map Just constructors
  where
    parameters = [parameter | (_, parameter, _) <- dataParams info]

{- | the fields of a constructor, given the name of its datatype and its parameters, or nothing when a field
or the result is anything else than a parameter or the datatype at its own parameters.
-}
constructorFields :: Identifier -> [Identifier] -> Expression -> Maybe [Field]
constructorFields name parameters constructorType = case constructorType of
    Located _ inner -> constructorFields name parameters inner
    Pi Explicit binder domain codomain
        | binder `notElem` name : parameters -> (:) <$> field domain <*> constructorFields name parameters codomain
    result
        | isItself result -> Just []
    _ -> Nothing
  where
    isItself expression = unfoldApp expression == (Variable name, [(Explicit, Variable parameter) | parameter <- parameters])
    field domain
        | isItself domain = Just Itself
        | any ((== domain) . Variable) parameters = Just Element
        | otherwise = Nothing
