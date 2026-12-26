{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-26

-- | the standard datatypes for core environments built by hand, written apart from the ones of the checker.
module StandardData (
    declarationOf,
    standardData,
    standardDataOrder,
    ident,
    dataType,
) where

import AST (Identifier (..), Visibility (..))
import Core.Syntax (DataDecl (..), GlobalRef (..), Term (..), typeSort)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text

-- | every datatype that a literal or a primitive operation names.
standardData :: Map.Map Identifier DataDecl
standardData = Map.fromList [(ident name, declarationOf name) | name <- ["List", "Bool", "Maybe", "Unit", "Nat"]]

-- | the declaration order for every datatype that a literal or primitive operation names.
standardDataOrder :: Map.Map Identifier [Identifier]
standardDataOrder =
    Map.fromList
        [ (ident "List", map ident ["[]", ":"])
        , (ident "Bool", map ident ["False", "True"])
        , (ident "Maybe", map ident ["Nothing", "Just"])
        , (ident "Unit", map ident ["Unit"])
        , (ident "Nat", map ident ["Zero", "Succ"])
        ]

-- | the standard declaration of a name.
declarationOf :: String -> DataDecl
declarationOf name = case name of
    "List" -> family [("[]", listOf 0), (":", Pi Explicit (Bound 0) (Pi Explicit (listOf 1) (listOf 2)))]
    "Maybe" -> family [("Nothing", maybeOf 0), ("Just", Pi Explicit (Bound 0) (maybeOf 1))]
    "Bool" -> plain [("False", dataType "Bool"), ("True", dataType "Bool")]
    "Unit" -> plain [("Unit", dataType "Unit")]
    _ -> plain [("Zero", dataType "Nat"), ("Succ", Pi Explicit (dataType "Nat") (dataType "Nat"))]
  where
    plain constructors = DataDecl typeSort 0 (named constructors)
    family constructors = DataDecl (Pi Explicit typeSort typeSort) 1 (Map.map (Pi Implicit typeSort) (named constructors))
    named constructors = Map.fromList [(ident constructorName, constructorType) | (constructorName, constructorType) <- constructors]
    listOf = Application Explicit (dataType "List") . Bound
    maybeOf = Application Explicit (dataType "Maybe") . Bound

-- | an identifier from its spelling.
ident :: String -> Identifier
ident = Identifier . Text.pack

-- | a datatype of the environment.
dataType :: String -> Term
dataType = Global . DataRef . ident
