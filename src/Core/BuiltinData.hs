{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-26

{- | the datatypes that the types of literals and primitive operations name.

the core has no datatype of its own except the empty one. a string literal is a list of characters
and a comparison returns a truth value, so their types name datatypes that the program declares, and
the values the core computes are built from the constructors of those datatypes. both are only right
for one declaration of each name, which is written here. with another one a literal could be a member
of a type that no constructor builds.
-}
module Core.BuiltinData (
    builtinDeclaration,
) where

import AST (Identifier (..), Visibility (..))
import Core.Syntax (DataDecl (..), GlobalRef (..), Term (..), typeSort)
import qualified Data.Map.Strict as Map

-- | the declaration and constructor order that each standard name must have, or nothing for other names.
builtinDeclaration :: Identifier -> Maybe ([Identifier], DataDecl)
builtinDeclaration name = case name of
    Identifier "Unit" -> Just (plain [(Identifier "Unit", itself)])
    Identifier "Bool" -> Just (plain [(Identifier "False", itself), (Identifier "True", itself)])
    Identifier "Nat" -> Just (plain [(Identifier "Zero", itself), (Identifier "Succ", Pi Explicit itself itself)])
    Identifier "Maybe" -> Just (overType [(Identifier "Nothing", applied 0), (Identifier "Just", Pi Explicit (Bound 0) (applied 1))])
    Identifier "List" -> Just (overType [(Identifier "[]", applied 0), (Identifier ":", Pi Explicit (Bound 0) (Pi Explicit (applied 1) (applied 2)))])
    Identifier "Acc" -> Just ([Identifier "AccIntro"], DataDecl accDataType 2 (Map.singleton (Identifier "AccIntro") accIntroType))
    _ -> Nothing
  where
    itself = Global (DataRef name)
    {- applies the datatype to one bound parameter. -}
    applied = Application Explicit itself . Bound
    {- applies a term to two explicit arguments. -}
    apply2 f a b = Application Explicit (Application Explicit f a) b
    {- applies a term to three explicit arguments. -}
    apply3 f a b c = Application Explicit (apply2 f a b) c
    {- builds the closed type of the standard accessibility family. -}
    accDataType =
        Pi Explicit typeSort
            $ Pi Explicit (Pi Explicit (Bound 0) (Pi Explicit (Bound 1) Prop))
            $ Pi Explicit (Bound 1) Prop
    {- builds the closed type of the standard accessibility constructor. -}
    accIntroType =
        Pi Implicit typeSort
            $ Pi Implicit (Pi Explicit (Bound 0) (Pi Explicit (Bound 1) Prop))
            $ Pi Explicit (Bound 1)
            $ Pi Explicit (Pi Explicit (Bound 2) (Pi Explicit (apply2 (Bound 2) (Bound 0) (Bound 1)) (apply3 itself (Bound 4) (Bound 3) (Bound 1))))
            $ apply3 itself (Bound 3) (Bound 2) (Bound 1)
    {- builds a declaration for a datatype without parameters. -}
    plain constructors = (map fst constructors, DataDecl typeSort 0 (Map.fromList constructors))
    {- builds a declaration for a datatype with one type parameter. -}
    overType constructors = (map fst constructors, DataDecl (Pi Explicit typeSort typeSort) 1 (Map.map (Pi Implicit typeSort) (Map.fromList constructors)))
