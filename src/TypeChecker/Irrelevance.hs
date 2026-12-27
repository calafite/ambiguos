{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-26

{- | elaborator side of definitional proof irrelevance.

proofs of one proposition are interchangeable, so the elaborator must never
treat two distinct proofs as provably different. these helpers recognise
proposition datatypes from their declared sort; they read only the context and
never guess, so an unknown name or an unsolved sort answers no.
-}
module TypeChecker.Irrelevance (
    declaresProposition,
    isProposition,
    isPropConstructor,
    knownType,
    proofTypes,
    withUnknownBinders,
) where

import AST (Expression (..), Identifier (..), QuotientConstant (..), Visibility (..))
import qualified Data.Map.Strict as Map
import Substitution (freshLocalIdentifier, substitute)
import TypeChecker.Meta (orderedMetaIds, stripLocated, unfoldApp)
import TypeChecker.Primitives (accessSignature, axiomSignature, lowestTypeSort, pathSignature)
import TypeChecker.Types (Context (..), DataInfo (..), extendContextType, resolveAlias, typeConstructorContext, weakHeadNormalType)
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

{- | the types of two expressions, when the first is a proof of a proposition.

the elaborator may only identify two proofs after it has read the type of the
first from the context and seen that this type lives in the proposition sort.
the quotient constants are read through their signatures, so soundness and the
induction principle give proofs of the types their signatures state.
nothing is guessed: a form whose type is not read directly, a type with an
unsolved metavariable, data in a type and a proposition itself all answer
nothing. the caller must still show that the two types agree.
-}
proofTypes :: Context -> Expression -> Expression -> Maybe (Expression, Expression)
proofTypes context left right = do
    leftType <- knownType context left
    if hasUnsolved left || hasUnsolved leftType || not (isProposition context leftType)
        then Nothing
        else do
            rightType <- knownType context right
            if hasUnsolved right || hasUnsolved rightType then Nothing else Just (leftType, rightType)
  where
    hasUnsolved = not . null . orderedMetaIds

{- | tell whether a non-local name denotes a declared datatype or record,
directly or through an alias. such a name has no certain reading as a term
without an expected type, even when a constructor shares its name.
-}
isDatatypeName :: Context -> Identifier -> Bool
isDatatypeName context name
    | name `elem` contextLocals context = False
    | otherwise =
        let canonical = resolveAlias context name
         in Map.member canonical (contextData context) || Map.member canonical (contextRecords context)

{- | read the type of an expression straight from the context.

variables and applications of them are understood: an application needs its
function type to be a product with the same visibility. a name that denotes a
datatype (including one shared with a constructor, directly or through an alias)
answers nothing because it has no certain reading as a term without an expected
type. a function whose parameter type is written has the product type of that
parameter over the type of its body. the path eliminator and the empty
eliminator are read through their signatures, whose result is the motive or the
type they are given. every other form answers nothing.
-}
knownType :: Context -> Expression -> Maybe Expression
knownType context expression = case stripLocated expression of
    Variable name
        | isDatatypeName context name -> Nothing
        | otherwise -> Map.lookup name (contextTypes context)
    Application Explicit function endpoint
        | (Reflexivity, [(Explicit, domain)]) <- unfoldApp function ->
            Just (Application Explicit (Application Explicit (Application Explicit Identity domain) endpoint) endpoint)
    J -> pathSignature J lowestTypeSort lowestTypeSort
    Abort -> pathSignature Abort lowestTypeSort lowestTypeSort
    Quotient constant -> pathSignature (Quotient constant) lowestTypeSort lowestTypeSort
    Axiom constant -> Just (axiomSignature constant)
    Access constant -> Just (accessSignature constant)
    ByRun boolExpr ->
        Just
            ( Application
                Explicit
                ( Application
                    Explicit
                    (Application Explicit Identity (Variable (Identifier "Bool")))
                    boolExpr
                )
                (Variable (Identifier "True"))
            )
    Case target (Just (binder, motiveType)) _ -> Just (substitute binder target motiveType)
    Application visibility function argument -> do
        functionType <- knownType context function
        instantiate context visibility argument functionType
    Lambda visibility parameter (Just domain) body -> do
        let (opened, renamedBody) = openApart context parameter body
        bodyType <- knownType (extendContextType opened domain context) renamedBody
        pure (Pi visibility opened domain bodyType)
    _ -> Nothing

{- | the variable that stands for a binder in a context, with what the binder scopes over renamed to it.
a binder with the number of a variable in scope is renamed: the types of other variables may mention
that variable, and they would be read as mentioning the binder.
-}
openApart :: Context -> Identifier -> Expression -> (Identifier, Expression)
openApart context binder body
    | Map.member binder (contextTypes context) = (opened, substitute binder (Variable opened) body)
    | otherwise = (binder, body)
  where
    opened = freshLocalIdentifier binder (Map.keysSet (contextTypes context))

-- | tell whether a type is the identity type applied to its type and both ends.
isIdentityType :: Expression -> Bool
isIdentityType ty = case unfoldApp ty of
    (Identity, [(Explicit, _), (Explicit, _), (Explicit, _)]) -> True
    _ -> False

{- | read the kind of a type expression straight from the context.

a datatype name has its declared kind, a local binder its own type. as for
terms, only variables and applications of them are understood.
-}
knownKind :: Context -> Expression -> Maybe Expression
knownKind context expression = case stripLocated expression of
    Variable name
        | name `elem` contextLocals context -> Map.lookup name (contextTypes context)
        | otherwise -> Map.lookup name (contextTypes (typeConstructorContext context))
    Application visibility function argument -> do
        functionKind <- knownKind context function
        instantiate context visibility argument functionKind
    _ -> Nothing

-- | apply a product type to one argument of the same visibility.
instantiate :: Context -> Visibility -> Expression -> Expression -> Maybe Expression
instantiate context visibility argument functionType = case functionType of
    Pi expected parameter _ codomain
        | expected == visibility -> Just (substitute parameter argument codomain)
    _ -> case weakHeadNormalType context functionType of
        Pi expected parameter _ codomain
            | expected == visibility -> Just (substitute parameter argument codomain)
        _ -> Nothing

{- | bind variables whose types are not known.

each name hides whatever the context said about it, so that it is never read as
a proof, a local or a definition. this is how the variables a case pattern
binds are entered when two case expressions are compared.
-}
withUnknownBinders :: [Identifier] -> Context -> Context
withUnknownBinders names context = foldr hide context names
  where
    hide name current =
        let shadowed = extendContextType name (Hole Nothing) current
         in shadowed{contextTypes = Map.delete name (contextTypes shadowed)}

{- | tell whether a type lives in the proposition sort.

a product is a proposition when its codomain is, whatever its domain, an
identity type is one over every type it can range over, and a quotient is one
when its carrier is, as in Lean. any other type needs a kind read from the
context that ends in the proposition sort.
-}
isProposition :: Context -> Expression -> Bool
isProposition context ty = case weakHeadNormalType context ty of
    Pi _ parameter domain codomain ->
        let (opened, renamedCodomain) = openApart context parameter codomain
         in isProposition (extendContextType opened domain context) renamedCodomain
    other | isIdentityType other -> True
    other | (Quotient QuotientType, [(Explicit, carrier), _]) <- unfoldApp other -> isProposition context carrier
    other -> case knownKind context other of
        Just kind -> case weakHeadNormalType context kind of
            Universe level -> isPropLevel level
            _ -> False
        Nothing -> False
