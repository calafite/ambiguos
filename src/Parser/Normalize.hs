{-# LANGUAGE OverloadedStrings #-}

module Parser.Normalize
    ( normalizePatterns
    , normalizePattern
    , normalizeStatement
    , normalizeTypeSugar
    ) where

import AST (CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), Literal (..), Pattern (..), RecordField (..), Statement (..), Visibility (..))
import qualified Data.Text as Text

-- | Normalize tuple patterns into nested `Pair`/`Unit` constructor patterns so
-- that the existing constructor-matching machinery (type checking and
-- evaluation) handles tuple `let` bindings and tuple lambdas without
-- special-casing `PatTuple` everywhere.  This mirrors `tupleValue` for
-- expressions: `()` ~ `Unit`, `(x, y)` ~ `Pair x y`, `(x, y, z)` ~
-- `Pair x (Pair y z)`, etc.
normalizePatterns :: Expression -> Expression
normalizePatterns expr = case expr of
    Case target mMotive branches ->
        Case (normalizePatterns target)
            ((\(n, t) -> (n, normalizePatterns t)) <$> mMotive)
            (map normalizeBranch branches)
    Lambda vis param mType body ->
        Lambda vis param (normalizePatterns <$> mType) (normalizePatterns body)
    Pi vis param dom codom ->
        Pi vis param (normalizePatterns dom) (normalizePatterns codom)
    Application vis f a -> Application vis (normalizePatterns f) (normalizePatterns a)
    Let param mType def body ->
        Let param (normalizePatterns <$> mType) (normalizePatterns def) (normalizePatterns body)
    Annotation term ty -> Annotation (normalizePatterns term) (normalizePatterns ty)
    ByRun inner -> ByRun (normalizePatterns inner)
    Located sp inner -> Located sp (normalizePatterns inner)
    other -> other

normalizeBranch :: CaseBranch -> CaseBranch
normalizeBranch (CaseBranch pat rhss wheres) =
    CaseBranch (normalizePattern pat) (map normalizeRhs rhss) (map normalizeStatement wheres)

normalizeRhs :: GuardedRhs -> GuardedRhs
normalizeRhs (GuardedRhs guards body) = GuardedRhs (map normalizeGuard guards) (normalizePatterns body)

normalizeGuard :: Guard -> Guard
normalizeGuard (BoolGuard expr) = BoolGuard (normalizePatterns expr)
normalizeGuard (PatGuard pat expr) = PatGuard (normalizePattern pat) (normalizePatterns expr)

normalizePattern :: Pattern -> Pattern
normalizePattern (PatTuple []) = PatCon (Identifier "Unit") []
normalizePattern (PatTuple [p]) = normalizePattern p
normalizePattern (PatTuple [p1, p2]) =
    PatCon (Identifier "Pair") [normalizePattern p1, normalizePattern p2]
normalizePattern (PatTuple (p1 : p2 : rest)) =
    PatCon (Identifier "Pair")
        [ normalizePattern p1
        , normalizePattern (PatTuple (p2 : rest))
        ]
normalizePattern (PatList pats) =
    foldr (\pat rest -> PatCon (Identifier ":") [normalizePattern pat, rest]) (PatCon (Identifier "[]") []) pats
normalizePattern (PatLit (LitString str)) =
    foldr (\char rest -> PatCon (Identifier ":") [PatLit (LitChar char), rest]) (PatCon (Identifier "[]") []) (Text.unpack str)
normalizePattern (PatCon n ps) = PatCon n (map normalizePattern ps)
normalizePattern (PatAs n p) = PatAs n (normalizePattern p)
normalizePattern p = p

normalizeStatement :: Statement -> Statement
normalizeStatement stmt = case stmt of
    Definition partial name mType body ->
        Definition partial name (normalizePatterns <$> mType) (normalizePatterns body)
    FunctionDefinition partial name mType clauses ->
        FunctionDefinition partial name (normalizePatterns <$> mType)
            (map normalizeClause clauses)
    FunctionClause clause ->
        FunctionClause (normalizeClause clause)
    TypeSignature name ty ->
        TypeSignature name (normalizePatterns ty)
    DataDeclaration name params univ constructors derived ->
        DataDeclaration name params (normalizePatterns univ)
            (map normalizeDataConstructor constructors) derived
    RecordDeclaration name params univ fields mConName derived ->
        RecordDeclaration name params (normalizePatterns univ)
            (map normalizeRecordField fields) mConName derived
    ClassDeclaration name superclasses params univ fields methods ->
        ClassDeclaration name (map normalizePatterns superclasses) (map normalizeClassParam params) (normalizePatterns univ)
            (map normalizeRecordField fields) (map normalizeClassMethod methods)
    InstanceDeclaration className params headType methods ->
        InstanceDeclaration className params (normalizePatterns headType)
            (map normalizeInstanceMethod methods)
    Evaluation expr -> Evaluation (normalizePatterns expr)
    TypeAlias name params body ->
        TypeAlias name params (normalizePatterns body)
    other -> other

normalizeDataConstructor :: (Identifier, Expression) -> (Identifier, Expression)
normalizeDataConstructor (cName, cType) = (cName, normalizePatterns cType)

normalizeRecordField :: RecordField -> RecordField
normalizeRecordField (RecordField n ty) = RecordField n (normalizePatterns ty)

normalizeClassParam :: (Visibility, Identifier, Maybe Expression) -> (Visibility, Identifier, Maybe Expression)
normalizeClassParam (vis, n, mTy) = (vis, n, normalizePatterns <$> mTy)

normalizeClassMethod :: (Identifier, [Clause]) -> (Identifier, [Clause])
normalizeClassMethod (n, clauses) = (n, map normalizeClause clauses)

normalizeInstanceMethod :: (Identifier, [Clause]) -> (Identifier, [Clause])
normalizeInstanceMethod (n, clauses) = (n, map normalizeClause clauses)

normalizeClause :: Clause -> Clause
normalizeClause (Clause name pats rhss wheres) =
    Clause name (map normalizePattern pats) (map normalizeRhs rhss) wheres


-- | Normalize the surface list type spelling `[a]` (parsed as `a : []`) in
-- the positions that always hold a type into the canonical `List a`
-- application. The arguments of an application are left alone: they may be
-- terms (`Id (List Nat) [Zero] [Zero]`), and the elaborator reads a
-- one-element list as the list type only where a type is expected.
normalizeTypeSugar :: Expression -> Expression
normalizeTypeSugar (Located spanInfo expression) = Located spanInfo (normalizeTypeSugar expression)
normalizeTypeSugar (Application Explicit (Application Explicit (Variable (Identifier ":")) element) (Variable (Identifier "[]"))) =
    Application Explicit (Variable (Identifier "List")) (normalizeTypeSugar element)
normalizeTypeSugar (Application visibility function argument) =
    Application visibility (normalizeTypeSugar function) argument
normalizeTypeSugar (Pi visibility name domain codomain) =
    Pi visibility name (normalizeTypeSugar domain) (normalizeTypeSugar codomain)
normalizeTypeSugar (Annotation expression expressionType) =
    Annotation (normalizeTypeSugar expression) (normalizeTypeSugar expressionType)
normalizeTypeSugar expression = expression
