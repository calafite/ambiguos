{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-16
-- modified: 2026-12-27

module TypeChecker.Diagnostics (
    renderGoals,
    renderGoalsWith,
    renderGoalWith,
    renderTypeDiagnostic,
) where

import AST (
    CaseBranch (..),
    Expression (..),
    Guard (..),
    GuardedRhs (..),
    Identifier (..),
    UniverseLevel (..),
    Visibility (..),
    identifierForBindingKey,
    recordUpdateBinder,
 )
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import Diagnostics (formatSourceSnippet)
import Pretty (
    PrettyConfig (..),
    defaultPrettyConfig,
    prettyExpressionWith,
    prettyIdentifier,
 )
import TypeChecker.RecursionFailure (RecursionFailure (..), RejectedArgument (..), SizeFailure (..))
import TypeChecker.Types (
    Goal (..),
    TypeDiagnostic (..),
    TypeError (..),
 )

{- | the arguments of a recursive call that are not smaller, one per line, each with its reason.
a call without explicit arguments has nothing that could be smaller, and the text says so.
-}
recursionFailureText :: (Expression -> Text) -> RecursionFailure -> Text
recursionFailureText render failure = case failureArguments failure of
    [] -> "\n  the call to '" <> prettyIdentifier (failureCallee failure) <> "' is given no argument that could be smaller, or its arguments get smaller in no fixed order"
    arguments -> "\n  in a call to '" <> prettyIdentifier (failureCallee failure) <> "':" <> foldMap argumentText arguments
  where
    argumentText argument =
        "\n    argument "
            <> Text.pack (show (rejectedPosition argument))
            <> ", '"
            <> render (rejectedArgument argument)
            <> "', is not smaller: "
            <> reasonText (rejectedReason argument)
    reasonText reason = case reason of
        TypeWithoutSize declaredType -> "its declared type '" <> render declaredType <> "' is neither a datatype nor Int, so its values have no size"
        FieldWithoutSize constructor -> "it comes from a field of '" <> prettyIdentifier constructor <> "' that is not declared with the datatype itself"
        SameSize position -> "it can be as large as parameter " <> Text.pack (show position) <> " of the caller"
        UnknownSize -> "it is not a recursive field of a matched parameter"

renderGoals :: [Goal] -> Text
renderGoals = renderGoalsWith defaultPrettyConfig

renderGoalsWith :: PrettyConfig -> [Goal] -> Text
renderGoalsWith cfg goals = Text.concat (map (renderGoalWith cfg) goals)

renderGoalWith :: PrettyConfig -> Goal -> Text
renderGoalWith cfg g =
    let nameTag = case goalName g of
            Just ident -> "?" <> prettyIdentifier ident
            Nothing -> "?" <> Text.pack (show (goalId g))
        header = "  \ESC[1;36m[" <> nameTag <> "]\ESC[0m\n"
        target = "    \ESC[1mExpected:\ESC[0m " <> prettyExpressionWith cfg (goalExpected g) <> "\n"
        refMap = goalRefinements g
        locals =
            if null (goalLocals g)
                then ""
                else
                    "    \ESC[1mContext:\ESC[0m\n"
                        <> Text.concat
                            [ "      "
                                <> prettyIdentifier v
                                <> " :: "
                                <> prettyExpressionWith cfg t
                                <> maybe "" (\val -> "  (= " <> prettyExpressionWith cfg val <> ")") (lookup key refMap)
                                <> "\n"
                            | (key, t) <- reverse (goalLocals g)
                            , let v = identifierForBindingKey key
                            ]
        constraints =
            if null (goalConstraints g)
                then ""
                else
                    "    \ESC[1mConstraints:\ESC[0m\n"
                        <> Text.concat
                            [ "      {{" <> prettyExpressionWith cfg c <> "}}\n"
                            | c <- reverse (goalConstraints g)
                            ]
     in header <> target <> locals <> constraints

resolveMetaNames :: Map Int Identifier -> TypeError -> Map Int Identifier
resolveMetaNames rawNames typeError =
    let usedIds = Set.toList (errorMetaIds typeError)
        namedEntries =
            [ (mId, name)
            | mId <- usedIds
            , Just name <- [Map.lookup mId rawNames]
            ]
        grouped =
            Map.fromListWith (++) [(name, [mId]) | (mId, name) <- namedEntries]
     in Map.fromList
            [ (mId, disambiguated name ids mId)
            | (name, ids) <- Map.toList grouped
            , mId <- ids
            ]
  where
    disambiguated (Identifier base) ids mId
        | length ids <= 1 = Identifier base
        | otherwise = Identifier (base <> Text.pack (show mId))

errorMetaIds :: TypeError -> Set Int
errorMetaIds typeError = case typeError of
    TypeMismatch expected actual -> Set.union (exprMetaIds expected) (exprMetaIds actual)
    ReflAccessFixMismatch expected actual _ -> Set.union (exprMetaIds expected) (exprMetaIds actual)
    DependentEliminationFailed left right -> Set.union (exprMetaIds left) (exprMetaIds right)
    ExpectedFunctionType actual -> exprMetaIds actual
    UnexpectedNonExplicitArgument _ actual -> exprMetaIds actual
    ExpectedUniverse actual -> exprMetaIds actual
    CannotSynthesizeType term -> exprMetaIds term
    CannotMatchOnNonDataType term -> exprMetaIds term
    ExpectedDataType term -> exprMetaIds term
    NotARecordValue _ term -> exprMetaIds term
    NoInstanceFound domain -> exprMetaIds domain
    AmbiguousInstance domain _ -> exprMetaIds domain
    OccursCheckFailed i term -> Set.insert i (exprMetaIds term)
    ScopeEscapeFailed i _ term -> Set.insert i (exprMetaIds term)
    InvalidConstructorReturnType _ _ expr -> exprMetaIds expr
    MissingPartialWitness _ expr -> exprMetaIds expr
    ByRunNotClosed expr _ -> exprMetaIds expr
    ByRunUnstratified expr _ -> exprMetaIds expr
    ByRunImpure expr _ -> exprMetaIds expr
    ByRunDidNotReturnTrue expr _ -> exprMetaIds expr
    ByRunStepLimitExceeded expr _ -> exprMetaIds expr
    ByRunEvaluationFailed expr _ -> exprMetaIds expr
    UnsolvedMetavariable i -> Set.singleton i
    CannotSynthesizeImplicit _ expected -> exprMetaIds expected
    _ -> Set.empty

exprMetaIds :: Expression -> Set Int
exprMetaIds expr = case expr of
    MetaVar i -> Set.singleton i
    Application _ f a -> Set.union (exprMetaIds f) (exprMetaIds a)
    Lambda _ _ ty body -> Set.union (maybe Set.empty exprMetaIds ty) (exprMetaIds body)
    Pi _ _ d c -> Set.union (exprMetaIds d) (exprMetaIds c)
    Let _ ty d b -> Set.unions [maybe Set.empty exprMetaIds ty, exprMetaIds d, exprMetaIds b]
    Case target mMotive branches ->
        Set.unions
            ( exprMetaIds target
                : maybe Set.empty (exprMetaIds . snd) mMotive
                : map branchMetaIds branches
            )
      where
        branchMetaIds (CaseBranch _ rhss _) = Set.unions (map rhsMetaIds rhss)
        rhsMetaIds (GuardedRhs guards body) = Set.unions (exprMetaIds body : map guardMetaIds guards)
        guardMetaIds (BoolGuard cond) = exprMetaIds cond
        guardMetaIds (PatGuard _ rhsExpr) = exprMetaIds rhsExpr
    Annotation t ty -> Set.union (exprMetaIds t) (exprMetaIds ty)
    ByRun inner -> exprMetaIds inner
    Located _ inner -> exprMetaIds inner
    Projection term _ -> exprMetaIds term
    RecordLiteral _ fields -> Set.unions (map (exprMetaIds . snd) fields)
    Tuple elements -> Set.unions (map exprMetaIds elements)
    _ -> Set.empty

renderMeta :: Map Int Identifier -> Int -> Text
renderMeta metaNames i = case Map.lookup i metaNames of
    Just (Identifier name) -> "?" <> name
    Nothing -> "?" <> Text.pack (show i)

renderMismatch :: PrettyConfig -> Expression -> Expression -> Text
renderMismatch cfg expected actual =
    let expText = prettyExpressionWith cfg expected
        actText = prettyExpressionWith cfg actual
        (expFinal, actFinal) =
            if expText == actText && not (prettyShowImplicits cfg)
                then
                    let explicitCfg = cfg{prettyShowImplicits = True}
                     in (prettyExpressionWith explicitCfg expected, prettyExpressionWith explicitCfg actual)
                else (expText, actText)
     in if not (Text.any (== '\n') expFinal)
            && not (Text.any (== '\n') actFinal)
            && Text.length expFinal + Text.length actFinal <= 50
            then "Type mismatch:\n  Expected: " <> expFinal <> "  |  Actual: " <> actFinal
            else "Type mismatch:\n  Expected: " <> expFinal <> "\n  Actual:   " <> actFinal

{- | the note added to a mismatch between two different type universes. a type
does not move up to a larger universe on its own, so the user is told to write
the universe the value lives in. it names nothing but the language itself.
-}
universeHint :: Expression -> Expression -> Text
universeHint expected actual = case (withoutLocations expected, withoutLocations actual) of
    (Universe expectedLevel, Universe actualLevel)
        | expectedLevel /= actualLevel && expectedLevel /= PropLevel && actualLevel /= PropLevel ->
            "\nUniverses are not cumulative: a type in one universe is not a type in another. Write the universe that the type lives in, or declare the type in the larger universe."
    _ -> ""
  where
    withoutLocations expression = case expression of
        Located _ inner -> withoutLocations inner
        other -> other

renderTypeError :: Map Int Identifier -> TypeError -> Text
renderTypeError rawMetaNames typeError =
    let resolvedNames = resolveMetaNames rawMetaNames typeError
        cfg = defaultPrettyConfig{prettyMetaNames = resolvedNames}
        exprText = prettyExpressionWith cfg
     in case typeError of
            UnboundVariable (Identifier name) ->
                "Unbound variable: '" <> name <> "'"
            QualifiedImportClash (Identifier name) qualifiedNames ->
                "Definition of '"
                    <> name
                    <> "' clashes with the imported "
                    <> Text.intercalate ", " ["'" <> qualified <> "'" | Identifier qualified <- qualifiedNames]
                    <> ", whose module also calls it '"
                    <> name
                    <> "'; types and constructors are identified by"
                    <> " their module-internal name, so rename the local definition"
            TypeMismatch expected actual ->
                renderMismatch cfg expected actual <> universeHint expected actual
            ReflAccessFixMismatch expected actual stuckName ->
                renderMismatch cfg expected actual
                    <> "\n'"
                    <> maybe "Acc.fix" prettyIdentifier stuckName
                    <> "' is defined by well founded recursion, which Refl does not unfold. Use wellFoundedFixEq, or byRun for a test, or define it with measureFix."
            DependentEliminationFailed left right ->
                "Dependent elimination failed: a match cannot solve the equation\n  "
                    <> exprText left
                    <> "\n  =\n  "
                    <> exprText right
                    <> "\nA match solves an equation only by substituting a variable or by the injectivity and disjointness of the constructors of data; a type former and the class of an element in a quotient are neither injective nor disjoint."
            ExpectedFunctionType actual ->
                "Expected a function (Pi) type, but encountered:\n  "
                    <> exprText actual
            UnexpectedNonExplicitArgument visibility actual ->
                let (kind, syntax) = case visibility of
                        Instance -> ("instance", "{{...}}")
                        _ -> ("implicit", "{...}")
                 in "Unexpected "
                        <> kind
                        <> " argument "
                        <> syntax
                        <> ": the function has no "
                        <> kind
                        <> " parameter here; its type is:\n  "
                        <> exprText actual
            ExpectedUniverse actual ->
                "Expected a Type universe, but encountered:\n  "
                    <> exprText actual
            CannotSynthesizeType term ->
                "Cannot synthesize type for unannotated expression:\n  "
                    <> exprText term
                    <> "\nProvide an explicit type annotation: (term :: Type)"
            CannotMatchOnNonDataType term ->
                "Cannot pattern match on non-data type: " <> exprText term
            ExpectedDataType term ->
                "Expected a record/data value, but encountered: " <> exprText term
            UnknownField (Identifier field) (Identifier recName) ->
                "Unknown field '" <> field <> "' on record '" <> recName <> "'"
            MethodDeclaredLater (Identifier methodName) (Identifier className) ->
                "Method '" <> methodName <> "' is declared later in class '" <> className <> "'"
            MissingField (Identifier field) (Identifier recName) ->
                "Missing field '" <> field <> "' in a literal of record '" <> recName <> "'"
            DuplicateField (Identifier field) (Identifier recName) ->
                "Field '" <> field <> "' of record '" <> recName <> "' is given more than once"
            NestedFieldInLiteral (Identifier field) (Identifier recName) ->
                "Field path '"
                    <> field
                    <> "' in a literal of record '"
                    <> recName
                    <> "': nested field paths are only allowed in record updates"
            NotARecordValue subject term ->
                let subjectText
                        | subject == recordUpdateBinder = "the updated expression"
                        | otherwise = "'" <> prettyIdentifier subject <> "'"
                 in "Record update syntax needs a record, but " <> subjectText <> " has type:\n  " <> exprText term
            RecordUpdateDependency (Identifier recName) (Identifier updated) (Identifier dependent) ->
                "Cannot update field '"
                    <> updated
                    <> "' of record '"
                    <> recName
                    <> "' without also updating field '"
                    <> dependent
                    <> "', whose type depends on it"
            NoInstanceFound domain ->
                "No instance found for " <> exprText domain
            AmbiguousInstance domain names ->
                "Ambiguous instances for " <> exprText domain <> ": " <> Text.intercalate ", " (map prettyIdentifier names)
            NegationNotPrimitive kind ->
                "A prefix minus before a value of type " <> exprText (PrimType kind) <> " is the primitive negation, so an instance of 'Neg' for this type has to be that negation"
            NonExhaustivePatternMatch (Identifier dataTypeName) missing ->
                let primitiveName = case dataTypeName of
                        "PTInt" -> Just "Int"
                        "PTFloat" -> Just "Float"
                        "PTChar" -> Just "Char"
                        "PTArray" -> Just "Array"
                        "Int" -> Just "Int"
                        "Float" -> Just "Float"
                        "Char" -> Just "Char"
                        _ -> Nothing
                    typeDescription =
                        case primitiveName of
                            Just name -> "primitive type '" <> name <> "'"
                            Nothing -> "data type '" <> dataTypeName <> "'"
                 in case missing of
                        [Identifier "_"] ->
                            "Non-exhaustive pattern match on " <> typeDescription <> ". Missing a catch-all pattern."
                        _ ->
                            "Non-exhaustive pattern match on "
                                <> typeDescription
                                <> ". Missing constructor(s):\n  "
                                <> Text.intercalate ", " (map prettyIdentifier missing)
            UnknownConstructor (Identifier dName) (Identifier cName) ->
                "Constructor '" <> cName <> "' does not belong to data type '" <> dName <> "'"
            NonStrictlyPositive (Identifier dName) (Identifier cName) ->
                "Non-strictly positive occurrence of '"
                    <> dName
                    <> "' in constructor '"
                    <> cName
                    <> "'"
            DatatypeInResultArgument (Identifier dName) (Identifier occurring) ->
                "Invalid return type: a constructor of '"
                    <> dName
                    <> "' mentions '"
                    <> occurring
                    <> "' in an argument of the type it returns, and a data type cannot occur there while it is being declared"
            InvalidConstructorReturnType (Identifier dName) (Identifier cName) returnType ->
                "Constructor '"
                    <> cName
                    <> "' of data type '"
                    <> dName
                    <> "' must return an application of '"
                    <> dName
                    <> "', but returns:\n  "
                    <> exprText returnType
            GroupSortMismatch (Identifier first) firstLevel (Identifier other) otherLevel ->
                "Datatypes that need each other must live in one sort: '"
                    <> first
                    <> "' is in "
                    <> exprText (Universe firstLevel)
                    <> " and '"
                    <> other
                    <> "' is in "
                    <> exprText (Universe otherLevel)
            ReservedDataTypeName (Identifier dName) ->
                "Cannot declare built-in data type '" <> dName <> "'"
            NonstandardData (Identifier dName) ->
                "The datatype '" <> dName <> "' is not the one that literals, primitive operations and built-in constants use; import the prelude or declare it as there"
            ReservedListConstructor (Identifier dName) (Identifier constructor) ->
                "The datatype '" <> dName <> "' cannot have the constructor '" <> constructor <> "', which belongs to the standard list; give it another name"
            CannotRedefineName (Identifier name) ->
                "Cannot redefine existing data type or constructor '" <> name <> "'"
            CannotDerive (Identifier className) (Identifier typeName) reason ->
                "Cannot derive " <> className <> " for " <> typeName <> " because " <> reason
            NonTerminatingDefinition (Identifier name) failure ->
                "Non-terminating definition: recursive calls to '"
                    <> name
                    <> "' do not apply a structurally decreasing argument"
                    <> foldMap (recursionFailureText exprText) failure
            MissingPartialWitness (Identifier name) codomain ->
                "Partial definition '"
                    <> name
                    <> "' requires a total witness of inhabitation for its return type:\n  "
                    <> exprText codomain
            DependentMutualPartial (Identifier memberName) (Identifier partialName) ->
                "Type of '"
                    <> memberName
                    <> "' in a mutual group cannot depend on partial definition '"
                    <> partialName
                    <> "'"
            ArityMismatch (Identifier cName) expected actual ->
                "Constructor '"
                    <> cName
                    <> "' expects "
                    <> Text.pack (show expected)
                    <> " arguments, but found "
                    <> Text.pack (show actual)
            OccursCheckFailed i term ->
                "Occurs check failed: " <> renderMeta resolvedNames i <> " occurs in " <> exprText term
            ScopeEscapeFailed i (Identifier var) term ->
                "Scope escape error: Variable '"
                    <> var
                    <> "' cannot appear in the solution for "
                    <> renderMeta resolvedNames i
                    <> " := "
                    <> exprText term
                    <> " because it was bound outside the metavariable's scope."
            VariableOutOfScope (Identifier var) ->
                "The variable '" <> var <> "' is used where nothing binds it. This is a fault of the checker, not of the program"
            SolutionsNotChecked ->
                "The solutions of the implicit arguments were not compared with their types. This is a fault of the checker, not of the program"
            UnsolvedMetavariable i ->
                "Unsolved metavariable: " <> renderMeta resolvedNames i
            CannotSynthesizeImplicit (Just (Identifier name)) expected ->
                "Cannot synthesize implicit argument '"
                    <> name
                    <> "' of type:\n  "
                    <> exprText expected
                    <> "\nNothing determines it. Write it explicitly with {...} or add a type annotation."
            CannotSynthesizeImplicit Nothing expected ->
                "Cannot synthesize a placeholder argument of type:\n  "
                    <> exprText expected
                    <> "\nNothing determines it. Write it explicitly or add a type annotation."
            UniverseInconsistency msg ->
                "Universe inconsistency: " <> msg
            ByRunNotClosed expr vars ->
                "byRun expression is not closed"
                    <> (if null vars then " (contains unsolved holes or metavariables)" else " (free locals: " <> Text.intercalate ", " (map prettyIdentifier vars) <> ")")
                    <> ":\n  "
                    <> exprText expr
            ByRunUnstratified expr deps ->
                "byRun expression is unstratified: depends on active definition(s) "
                    <> Text.intercalate ", " (map prettyIdentifier deps)
                    <> ":\n  "
                    <> exprText expr
            ByRunImpure expr op ->
                "byRun expression is impure (uses IO primitive '"
                    <> Text.pack (show op)
                    <> "'):\n  "
                    <> exprText expr
            ByRunDidNotReturnTrue expr actual ->
                "byRun expression did not evaluate to True (got "
                    <> actual
                    <> "):\n  "
                    <> exprText expr
            ByRunStepLimitExceeded expr limit ->
                "byRun expression exceeded the step limit of "
                    <> Text.pack (show limit)
                    <> " steps:\n  "
                    <> exprText expr
            ByRunEvaluationFailed expr msg ->
                "byRun expression failed during strict evaluation ("
                    <> msg
                    <> "):\n  "
                    <> exprText expr

renderTypeDiagnostic :: Maybe FilePath -> Maybe Text -> TypeDiagnostic -> Text
renderTypeDiagnostic mFile mSource diag =
    let tracePart =
            if null (diagTrace diag)
                then ""
                else "  " <> Text.intercalate "\n  " (diagTrace diag) <> "\n"
        errText = renderTypeError (diagMetaNames diag) (diagError diag)
        snippetPart = case (mSource, diagSpan diag) of
            (Just src, Just sp) -> formatSourceSnippet mFile src sp errText
            _ -> errText
     in tracePart <> snippetPart
