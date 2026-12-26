{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-26

{- | readable text for failures of the independent core.

the core reports failures as data. every failure is worded as a sentence that
names the definitions, constructors and types in surface syntax, never in the
printed form of the checker's own data. an exhausted conversion budget says
nothing about the program being wrong, only that two terms were too costly to
compare. a mismatch between terms that use a primitive operation the core does
not compute says the checker could not evaluate the operation, which the
elaborator did. both name the place where they happened.
-}
module Core.Explain (
    explainCoreError,
    explainValidationError,
    explainLowerError,
) where

import AST (CaseBranch (..), Identifier, Literal, PrimOp, Visibility (..))
import qualified AST
import Core.Check.Primitive (isComputed)
import Core.DatatypeGroup (GroupFault (..))
import Core.Error (CoreError (..))
import Core.Level (Level (..), levelNumeral)
import Core.Lower (LowerError (..), coreToSurface)
import Core.Syntax (CaseAlt (..), GlobalRef (..), Term (..), alternativeBody)
import Core.Validate (GlobalNamespace, ValidationError (..))
import Data.Text (Text)
import qualified Data.Set as Set
import qualified Data.Text as Text
import Pretty (prettyExpression, prettyIdentifier, prettyPattern)

{- | render a core failure.
an exhausted conversion budget becomes a sentence that says the check was not
finished, and every other failure is worded in surface syntax. a variable that
the failing term leaves free has no recorded name, so it reads as an underscore
followed by its distance from the term.
-}
explainCoreError :: CoreError -> Text
explainCoreError coreError = case coreError of
    ConversionFuelExhausted -> budgetSentence
    LevelComparisonExhausted -> levelLimitSentence
    UnboundBound position -> "variable number " <> Text.pack (show position) <> " is not bound"
    UnboundGlobal reference -> "the name " <> quotedReference reference <> " is not declared"
    ExpectedSort found -> "expected a type or a proposition, but found " <> termText found
    ExpectedPi found -> "expected a function, but its type is " <> termText found
    VisibilityMismatch expected found -> "expected " <> visibilityWord expected <> " argument, but found " <> visibilityWord found <> " argument"
    TypeMismatch expected found -> "type mismatch: expected " <> termText expected <> ", but found " <> termText found
    ExpectedDataType found -> "expected a datatype, but found " <> termText found
    PropEliminationForbidden name -> "cannot eliminate proposition " <> quotedName name <> " into Type"
    InvalidCaseMotive motive -> "the motive of a match is not a function over the matched value: " <> termText motive
    CaseMotiveVisibility position expected found -> "the motive of a match takes " <> visibilityWord found <> " argument number " <> number position <> ", but " <> visibilityWord expected <> " was needed"
    CaseMotiveDomain position expected found -> "the motive of a match takes " <> termText found <> " as argument number " <> number position <> ", but " <> termText expected <> " was needed"
    CaseMotiveResultNotType cause -> "the result of the motive of a match is not a type: " <> explainCoreError cause
    CaseAlternativeNotConstructor reference -> "a match alternative names " <> quotedReference reference <> ", which is not a constructor"
    CaseForeignConstructor owner reference -> "a match on " <> quotedName owner <> " has an alternative for " <> quotedReference reference <> ", a constructor of another datatype"
    UnknownCaseConstructor owner name -> "the datatype " <> quotedName owner <> " has no constructor " <> quotedName name
    DuplicateCaseAlternative reference -> "the constructor " <> quotedReference reference <> " has two alternatives in one match"
    MissingCaseAlternatives owner missing -> "a match on " <> quotedName owner <> " has no alternative for " <> Text.intercalate ", " (map quotedReference missing)
    CaseBinderCount reference expected found -> "the alternative for " <> quotedReference reference <> " binds " <> number found <> " variables, but the constructor has " <> number expected <> " fields"
    CaseAlternativeForm alternative -> "this match cannot have " <> alternativeText alternative
    DuplicateLiteralAlternative literal -> "the literal " <> literalText literal <> " has two alternatives in one match"
    LiteralAlternativeType literal expected found -> "the literal " <> literalText literal <> " has type " <> termText found <> ", but the match is on " <> termText expected
    MissingDefaultAlternative matched -> "a match on a value of type " <> termText matched <> " needs a default alternative"
    MultipleDefaultAlternatives -> "a match has more than one default alternative"
    MisplacedDefaultAlternative -> "a match has an alternative after its default, which can never run"
    MissingReflAlternative -> "a match on an identity proof has no alternative for reflexivity"
    DuplicateReflAlternative -> "a match on an identity proof has two alternatives for reflexivity"
    ByRunNotClosed expression -> "a byRun expression is not closed: " <> termText expression
    ByRunComputesFalse expression -> "a run gave True for this expression, and the core computes it to False: " <> termText expression
    UnrecordedByRunFact expression -> "no run fact is recorded for the byRun expression " <> termText expression
    InvalidCharacter code -> "the code point " <> Text.pack (show code) <> " is a surrogate and not a character"
    NonstandardData name -> "the datatype '" <> prettyIdentifier name <> "' is not the one that literals, primitive operations and built-in constants use"

{- | render a validation failure, naming where an exhausted budget happened.

a failure that wraps an exhausted conversion budget says which type,
definition, datatype or constructor could not be checked. every other failure
is worded in surface syntax.
-}
explainValidationError :: ValidationError -> Text
explainValidationError validationError = case budgetPlace validationError of
    Just place -> "could not finish checking " <> place <> ": " <> budgetSentence
    Nothing -> case levelLimitPlace validationError of
        Just place -> "could not finish checking " <> place <> ": " <> levelLimitSentence
        Nothing -> case primitivePlace validationError of
            Just (place, operation) -> "could not finish checking " <> place <> ": " <> primitiveSentence operation
            Nothing -> validationSentence validationError

-- | the sentence for a validation failure that has no special explanation.
validationSentence :: ValidationError -> Text
validationSentence validationError = case validationError of
    DuplicateGlobalName name namespaces -> "the name " <> quotedName name <> " is declared more than once, as " <> Text.intercalate " and " (map namespaceWord namespaces)
    ConstructorInMultipleData name owners -> "the constructor " <> quotedName name <> " belongs to more than one datatype: " <> Text.intercalate ", " (map quotedName owners)
    InvalidGlobalType name cause -> "the type of " <> quotedName name <> " is not valid: " <> explainCoreError cause
    DefinitionWithoutType name -> "the definition " <> quotedName name <> " has no type"
    DefinitionOfDataConstant name -> "the name " <> quotedName name <> " is a datatype or constructor and cannot also be defined"
    InvalidGlobalDefinition name cause -> "the definition " <> quotedName name <> " is not valid: " <> explainCoreError cause
    InvalidDataType name cause -> "the datatype " <> quotedName name <> " is not valid: " <> explainCoreError cause
    DataResultNotSort name found -> "the datatype " <> quotedName name <> " must end in a type or a proposition, but ends in " <> termText found
    InvalidDataParameterCount name parameters total -> "the datatype " <> quotedName name <> " has " <> number parameters <> " uniform parameters, but only " <> number total <> " arguments"
    InvalidConstructorType owner name cause -> "the constructor " <> quotedName name <> " of " <> quotedName owner <> " is not valid: " <> explainCoreError cause
    ConstructorTelescopeTooShort owner name binders parameters -> "the constructor " <> quotedName name <> " of " <> quotedName owner <> " has " <> number binders <> " arguments, fewer than the " <> number parameters <> " parameters of its datatype"
    ConstructorResultMismatch owner name found -> "the constructor " <> quotedName name <> " of " <> quotedName owner <> " must return an application of " <> quotedName owner <> ", but returns " <> termText found
    ConstructorResultArity owner name expected found -> "the constructor " <> quotedName name <> " of " <> quotedName owner <> " returns " <> number found <> " arguments, but the datatype takes " <> number expected
    ConstructorResultVisibility owner name position expected found -> "the constructor " <> quotedName name <> " of " <> quotedName owner <> " gives argument number " <> number position <> " of its result " <> visibilityWord found <> " visibility, but the datatype declares " <> visibilityWord expected
    NonUniformDataParameter owner name position expected found -> "the constructor " <> quotedName name <> " of " <> quotedName owner <> " changes parameter number " <> number position <> " from " <> termText expected <> " to " <> termText found
    ConstructorParameterDomainMismatch owner name position expected found -> "the constructor " <> quotedName name <> " of " <> quotedName owner <> " declares parameter number " <> number position <> " as " <> termText found <> ", but the datatype declares " <> termText expected
    ConstructorFieldUniverseTooLarge owner name fieldLevel dataLevel -> "a field of the constructor " <> quotedName name <> " of " <> quotedName owner <> " lives in " <> prettySort fieldLevel <> ", which is larger than " <> prettySort dataLevel <> ", the sort of the datatype"
    NonStrictlyPositive owner name offender -> "the datatype " <> quotedName owner <> " is not strictly positive in its constructor " <> quotedName name <> ": " <> quotedName offender <> " occurs in a negative position"
    UnevenDatatypeGroup fault -> groupSentence fault
    DatatypeInResultArgument owner name offender -> "the constructor " <> quotedName name <> " of " <> quotedName owner <> " uses " <> quotedReference offender <> " in an argument of the type it returns, but " <> dependence owner offender
    DatatypeInOwnKind owner offender -> "the kind of the datatype " <> quotedName owner <> " uses " <> quotedReference offender <> ", but " <> dependence owner offender
    PartialWitnessWithoutType name -> "the witness of " <> quotedName name <> " has no declared type"
    PartialAlsoDefined name -> "the name " <> quotedName name <> " is both partial and defined"
    InvalidPartialWitness name cause -> "the witness of the partial definition " <> quotedName name <> " is not valid: " <> explainCoreError cause
    InvalidPartialBody name cause -> "the body of the partial definition " <> quotedName name <> " is not valid: " <> explainCoreError cause
    CyclicPartialWitness name -> "the witness of the partial definition " <> quotedName name <> " depends on itself"
    NonTerminatingCoreDefinition name -> "the definition " <> quotedName name <> " is not shown to terminate: a recursive call does not have a structurally smaller argument"
    UnjustifiedGlobalAxiom name -> "the name " <> quotedName name <> " has a type but no definition or witness"
    InvalidRunFact name cause -> "the run fact " <> quotedName name <> " is not valid: " <> explainCoreError cause

-- | the sentence for datatypes that need each other and are not one inductive definition.
groupSentence :: GroupFault -> Text
groupSentence fault = case fault of
    GroupSortsDiffer first firstSort other otherSort -> together first other <> " must live in one sort, but " <> quotedName first <> " is in " <> termText firstSort <> " and " <> quotedName other <> " is in " <> termText otherSort
    GroupIndexTooLarge owner position found expected -> "parameter number " <> number position <> " of the datatype " <> quotedName owner <> " is not the same in every field and every datatype of its group, so it is an index and a field of each constructor, and its type is in " <> termText found <> ", which is larger than " <> termText expected <> ", the sort of the datatype"
  where
    together first other = "the datatypes " <> quotedName first <> " and " <> quotedName other <> " need each other and"

-- | why a name cannot be used before a datatype exists: it is the datatype, or it needs the datatype.
dependence :: Identifier -> GlobalRef -> Text
dependence owner offender
    | offender == DataRef owner = "a datatype cannot be used before it is declared"
    | otherwise = quotedReference offender <> " needs " <> quotedName owner <> " to be declared first"

{- | render a failure of the lowering from surface syntax to the core.
these failures mean the independent checker cannot read the program yet, so the sentence says which
construct it could not read.
-}
explainLowerError :: LowerError -> Text
explainLowerError lowerError = case lowerError of
    UnsupportedExpression expression -> "the core cannot read the expression " <> prettyExpression expression
    UnsupportedUniverse level -> "the core cannot read the universe " <> prettyExpression (AST.Universe level)
    UnsupportedCoreSort level -> "the source language cannot represent the core universe " <> prettySort level
    CoreLevelComparisonExhausted -> levelLimitSentence
    MissingLambdaDomain name -> "the type of the parameter " <> prettyIdentifier name <> " of a function is not written, and the core needs it"
    MissingLetType name -> "the type of the local definition " <> prettyIdentifier name <> " is not known, and the core needs it"
    MissingConstructorType owner name -> "the type of the constructor " <> prettyIdentifier name <> " of " <> prettyIdentifier owner <> " is not known"
    AmbiguousConstructorOwner name owners -> "the constructor " <> prettyIdentifier name <> " belongs to several datatypes: " <> Text.intercalate ", " (map prettyIdentifier owners)
    AmbiguousGlobalReference name -> "the name " <> prettyIdentifier name <> " refers to more than one declaration"
    MissingCaseTargetType name -> "the type of the matched variable " <> prettyIdentifier name <> " is not known"
    MissingCaseMotive expression -> "the core needs the result type of the match " <> prettyExpression expression
    UnsupportedCaseTarget expression -> "the core cannot match on " <> prettyExpression expression
    UnsupportedDependentCase expression -> "the core cannot read this match on a family with indices: " <> prettyExpression expression
    UnliftedLocals names _ -> "the core cannot read the recursive local functions " <> Text.intercalate ", " (map prettyIdentifier names) <> " here"
    UnsupportedCaseBranch branch -> "the core cannot read this branch of a match: " <> branchText branch
    CaseConstructorMismatch owner name -> "the branch for " <> prettyIdentifier name <> " is not a constructor of " <> prettyIdentifier owner
    UnsupportedConstructorBinders name -> "the core cannot read the arguments of the constructor " <> prettyIdentifier name <> " in this match"
    UnsupportedCaseIndex expression -> "the core needs a variable for the index of a matched family, but found " <> prettyExpression expression
    ShadowedCaseIndex name -> "a pattern binds " <> prettyIdentifier name <> ", which is the index of the matched family"
    UnsupportedReflBranches [] -> "the core cannot read this match without branches: only an induction shows that the equation has no proof"
    UnsupportedReflBranches branches -> "the core cannot read this match on an identity proof: " <> Text.intercalate "; " (map branchText branches)

-- | a match branch as the pattern it matches, followed by its first right hand side.
branchText :: CaseBranch -> Text
branchText branch = prettyPattern (branchPattern branch) <> " -> ..."

-- | a term in surface syntax.
termText :: Term -> Text
termText (Sort level) = prettySort level
termText term
    | Text.isInfixOf "?UnrepresentableLevel" rendered = Text.pack (show term)
    | otherwise = Text.replace "?Prop" "Prop" rendered
  where
    rendered = prettyExpression (coreToSurface Set.empty [] term)

-- | display a sort without discarding its universe level.
prettySort :: Level -> Text
prettySort level = case levelNumeral level of
    Just 0 -> "Prop"
    Just 1 -> "Type"
    Just n -> "Type " <> Text.pack (show (n - 1))
    Nothing -> "Sort " <> prettyLevelAtom level

-- | render a universe level expression without outer parentheses.
prettyLevel :: Level -> Text
prettyLevel level = case level of
    LevelZero -> "0"
    LevelNumeral n -> Text.pack (show n)
    LevelParameter name -> prettyIdentifier name
    LevelSucc inner -> prettyLevelAtom inner <> " + 1"
    LevelMax left right -> "max " <> prettyLevelAtom left <> " " <> prettyLevelAtom right
    LevelIMax left right -> "imax " <> prettyLevelAtom left <> " " <> prettyLevelAtom right

-- | render a universe level atom, parenthesizing compound forms.
prettyLevelAtom :: Level -> Text
prettyLevelAtom level = case level of
    LevelZero -> "0"
    LevelNumeral n -> Text.pack (show n)
    LevelParameter name -> prettyIdentifier name
    _ -> "(" <> prettyLevel level <> ")"

-- | a number as text.
number :: Int -> Text
number = Text.pack . show

-- | a literal as text.
literalText :: Literal -> Text
literalText literal = prettyExpression (AST.Literal literal)

-- | the kind of a match alternative as a phrase.
alternativeText :: CaseAlt -> Text
alternativeText alternative = case alternative of
    ConstructorAlt{} -> "an alternative for a constructor"
    LiteralAlt{} -> "an alternative for a literal"
    DefaultAlt{} -> "a default alternative"
    ReflAlt{} -> "an alternative for reflexivity"

-- | a visibility as a word.
visibilityWord :: Visibility -> Text
visibilityWord visibility = case visibility of
    Explicit -> "an explicit"
    Implicit -> "an implicit"
    Instance -> "an instance"

-- | a namespace of global names as a word.
namespaceWord :: GlobalNamespace -> Text
namespaceWord namespace = Text.toLower (Text.pack (show namespace))

-- | a global reference in single quotes.
quotedReference :: GlobalRef -> Text
quotedReference reference = case reference of
    DefinitionRef name -> quotedName name
    DataRef name -> quotedName name
    ConstructorRef _ name -> quotedName name

-- | the sentence that explains an exhausted conversion budget.
budgetSentence :: Text
budgetSentence = "comparing two terms used up the conversion step budget, so the checker cannot tell whether they are equal; the terms are too large or too costly to compare"

-- | the sentence that explains an exhausted universe level decision limit.
levelLimitSentence :: Text
levelLimitSentence = "comparing universe levels exceeded the decision limit, so the checker could not finish"

-- | the place a core error happened, when a validation failure wraps that cause.
errorPlace :: CoreError -> ValidationError -> Maybe Text
errorPlace target validationError = case validationError of
    InvalidGlobalType name cause | cause == target -> Just (quoted "the type of" name)
    InvalidGlobalDefinition name cause | cause == target -> Just (quoted "the definition" name)
    InvalidDataType name cause | cause == target -> Just (quoted "the datatype" name)
    InvalidConstructorType owner constructor cause | cause == target -> Just (quoted "the constructor" constructor <> " of " <> quotedName owner)
    InvalidPartialWitness name cause | cause == target -> Just (quoted "the witness of" name)
    InvalidPartialBody name cause | cause == target -> Just (quoted "the body of" name)
    InvalidRunFact name cause | cause == target -> Just (quoted "the run fact" name)
    _ -> Nothing

-- | the place an exhausted budget was spent on, when a validation failure is one.
budgetPlace :: ValidationError -> Maybe Text
budgetPlace = errorPlace ConversionFuelExhausted

-- | the place a level comparison limit was reached, when a validation failure is one.
levelLimitPlace :: ValidationError -> Maybe Text
levelLimitPlace = errorPlace LevelComparisonExhausted

-- | the sentence that explains a comparison the core cannot finish because it does not compute an operation.
primitiveSentence :: PrimOp -> Text
primitiveSentence operation =
    "the core does not compute the primitive operation "
        <> Text.pack (show operation)
        <> ", which the elaborator evaluates, so it cannot tell whether two terms that use it are equal"

{- | the place and the operation of a mismatch that involves an operation the core does not compute.

only a mismatch between two terms is read, and only when one of them uses an
operation that the core does not compute. any other failure answers nothing.
-}
primitivePlace :: ValidationError -> Maybe (Text, PrimOp)
primitivePlace validationError = case validationError of
    InvalidGlobalType name failure -> (,) (quoted "the type of" name) <$> uncomputedIn failure
    InvalidGlobalDefinition name failure -> (,) (quoted "the definition" name) <$> uncomputedIn failure
    InvalidPartialBody name failure -> (,) (quoted "the body of" name) <$> uncomputedIn failure
    _ -> Nothing
  where
    uncomputedIn failure = case failure of
        TypeMismatch left right -> firstUncomputed (primitiveOperations left ++ primitiveOperations right)
        _ -> Nothing
    firstUncomputed operations = case [operation | operation <- operations, not (isComputed operation)] of
        operation : _ -> Just operation
        [] -> Nothing

-- | every primitive operation a term mentions, in order of appearance.
primitiveOperations :: Term -> [PrimOp]
primitiveOperations term = case term of
    PrimitiveOp operation -> [operation]
    Lambda _ domain body -> primitiveOperations domain ++ primitiveOperations body
    Application _ function argument -> primitiveOperations function ++ primitiveOperations argument
    Pi _ domain codomain -> primitiveOperations domain ++ primitiveOperations codomain
    Let annotation value body -> concatMap primitiveOperations [annotation, value, body]
    Case scrutinee motive alternatives -> concatMap primitiveOperations (scrutinee : motive : map alternativeBody alternatives)
    ByRun body -> primitiveOperations body
    _ -> []

-- | a label followed by a quoted name.
quoted :: Text -> Identifier -> Text
quoted label name = label <> " " <> quotedName name

-- | a name in single quotes.
quotedName :: Identifier -> Text
quotedName name = "'" <> prettyIdentifier name <> "'"
