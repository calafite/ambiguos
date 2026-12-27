{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-26

{- | what the strict evaluator may leave unevaluated, decided by sort.

a value is a proof when its type lives in the proposition sort, and such a value
has no content at run time. this module reads the checked context once and
answers the questions the evaluator asks: which global names are proofs, which
constructor fields hold proofs, and which constructors are the only constructor of
a proposition. it also rewrites an expression so that every binder whose
written type is a proposition carries the proof marker, reading each type in the
scope of the binders around it. the answer for a name or type comes from its
declared sort and never from the shape of a term, so an unknown name, an unsolved
sort or a binder whose type is not known answers no.
-}
module TypeChecker.ProofErasure (
    strictErasure,
    soleProofConstructors,
    explicitFieldFlags,
    markProofBinders,
) where

import AST (CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), Pattern (..), QuotientConstant (..), Statement (..), Visibility (..))
import qualified Data.Map.Lazy as Map
import qualified Data.Set as Set
import Evaluation.Strict (StrictErasure (..), proofBinderMarker)
import PatternMatch (compileClauses, noKnownGuard)
import Substitution (patternBindings)
import TypeChecker.Irrelevance (declaresProposition, isProposition, knownType, withUnknownBinders)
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
        , erasureNameIsType = \name -> Set.notMember name localNames && isDeclaredType name
        , erasureMarkProofs = markProofBinders context
        , erasureConstructorFields = \name -> Map.findWithDefault [] (resolveAlias context name) fieldFlags
        , erasureSoleConstructor = \name -> Set.member (resolveAlias context name) soleConstructors
        , erasureSkipReflexivity = True
        }
  where
    localNames = Set.fromList (contextLocals context)
    globalNames = Set.filter (`Set.notMember` localNames) (Map.keysSet (contextTypes context))
    proofNames = Map.fromSet (nameIsProof context) globalNames
    lookupFlag table name = Map.findWithDefault False name table || Map.findWithDefault False (resolveAlias context name) table
    isDeclaredType name =
        let canonical = resolveAlias context name
         in Map.member canonical (contextData context) || Map.member canonical (contextRecords context)
    fieldFlags =
        Map.fromList
            [ (constructor, explicitFieldFlags context constructorType)
            | info <- Map.elems (contextData context)
            , (constructor, constructorType) <- constructorTypes context info
            ]
    soleConstructors = Map.keysSet (soleProofConstructors context)

{- | the constructor of every proposition that has exactly one, with a flag per explicit field.
a flag is true for a field that is itself a proof. a run reads such a constructor from the
declaration alone, because the kernel picks its single branch from the type and never from the proof.
a proposition with several constructors or none is not listed, and neither is a constructor with no
recorded type.
-}
soleProofConstructors :: Context -> Map.Map Identifier [Bool]
soleProofConstructors context =
    Map.fromList
        [ (constructor, explicitFieldFlags context constructorType)
        | info <- Map.elems (contextData context)
        , declaresProposition context info
        , [(constructor, _)] <- [dataConstructors info]
        , Just constructorType <- [Map.lookup constructor (contextTypes context)]
        ]

{- | tells whether a global name stands for a proof.
its declared type must be a proposition and it must be backed by a definition
or partial witness, so an unjustified assumption is never erased as a proof.
-}
nameIsProof :: Context -> Identifier -> Bool
nameIsProof context name = case Map.lookup name (contextTypes context) of
    Just declared -> isProposition context declared && hasProofJustification context name
    Nothing -> False

{- | tells whether a global proposition name has a definition or partial witness
backing it in the checked context.
-}
hasProofJustification :: Context -> Identifier -> Bool
hasProofJustification context name =
    let canonical = resolveAlias context name
     in Map.member canonical (contextValues context)
            || Map.member canonical (contextPartialWitnesses context)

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

{- | puts the proof marker in place of every written type that is a proposition.
lambda parameters, let bindings and local definitions are rewritten, each type
read in the scope of the binders before it. a name bound by a pattern has no
known type and so hides whatever the context says about it. a local function
written as clauses is rewritten as a definition of its compiled lambda, which is
what the evaluator would run, so that its parameters are marked too. types and
other forms that hold no run time code are left alone.
-}
markProofBinders :: Context -> Expression -> Expression
markProofBinders context expression = case expression of
    Located location inner -> Located location (markProofBinders context inner)
    Annotation term annotation -> Annotation (markProofBinders context term) annotation
    Lambda visibility parameter domain body ->
        Lambda
            visibility
            parameter
            (fmap (markType context) domain)
            (markProofBinders (bindWritten parameter domain context) body)
    Let name annotation definition body ->
        Let
            name
            (fmap (markType context) annotation)
            (markProofBinders context definition)
            (markProofBinders (bindWritten name annotation context) body)
    Application visibility function argument
        | isPropositionClassMaker context expression -> proofClassMaker
        | otherwise -> Application visibility (markProofBinders context function) (markProofBinders context argument)
    Case target motive branches ->
        let markedTarget
                | isSingleNonInspectingBranch branches && isKnownProof context target = proofBinderMarker
                | otherwise = markProofBinders context target
         in Case markedTarget motive (map (markBranch context) branches)
    Projection target field -> Projection (markProofBinders context target) field
    RecordLiteral name fields -> RecordLiteral name [(field, markProofBinders context value) | (field, value) <- fields]
    Tuple elements -> Tuple (map (markProofBinders context) elements)
    ByRun inner -> ByRun (markProofBinders context inner)
    other -> other

{- | tells whether a case has one branch whose pattern ignores or only binds
the scrutinee without inspecting any constructor or literal.
-}
isSingleNonInspectingBranch :: [CaseBranch] -> Bool
isSingleNonInspectingBranch [CaseBranch pattern _ _] = case pattern of
    PatWild -> True
    PatVar _ -> True
    _ -> False
isSingleNonInspectingBranch _ = False

{- | tells whether an expression is known to produce a proof, using only declared
types and branch bodies without guessing. an empty case without a proposition
motive answers false because it can have any type.
-}
isKnownProof :: Context -> Expression -> Bool
isKnownProof context expression = case stripLocated expression of
    Variable name -> nameIsProof context name
    Annotation inner _ -> isKnownProof context inner
    Case _ (Just (_, motiveType)) _ -> isProposition context motiveType
    Case _ Nothing branches ->
        not (null branches) && all branchIsProof branches
    other -> maybe False (isProposition context) (knownType context other)
  where
    branchIsProof (CaseBranch pattern alternatives wheres) =
        let patternScope = withUnknownBinders (patternBindings pattern) context
            (whereScope, _) = markStatements patternScope wheres
         in not (null alternatives) && all (alternativeIsProof whereScope) alternatives
    alternativeIsProof scope (GuardedRhs guards body) =
        let (guardScope, _) = markGuards scope guards
         in isKnownProof guardScope body

{- | tells whether an expression is the constructor of classes applied to a carrier that is a proposition and to a relation.
the element of such a class is a proof, so it must never be evaluated.
-}
isPropositionClassMaker :: Context -> Expression -> Bool
isPropositionClassMaker context expression = case stripLocated expression of
    Application Explicit inner _ -> case stripLocated inner of
        Application Explicit maker carrier -> stripLocated maker == Quotient QuotientMake && isProposition context carrier
        _ -> False
    _ -> False

{- | the function that stands for the constructor of classes of a proposition.
it takes its proof element under the proof marker, so the element is skipped, and it returns a proof.
-}
proofClassMaker :: Expression
proofClassMaker = Lambda Explicit (Identifier "element#") (Just proofBinderMarker) proofBinderMarker

{- | replaces a written type by the proof marker when it is a proposition.
the type is read in the scope where it is written, so a proposition variable
bound by an earlier parameter counts.
-}
markType :: Context -> Expression -> Expression
markType context written
    | isProposition context written = proofBinderMarker
    | otherwise = written

{- | enters a binder in scope: its written type when there is one, else unknown.
an unwritten type hides the name, so it is never read as a proof.
-}
bindWritten :: Identifier -> Maybe Expression -> Context -> Context
bindWritten name written context = case written of
    Just declared -> extendContextType name declared context
    Nothing -> withUnknownBinders [name] context

{- | rewrites one alternative: the names its pattern binds have no known type, and
its local definitions and guards see the names bound before them.
-}
markBranch :: Context -> CaseBranch -> CaseBranch
markBranch context (CaseBranch pattern alternatives wheres) =
    let patternScope = withUnknownBinders (patternBindings pattern) context
        (whereScope, markedWheres) = markStatements patternScope wheres
     in CaseBranch pattern (map (markAlternative whereScope) alternatives) markedWheres

-- | rewrites one guarded right-hand side, each guard seeing the names bound by those before it.
markAlternative :: Context -> GuardedRhs -> GuardedRhs
markAlternative context (GuardedRhs guards body) =
    let (scope, markedGuards) = markGuards context guards
     in GuardedRhs markedGuards (markProofBinders scope body)

-- | rewrites guards in order, hiding the names a pattern guard binds from then on.
markGuards :: Context -> [Guard] -> (Context, [Guard])
markGuards context [] = (context, [])
markGuards context (guard : rest) =
    let (scope, markedGuard) = case guard of
            BoolGuard condition -> (context, BoolGuard (markProofBinders context condition))
            PatGuard pattern source -> (withUnknownBinders (patternBindings pattern) context, PatGuard pattern (markProofBinders context source))
        (finalScope, markedRest) = markGuards scope rest
     in (finalScope, markedGuard : markedRest)

{- | rewrites local statements in order and returns the scope they leave.
a definition with a written type enters that type, as a function signature does.
-}
markStatements :: Context -> [Statement] -> (Context, [Statement])
markStatements context [] = (context, [])
markStatements context (statement : rest) =
    let (scope, markedStatement) = markStatement context statement
        (finalScope, markedRest) = markStatements scope rest
     in (finalScope, markedStatement : markedRest)

{- | rewrites one local statement.
a function written as clauses becomes a definition of its compiled lambda.
-}
markStatement :: Context -> Statement -> (Context, Statement)
markStatement context statement = case statement of
    Definition partial name written definition ->
        let scope = bindWritten name written context
         in (scope, Definition partial name (fmap (markType context) written) (markProofBinders scope definition))
    FunctionDefinition partial name written clauses ->
        let scope = bindWritten name written context
            compiled = markProofBinders scope (compileClauses noKnownGuard written clauses)
         in (scope, Definition partial name (fmap (markType context) written) compiled)
    FunctionClause clause ->
        let scope = withUnknownBinders [clauseName clause] context
         in (scope, Definition False (clauseName clause) Nothing (markProofBinders scope (compileClauses noKnownGuard Nothing [clause])))
    other -> (context, other)
