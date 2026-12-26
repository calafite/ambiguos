{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-24
-- modified: 2026-12-26

{- | the calls that a group of definitions makes to its own members, and what is known of the size of each argument.

every occurrence of a member is a call: in a body, an argument, a type, a motive, a local definition
or under a lambda. a relation starts at a parameter whose declared type has a size, passes from a
matched variable to the recursive fields of the constructor, and to nothing else. so a value found
in a field whose declared type is a parameter of the datatype has no relation, whatever that
parameter is in the call, and neither has anything found below it.
-}
module TypeChecker.RecursiveCalls (
    Member (..),
    Parameter,
    CallSite (..),
    readMember,
    memberCalls,
    callMatrix,
    rejectedArguments,
) where

import AST (
    CaseBranch (..),
    Expression (..),
    Guard (..),
    GuardedRhs (..),
    Identifier (..),
    Literal (..),
    Pattern (..),
    PrimOp (..),
    Statement (..),
    Visibility (..),
    explicitPatterns,
 )
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)
import qualified Data.Set as Set
import PatternMatch (compileClauses, noKnownGuard)
import Substitution (freeVariables, patternBindings, statementBindings, substitute)
import TypeChecker.Meta (stripLocated, unfoldApp)
import TypeChecker.RecursionFailure (RejectedArgument (..), SizeFailure (..))
import TypeChecker.RecursiveFields (DataSizes, FieldRole (..), Measure (..), comparableMeasures, explicitRoles, hidesRecursiveField, measureOf)
import TypeChecker.SizeChange (SizeMatrix, SizeRelation (..), sizeMatrix)
import TypeChecker.Types (Context, extendContextType, weakHeadNormalType)

-- | an explicit parameter of a member: its name, its declared type, and the size its values have.
data Parameter = Parameter
    { parameterName :: !Identifier
    , parameterType :: !Expression
    , parameterMeasure :: !(Maybe Measure)
    }

-- | a definition of the group: its explicit parameters and the body below its leading lambdas.
data Member = Member
    { memberName :: !Identifier
    , memberParameters :: ![Parameter]
    , memberBody :: !Expression
    }

-- | what is known of an expression that appears as an argument.
data Knowledge
    = -- | it compares with the parameter of the caller at this position.
      Sized !Int !SizeRelation
    | -- | it is a function field, so what it returns is smaller than the parameter at this position.
      SmallerResults !Int
    | -- | it was bound inside this constructor, in a field that is not a recursive one.
      InsideField !Identifier
    | Unknown

-- | an argument given for a parameter of a member.
data Argument = Argument
    { argumentExpression :: !Expression
    , argumentTarget :: !Parameter
    , argumentKnowledge :: !Knowledge
    }

-- | one occurrence of a member with the explicit arguments it is given.
data CallSite = CallSite
    { callCallee :: !Identifier
    , callArity :: !Int
    , callArguments :: ![Argument]
    }

-- | the facts about the names in scope at one place of a body.
data Scope = Scope
    { scopeSizes :: !DataSizes
    , scopeMembers :: !(Map.Map Identifier [Parameter])
    , scopeKnowledge :: !(Map.Map Identifier Knowledge)
    , scopeBounded :: !(Set.Set Identifier)
    , scopeShapes :: ![(Expression, Knowledge)]
    }

{- | reads a definition with its declared type.
the types of the parameters are read from the telescope of the declared type, where earlier
parameters are variables and no match has refined anything. the context must not hold a value for any
member of the group, so no member is unfolded to find a size. a parameter beyond the telescope, or
one that does not agree with it, has no size.
-}
readMember :: Context -> Identifier -> Expression -> Expression -> Member
readMember context name declaredType definition =
    Member name [parameter | (Explicit, parameter) <- telescope context declaredType parameters] body
  where
    (parameters, body) = leadingParameters definition

-- | pairs the leading lambdas of a definition with the products of its declared type.
telescope :: Context -> Expression -> [(Visibility, Identifier)] -> [(Visibility, Parameter)]
telescope _ _ [] = []
telescope context declared ((visibility, name) : rest) = case weakHeadNormalType context declared of
    Pi declaredVisibility binder domain codomain
        | declaredVisibility == visibility ->
            (visibility, Parameter name domain (measureOf context domain))
                : telescope (extendContextType name domain context) (substitute binder (Variable name) codomain) rest
    other -> [(kind, Parameter parameter other Nothing) | (kind, parameter) <- (visibility, name) : rest]

-- | splits the leading lambdas of a definition from the body below them.
leadingParameters :: Expression -> ([(Visibility, Identifier)], Expression)
leadingParameters expression = case expression of
    Located _ inner -> leadingParameters inner
    Annotation inner _ -> leadingParameters inner
    Lambda visibility parameter _ inner ->
        let (parameters, body) = leadingParameters inner
         in ((visibility, parameter) : parameters, body)
    _ -> ([], expression)

{- | every call of a member to the members of its group, in the order they are written.
a member whose name a binder shadows is not called below that binder.
-}
memberCalls :: DataSizes -> [Member] -> Member -> [CallSite]
memberCalls sizes members caller = callsIn initialScope (memberBody caller)
  where
    initialScope =
        Scope
            { scopeSizes = sizes
            , scopeMembers = Map.fromList [(memberName member, memberParameters member) | member <- members]
            , scopeKnowledge =
                Map.fromList
                    [ (parameterName parameter, Sized position NotLarger)
                    | (position, parameter) <- zip [0 ..] (memberParameters caller)
                    , parameterMeasure parameter /= Nothing
                    ]
            , scopeBounded = Set.empty
            , scopeShapes = []
            }

{- | the relations a call gives between the parameters of the caller and those of the callee.
a relation counts only when both parameters have a size and the sizes can be compared. an argument
that is not given has no relation, so a partial application must be justified by the others alone.
-}
callMatrix :: DataSizes -> Member -> CallSite -> SizeMatrix
callMatrix sizes caller call =
    sizeMatrix
        (length (memberParameters caller))
        (callArity call)
        [ ((origin, position), relation)
        | (position, argument) <- zip [0 ..] (callArguments call)
        , Sized origin relation <- [argumentKnowledge argument]
        , (source : _) <- [drop origin (memberParameters caller)]
        , Just True <- [comparableMeasures sizes <$> parameterMeasure source <*> parameterMeasure (argumentTarget argument)]
        ]

-- | the arguments of a call that are not smaller than anything, each with its position and the reason.
rejectedArguments :: CallSite -> [RejectedArgument]
rejectedArguments call =
    [ RejectedArgument position (argumentExpression argument) reason
    | (position, argument) <- zip [1 ..] (callArguments call)
    , Just reason <- [sizeFailure argument]
    ]

-- | why an argument is not smaller, or nothing when it is.
sizeFailure :: Argument -> Maybe SizeFailure
sizeFailure argument
    | Nothing <- parameterMeasure (argumentTarget argument) = Just (TypeWithoutSize (parameterType (argumentTarget argument)))
    | otherwise = case argumentKnowledge argument of
        Sized _ StrictlySmaller -> Nothing
        Sized origin NotLarger -> Just (SameSize (origin + 1))
        InsideField constructor -> Just (FieldWithoutSize constructor)
        SmallerResults _ -> Just UnknownSize
        Unknown -> Just UnknownSize

-- | forgets every fact about names that a new binder shadows.
unbind :: [Identifier] -> Scope -> Scope
unbind names scope =
    scope
        { scopeMembers = foldr Map.delete (scopeMembers scope) names
        , scopeKnowledge = foldr Map.delete (scopeKnowledge scope) names
        , scopeBounded = foldr Set.delete (scopeBounded scope) names
        , scopeShapes = [shape | shape@(expression, _) <- scopeShapes scope, Set.disjoint (freeVariables expression) (Set.fromList names)]
        }

-- | the calls inside an expression, in every one of its parts.
callsIn :: Scope -> Expression -> [CallSite]
callsIn scope expression = case expression of
    Located _ inner -> callsIn scope inner
    Variable name -> callsTo scope name []
    Application{} ->
        let (function, spine) = unfoldApp expression
            headCalls = case function of
                Variable name -> callsTo scope name [argument | (Explicit, argument) <- spine]
                _ -> callsIn scope function
         in headCalls ++ concatMap (callsIn scope . snd) spine
    Lambda _ parameter annotation inner -> foldMap (callsIn scope) annotation ++ callsIn (unbind [parameter] scope) inner
    Pi _ parameter domain codomain -> callsIn scope domain ++ callsIn (unbind [parameter] scope) codomain
    Let binder binderType bound inner ->
        foldMap (callsIn scope) binderType ++ callsIn scope bound ++ callsIn (rename binder bound scope) inner
    Case target motive branches ->
        callsIn scope target
            ++ foldMap (\(binder, motiveType) -> callsIn (unbind [binder] scope) motiveType) motive
            ++ concatMap (branchCalls scope target) branches
    Annotation term annotation -> callsIn scope term ++ callsIn scope annotation
    Projection record _ -> callsIn scope record
    RecordLiteral _ fields -> concatMap (callsIn scope . snd) fields
    Tuple elements -> concatMap (callsIn scope) elements
    ByRun inner -> callsIn scope inner
    Universe _ -> []
    Literal _ -> []
    PrimType _ -> []
    PrimOp _ -> []
    Identity -> []
    Reflexivity -> []
    J -> []
    Quotient _ -> []
    Axiom _ -> []
    Access _ -> []
    VoidType -> []
    Abort -> []
    Hole _ -> []
    MetaVar _ -> []

-- | the call made by naming a member with these explicit arguments, or nothing for any other name.
callsTo :: Scope -> Identifier -> [Expression] -> [CallSite]
callsTo scope name arguments =
    [ CallSite name (length parameters) [Argument argument parameter (knowledgeOf scope argument) | (parameter, argument) <- zip parameters arguments]
    | Just parameters <- [Map.lookup name (scopeMembers scope)]
    ]

-- | binds a name to an expression. a name for a variable keeps what is known of the variable.
rename :: Identifier -> Expression -> Scope -> Scope
rename binder bound scope = case stripLocated bound of
    Variable source ->
        cleared
            { scopeKnowledge = Map.alter (const (Map.lookup source (scopeKnowledge scope))) binder (scopeKnowledge cleared)
            , scopeBounded = if Set.member source (scopeBounded scope) then Set.insert binder (scopeBounded cleared) else scopeBounded cleared
            }
    _ -> cleared
  where
    cleared = unbind [binder] scope

{- | what is known of the size of an expression.
a variable keeps what its binder gave it. a function field applied to arguments returns a smaller
value. an integer that a guard bounds from below gets smaller by a positive literal. a constructor
rebuilt from the fields it was matched into has the size of the value that was matched.
-}
knowledgeOf :: Scope -> Expression -> Knowledge
knowledgeOf scope expression = case stripLocated expression of
    Variable name -> known name
    Application Explicit function (Literal (LitInt decrement))
        | Application Explicit (PrimOp IntSub) minuend <- stripLocated function
        , Variable name <- stripLocated minuend
        , decrement >= 1
        , Set.member name (scopeBounded scope)
        , Sized origin _ <- known name ->
            Sized origin StrictlySmaller
    other
        | (Variable function, _ : _) <- unfoldApp other
        , SmallerResults origin <- known function ->
            Sized origin StrictlySmaller
        | otherwise -> fromMaybe Unknown (lookup (explicitShape other) (scopeShapes scope))
  where
    known name = Map.findWithDefault Unknown name (scopeKnowledge scope)

-- | an expression without source locations and hidden arguments, to compare a constructor application with the pattern it rebuilds.
explicitShape :: Expression -> Expression
explicitShape expression = case stripLocated expression of
    Application Explicit function argument -> Application Explicit (explicitShape function) (explicitShape argument)
    Application _ function _ -> explicitShape function
    other -> other

{- | the expression that rebuilds the value a pattern matched, without hidden arguments.
there is none when the pattern leaves a field without a name, or when a constructor has a recursive
field that the pattern does not show, since the rebuilt value could differ there.
-}
patternShape :: DataSizes -> Pattern -> Maybe Expression
patternShape sizes pattern = case pattern of
    PatVar variable -> Just (Variable variable)
    PatAs variable _ -> Just (Variable variable)
    PatCon constructor arguments
        | hidesRecursiveField sizes constructor -> Nothing
        | otherwise -> foldl (Application Explicit) (Variable constructor) <$> traverse (patternShape sizes) (explicitPatterns arguments)
    PatLit literal -> Just (Literal literal)
    PatWild -> Nothing
    PatTuple _ -> Nothing
    PatList _ -> Nothing
    PatHidden _ -> Nothing

-- | the calls of one branch: its local definitions, its guards and its results.
branchCalls :: Scope -> Expression -> CaseBranch -> [CallSite]
branchCalls scope target (CaseBranch pattern results wheres) =
    concatMap (statementCalls bodyScope) wheres ++ concatMap (guardedCalls bodyScope) results
  where
    matchedScope = boundedScope target pattern (matchScope target pattern scope)
    bodyScope = unbind (concatMap statementBindings wheres) matchedScope

-- | the calls of a local definition, in its signature and its body. its own parameters have no relation to those of the group.
statementCalls :: Scope -> Statement -> [CallSite]
statementCalls scope statement = case statement of
    Definition _ _ signature body -> foldMap (callsIn scope) signature ++ callsIn scope body
    FunctionDefinition _ _ signature clauses -> foldMap (callsIn scope) signature ++ callsIn scope (compileClauses noKnownGuard signature clauses)
    FunctionClause clause -> callsIn scope (compileClauses noKnownGuard Nothing [clause])
    TypeSignature _ signature -> callsIn scope signature
    Evaluation expression -> callsIn scope expression
    _ -> []

-- | the calls of a guarded result. a guard that matches a pattern shadows the names it binds.
guardedCalls :: Scope -> GuardedRhs -> [CallSite]
guardedCalls scope (GuardedRhs guards body) = case guards of
    [] -> callsIn scope body
    BoolGuard condition : rest -> callsIn scope condition ++ guardedCalls scope (GuardedRhs rest body)
    PatGuard pattern bound : rest -> callsIn scope bound ++ guardedCalls (unbind (patternBindings pattern) scope) (GuardedRhs rest body)

{- | the scope inside a branch that matches an expression against a pattern.
only a variable about which something is known passes it on to the names of the pattern.
-}
matchScope :: Expression -> Pattern -> Scope -> Scope
matchScope target pattern scope = case stripLocated target of
    Variable variable
        | Just matched <- Map.lookup variable (scopeKnowledge scope) ->
            cleared
                { scopeKnowledge = Map.union (Map.fromList (patternKnowledge (scopeSizes scope) matched pattern)) (scopeKnowledge cleared)
                , scopeShapes = [(shape, matched) | PatCon _ _ <- [pattern], Just shape <- [patternShape (scopeSizes scope) pattern]] ++ scopeShapes cleared
                }
    _ -> cleared
  where
    cleared = unbind (patternBindings pattern) scope

{- | what the names of a pattern stand for, given what is known of the value it matches.
a constructor passes a smaller size only to the fields its declaration makes recursive, and the same
step is taken again in a nested pattern. the parts of a tuple or a list pattern are fields whose
declared type is a parameter, so they get nothing.
-}
patternKnowledge :: DataSizes -> Knowledge -> Pattern -> [(Identifier, Knowledge)]
patternKnowledge sizes matched pattern = case pattern of
    PatVar variable -> [(variable, matched)]
    PatAs variable inner -> (variable, matched) : patternKnowledge sizes matched inner
    PatCon constructor arguments ->
        let roles = explicitRoles sizes constructor ++ repeat UnrelatedField
         in concat (zipWith (\role argument -> patternKnowledge sizes (fieldKnowledge constructor role matched) argument) roles (explicitPatterns arguments))
    PatWild -> []
    PatLit _ -> []
    PatTuple _ -> []
    PatList _ -> []
    PatHidden _ -> []

-- | what is known of a field, from its role and what is known of the value that holds it.
fieldKnowledge :: Identifier -> FieldRole -> Knowledge -> Knowledge
fieldKnowledge constructor role matched = case (role, matched) of
    (RecursiveField, Sized origin _) -> Sized origin StrictlySmaller
    (RecursiveFunction, Sized origin _) -> SmallerResults origin
    (_, InsideField outer) -> InsideField outer
    _ -> InsideField constructor

{- | the scope of a branch taken when a comparison shows that an integer is above a literal.
subtracting a positive literal from that integer is then a decrease that cannot go on for ever.
-}
boundedScope :: Expression -> Pattern -> Scope -> Scope
boundedScope target pattern scope = case (stripLocated target, pattern) of
    (Application Explicit function (Literal (LitInt _)), PatCon (Identifier outcome) [])
        | Application Explicit (PrimOp comparison) compared <- stripLocated function
        , Variable variable <- stripLocated compared
        , (comparison, outcome) `elem` [(IntLe, "False"), (IntLt, "False"), (IntGt, "True"), (IntGe, "True")] ->
            scope{scopeBounded = Set.insert variable (scopeBounded scope)}
    _ -> scope
