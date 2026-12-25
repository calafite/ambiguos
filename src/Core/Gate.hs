{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-25

{- | the trust gate between the elaborator and the independent core checker.

the elaborator is the first check of every rule: levels, arities, constructor
fields, solved metavariables and the large elimination guard. this gate is the
backstop for all of them, and it repeats every recorded run (see core.runfact). every module and every repl expression is lowered and
verified by the core, and every failure of the lowering adapter is collected
instead of skipped. a module that uses propositions, quotients or axioms, itself or
through a name it depends on, is refused for every failure. any other module is refused for every failure as well,
except for two limits of the core: a construct that the lowering cannot read and
a check that used up its step budget (see core.finding). those limits are listed
by the trust footprint. every entry point that can add definitions or run code
(module loading and the repl) goes through it.
-}
module Core.Gate (
    verifyCoreContext,
    verifyModuleContext,
    verifyExpression,
    coreLimits,
    axiomUses,
    contextUsesProp,
    expressionUsesProp,
) where

import AST (AxiomConstant (..), CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier (..), QuotientConstant (..), RecordField (..), RecordInfo (..), Statement (..), UniverseLevel (..), axiomName, quotientName)
import qualified Core.Check as Core
import Core.Explain (explainLowerError, explainValidationError)
import Core.Finding (CoreFinding (..), coreErrorFinding, explainUnread, lowerFinding, renderFinding, runFinding, validationFinding)
import Core.Lower (LowerError, lowerCheckedContext, lowerCheckedContextCollecting, lowerCheckedTermWithType, lowerCheckedType)
import Core.RunFact (factFailure)
import Core.Validate (collectClosedGlobalEnvErrors, validateClosedGlobalEnv)
import Data.Bifunctor (first)
import qualified Data.Map.Strict as Map
import Data.Maybe (listToMaybe, mapMaybe)
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import Substitution (freeVariables)
import TypeChecker.Types (Context (..), DataInfo (..), Goal (..))

{- | verify a whole context with the core, as every module and every repl
declaration must be.

the core runs on every context. when the context uses propositions, quotients
or axioms every failure is an error. otherwise every failure is one
except the limits of the core, which are left to the trust footprint. failure to lower a definition never counts as a pass for a
context that mentions propositions. returns the first rendered failure.
-}
verifyModuleContext :: [Goal] -> Context -> Either Text ()
verifyModuleContext goals context = case reported (contextUsesProp context) (collectContextFindings (goalIdentifiers goals) context) of
    [] -> Right ()
    finding : _ -> Left (renderFinding finding)

{- | the failures of the core that a module without propositions, quotients and
axioms is allowed to have, rendered for the trust footprint.
-}
coreLimits :: Context -> [Text]
coreLimits context
    | contextUsesProp context = []
    | otherwise = map renderFinding (filter (not . findingIsDisagreement) (collectContextFindings Set.empty context))

{- | every failure the core finds in a context: the definitions it cannot
lower, then the errors of validating what it could lower. a definition that
failed to lower is not reported again as a missing body.
-}
collectContextFindings :: Set Int -> Context -> [CoreFinding]
collectContextFindings goalIds context =
    map (\(subject, failure) -> lowerFinding goalIds subject failure) lowerFailures
        ++ [explainUnread skipped failure (validationFinding failure) | failure <- collectClosedGlobalEnvErrors skipped coreEnvironment]
        ++ map runFinding (runFailures context [statement | (_, statement, _) <- contextRunFacts context])
  where
    (lowerFailures, coreEnvironment) = lowerCheckedContextCollecting context
    skipped = Set.fromList [name | (Just name, _) <- lowerFailures]

-- | the reasons why some recorded runs are not facts of a finished module.
runFailures :: Context -> [Expression] -> [Text]
runFailures context = mapMaybe (factFailure context)

-- | the metavariable numbers of the goals that were reported to the user.
goalIdentifiers :: [Goal] -> Set Int
goalIdentifiers goals = Set.fromList (map goalId goals)

-- | the findings that stop a program: all of them when the program uses
-- propositions, quotients or axioms, all but the limits otherwise.
reported :: Bool -> [CoreFinding] -> [CoreFinding]
reported usesProtectedFeatures findings
    | usesProtectedFeatures = findings
    | otherwise = filter findingIsDisagreement findings

{- | verify a whole context with the core, whether or not it mentions propositions.

every definition and every partial body is lowered and checked. failure to
lower the context is an error, never a pass. returns the rendered core failure.
-}
verifyCoreContext :: Context -> Either Text ()
verifyCoreContext context = do
    coreEnvironment <- renderLowering (lowerCheckedContext context)
    first explainValidationError (validateClosedGlobalEnv coreEnvironment)
    maybe (Right ()) Left (listToMaybe (runFailures context [statement | (_, statement, _) <- contextRunFacts context]))

{- | verify one elaborated expression against the type that the elaborator gives it, in a context.

the core runs on every expression and on its type, and the two have to agree, as for a definition. the failures of the definitions of the
context were reported when they were added, so only the expression is judged. the runs inside the expression are
facts of it alone, and each is repeated here.
an expression that uses propositions, itself or through a name of the context,
or one in a context that does, is refused for every failure; any other passes
when the failure is a limit.
-}
verifyExpression :: [Goal] -> Context -> Expression -> Expression -> Either Text ()
verifyExpression goals context expression expressionType = case reported protected findings of
    [] -> Right ()
    finding : _ -> Left (renderFinding finding)
  where
    protected = contextUsesProp context || mentionsProp (propositionNames context) expression
    (_, coreEnvironment) = lowerCheckedContextCollecting context{contextRunFacts = contextRunFacts context ++ [(Identifier ("_expression_" <> Text.pack (show place)), statement, 0) | (place, statement) <- zip [0 :: Int ..] statements]}
    statements = concatMap (selectExpressions runStatement) [expression, expressionType]
    lowered = (,) <$> lowerCheckedTermWithType context [] (Just expressionType) expression <*> lowerCheckedType context [] expressionType
    findings = case lowered of
        Left failure -> [lowerFinding (goalIdentifiers goals) Nothing failure]
        Right (coreTerm, coreType) ->
            either (pure . coreErrorFinding) (const []) (Core.inferSort coreEnvironment [] coreType >> Core.check coreEnvironment [] coreTerm coreType)
                ++ map runFinding (runFailures context statements)
    runStatement node = case node of
        ByRun statement -> Just statement
        _ -> Nothing

-- | render a failure from the lowering adapter as a sentence.
renderLowering :: Either LowerError result -> Either Text result
renderLowering = first explainLowerError

{- | tell whether a context uses propositions, quotients or axioms.

every name counts that mentions one of them or depends on a name that does, and
so does every recorded fact. imported names stay in the context, so a module
that only imports propositions is detected too. only the names of the standard
prelude are left out: it is verified when it is loaded, and the decision type it
declares over propositions must not change how a program is checked that never
uses it. a name of the program that depends on such a name does count.
-}
contextUsesProp :: Context -> Bool
contextUsesProp context = not (Set.null (Set.difference reaching (contextTrustedNames context))) || any factUsesProp (contextRunFacts context)
  where
    reaching = propositionNames context
    factUsesProp (_, expression, _) = mentionsProp reaching expression

-- | the names of a context that mention propositions, quotients or axioms, or depend on a name that does.
propositionNames :: Context -> Set Identifier
propositionNames context = dependentNames owned (Map.keysSet (Map.filter (any expressionUsesProp) owned))
  where
    owned = ownedExpressions context

-- | tell whether an expression uses propositions, given the names of its context that do.
mentionsProp :: Set Identifier -> Expression -> Bool
mentionsProp names expression = expressionUsesProp expression || not (Set.disjoint names (freeVariables expression))

{- | the given names with every name that depends on one of them, where each name is
given with the expressions it stands behind. every name is visited once.
-}
dependentNames :: Map.Map Identifier [Expression] -> Set Identifier -> Set Identifier
dependentNames owned = grow Set.empty . Set.toList
  where
    users = Map.fromListWith (++) [(used, [name]) | (name, expressions) <- Map.toList owned, used <- Set.toList (Set.unions (map freeVariables expressions))]
    grow known pending = case pending of
        [] -> known
        name : rest
            | Set.member name known -> grow known rest
            | otherwise -> grow (Set.insert name known) (Map.findWithDefault [] name users ++ rest)

{- | the definitions of a context that depend on each axiom of the kernel.

an axiom gives a closed proof of a statement that no computation produces, so a
definition that uses one, directly or through other definitions, keeps its
type but its proof does not compute, and the trust footprint of a module lists
every definition that depends on it. the axioms are propext and the soundness
of quotients, listed in that order, and an axiom nothing uses is left out.

a name depends on an axiom when its type, its value, its witness, the
declaration of the data type or record it belongs to, or the default methods of
its class mention the axiom or a name that depends on it. the dependencies are
followed through every name of the context, the standard prelude included, so a
definition that reaches an axiom through a prelude theorem is still listed; only
names that are not part of the prelude are printed, and an alias of a definition
is listed only under the name it stands for.
-}
axiomUses :: Context -> [(Text, [Identifier])]
axiomUses context =
    [ (name, Set.toAscList listed)
    | (name, direct) <- axioms
    , let listed = Set.filter printable (dependentNames owned direct)
    , not (Set.null listed)
    ]
  where
    axioms =
        [ (axiomName AxiomPropext, directUses (Axiom AxiomPropext))
        , (quotientName QuotientSound, directUses (Quotient QuotientSound))
        ]
    owned = ownedExpressions context
    directUses axiom = Set.fromList [name | (name, expressions) <- Map.toList owned, any (anyExpression (== axiom)) expressions]
    printable name = Set.notMember name (contextTrustedNames context) && Map.notMember name (contextAliases context)

{- | the expressions each global name of a context stands behind.

a name owns its type, its value and its witness. a data type, a record and
their constructors and fields share the expressions of the declaration, since a
constructor type that mentions an axiom is a dependency of every use of the
type, and a class owns the default methods it declares.
-}
ownedExpressions :: Context -> Map.Map Identifier [Expression]
ownedExpressions context =
    Map.unionsWith
        (++)
        ( Map.map pure (contextTypes context)
            : Map.map pure (contextValues context)
            : Map.map pure (contextPartialWitnesses context)
            : Map.map (map snd) (contextClassDefaults context)
            : [Map.fromList (declarationOwners name (dataExpressions info) (map fst (dataConstructors info))) | (name, info) <- Map.toList (contextData context)]
                ++ [Map.fromList (declarationOwners name (recordExpressions info) [recordConName info]) | (name, info) <- Map.toList (contextRecords context)]
        )
  where
    declarationOwners name expressions members = [(owner, expressions) | owner <- name : members]
    dataExpressions info =
        dataUniverse info
            : map thirdOf (dataParams info ++ dataIndices info)
            ++ map snd (dataConstructors info)
    recordExpressions info =
        recordUniverse info
            : map thirdOf (recordParams info)
            ++ map recordFieldType (recordFields info)

-- | find the proposition sort or a quotient constant anywhere in an expression tree.
-- a quotient takes a relation into propositions and produces an identity proof,
-- so a program that uses one is verified by the core even if it never writes the sort.
expressionUsesProp :: Expression -> Bool
expressionUsesProp = anyExpression isProp
  where
    isProp (Universe PropLevel) = True
    isProp (Quotient _) = True
    isProp (Axiom _) = True
    isProp _ = False

-- | test a predicate on an expression and all of its subexpressions.
anyExpression :: (Expression -> Bool) -> Expression -> Bool
anyExpression predicate = not . null . selectExpressions (\node -> if predicate node then Just () else Nothing)

{- | what a function finds in an expression and all of its subexpressions, including
those inside case branches, guards and local statements.
-}
selectExpressions :: (Expression -> Maybe found) -> Expression -> [found]
selectExpressions select expression = maybe id (:) (select expression) (concatMap (selectExpressions select) (children expression))
  where
    children node = case node of
        Lambda _ _ domain body -> maybe [] pure domain ++ [body]
        Application _ function argument -> [function, argument]
        Pi _ _ domain codomain -> [domain, codomain]
        Let _ annotation value body -> maybe [] pure annotation ++ [value, body]
        Case target motive branches -> target : maybe [] (pure . snd) motive ++ concatMap branchExpressions branches
        Annotation term ty -> [term, ty]
        ByRun body -> [body]
        Located _ body -> [body]
        Projection term _ -> [term]
        RecordLiteral _ fields -> map snd fields
        Tuple fields -> fields
        _ -> []

-- | list the expressions a case branch holds in guards, bodies and local statements.
branchExpressions :: CaseBranch -> [Expression]
branchExpressions (CaseBranch _ rhss wheres) = concatMap rhsExpressions rhss ++ concatMap statementExpressions wheres

-- | list the expressions a guarded right-hand side holds.
rhsExpressions :: GuardedRhs -> [Expression]
rhsExpressions (GuardedRhs guards body) = concatMap guardExpressions guards ++ [body]

-- | list the expression a guard tests.
guardExpressions :: Guard -> [Expression]
guardExpressions guard = case guard of
    BoolGuard condition -> [condition]
    PatGuard _ condition -> [condition]

-- | list the expressions a clause holds in its right-hand sides and local statements.
clauseExpressions :: Clause -> [Expression]
clauseExpressions clause = concatMap rhsExpressions (clauseRhss clause) ++ concatMap statementExpressions (clauseWhere clause)

-- | list the expressions a statement holds, so local definitions are inspected.
statementExpressions :: Statement -> [Expression]
statementExpressions statement = case statement of
    TypeSignature _ ty -> [ty]
    Definition _ _ annotation body -> maybe [] pure annotation ++ [body]
    FunctionDefinition _ _ annotation clauses -> maybe [] pure annotation ++ concatMap clauseExpressions clauses
    FunctionClause clause -> clauseExpressions clause
    Evaluation term -> [term]
    DataDeclaration _ params universe constructors _ -> map thirdOf params ++ [universe] ++ map snd constructors
    TypeAlias _ params body -> map thirdOf params ++ [body]
    RecordDeclaration _ params universe fields _ _ -> map thirdOf params ++ [universe] ++ map recordFieldType fields
    ClassDeclaration _ superclasses params universe fields methods ->
        superclasses
            ++ concatMap (maybe [] pure . thirdOf) params
            ++ [universe]
            ++ map recordFieldType fields
            ++ concatMap (concatMap clauseExpressions . snd) methods
    InstanceDeclaration _ params headType methods ->
        map thirdOf params ++ [headType] ++ concatMap (concatMap clauseExpressions . snd) methods
    _ -> []

-- | project the last component of a triple.
thirdOf :: (first, second, third) -> third
thirdOf (_, _, value) = value
