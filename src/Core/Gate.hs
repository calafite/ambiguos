{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-23

{- | the trust gate between the elaborator and the independent core checker for
proposition-using code.

the elaborator guard for large elimination is a convenience that gives readable
diagnostics. this gate is the backstop: any context or expression that mentions
the proposition sort is lowered and verified by the core, and every failure of
the lowering adapter is reported instead of skipped. every entry point that can
add definitions or run code (module loading and the repl) goes through it.
-}
module Core.Gate (
    verifyCoreContext,
    verifyPropContext,
    verifyPropExpression,
    axiomUses,
    contextUsesProp,
    expressionUsesProp,
) where

import AST (CaseBranch (..), Clause (..), Expression (..), Guard (..), GuardedRhs (..), Identifier, QuotientConstant (..), RecordField (..), RecordInfo (..), Statement (..), UniverseLevel (..))
import qualified Core.Check as Core
import Core.Explain (explainCoreError, explainLowerError, explainValidationError)
import Core.Lower (LowerError, lowerCheckedContext, lowerCheckedTermWithType)
import Core.Validate (validateClosedGlobalEnv)
import Data.Bifunctor (first)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Text (Text)
import Substitution (freeVariables)
import TypeChecker.Types (Context (..), DataInfo (..))

{- | verify a whole context with the core when it mentions the proposition sort.

contexts without propositions are skipped, because only propositions add rules
the elaborator could get wrong. failure to lower the context is an error, never
a pass. returns the rendered core failure.
-}
verifyPropContext :: Context -> Either Text ()
verifyPropContext context
    | not (contextUsesProp context) = Right ()
    | otherwise = verifyCoreContext context

{- | verify a whole context with the core, whether or not it mentions propositions.

every definition and every partial body is lowered and checked. failure to
lower the context is an error, never a pass. returns the rendered core failure.
-}
verifyCoreContext :: Context -> Either Text ()
verifyCoreContext context = do
    coreEnvironment <- renderLowering (lowerCheckedContext context)
    first explainValidationError (validateClosedGlobalEnv coreEnvironment)

{- | verify one elaborated expression, given its inferred type, in a context.

the check runs whenever the context or the expression mentions propositions,
because an ill kinded application is as unsafe as a bad elimination. lowering
and type inference failures are reported, so an expression the adapter cannot
handle is rejected rather than evaluated unchecked.
-}
verifyPropExpression :: Context -> Expression -> Expression -> Either Text ()
verifyPropExpression context expression expressionType
    | not (contextUsesProp context || expressionUsesProp expression) = Right ()
    | otherwise = do
        coreEnvironment <- renderLowering (lowerCheckedContext context)
        coreTerm <- renderLowering (lowerCheckedTermWithType context [] (Just expressionType) expression)
        _ <- first explainCoreError (Core.infer coreEnvironment [] coreTerm)
        Right ()

-- | render a failure from the lowering adapter as a sentence.
renderLowering :: Either LowerError result -> Either Text result
renderLowering = first explainLowerError

{- | tell whether any type, value, declaration or recorded fact in a context
mentions the proposition sort. imported names stay in the context, so a module
that only imports propositions is detected too. the names of the standard
prelude are left out: it is verified when it is loaded, and the decision type it
declares over propositions must not send every program that imports it to the
core.
-}
contextUsesProp :: Context -> Bool
contextUsesProp context =
    any expressionUsesProp (Map.elems (untrusted (contextTypes context)) ++ Map.elems (untrusted (contextValues context)) ++ Map.elems (untrusted (contextPartialWitnesses context)))
        || any expressionUsesProp (map snd (concat (Map.elems (untrusted (contextClassDefaults context)))))
        || any (\(_, expression, _) -> expressionUsesProp expression) (contextRunFacts context)
        || any dataUsesProp (Map.elems (untrusted (contextData context)))
        || any recordUsesProp (Map.elems (untrusted (contextRecords context)))
  where
    untrusted = Map.filterWithKey (\name _ -> Set.notMember name (contextTrustedNames context))
    dataUsesProp info =
        expressionUsesProp (dataUniverse info)
            || any (expressionUsesProp . thirdOf) (dataParams info ++ dataIndices info)
            || any (expressionUsesProp . snd) (dataConstructors info)
    recordUsesProp info =
        expressionUsesProp (recordUniverse info)
            || any (expressionUsesProp . thirdOf) (recordParams info)
            || any (expressionUsesProp . recordFieldType) (recordFields info)

{- | the definitions of a context that depend on the axiom of quotient soundness.

soundness is the one axiom of the language: it gives a closed proof that two
different classes are identical, which no computation produces. a definition
that uses it, directly or through other definitions, keeps its type, but its
proof does not compute, so the trust footprint of a module lists every
definition that depends on it. names of the standard prelude are left out, as
for the proposition gate, and an alias of a definition is listed only under the
name it stands for.
-}
axiomUses :: Context -> [Identifier]
axiomUses context = Set.toAscList (dependents direct)
  where
    values = Map.filterWithKey eligible (contextValues context)
    eligible name _ = Set.notMember name (contextTrustedNames context) && Map.notMember name (contextAliases context)
    direct = Set.fromList [name | (name, value) <- Map.toList values, anyExpression isSoundness value]
    dependents known
        | Set.null added = known
        | otherwise = dependents (Set.union known added)
      where
        added = Set.fromList [name | (name, value) <- Map.toList values, Set.notMember name known, not (Set.disjoint known (freeVariables value))]
    isSoundness expression = case expression of
        Quotient QuotientSound -> True
        _ -> False

-- | find the proposition sort or a quotient constant anywhere in an expression tree.
-- a quotient takes a relation into propositions and produces an identity proof,
-- so a program that uses one is verified by the core even if it never writes the sort.
expressionUsesProp :: Expression -> Bool
expressionUsesProp = anyExpression isProp
  where
    isProp (Universe (UFixed (-2))) = True
    isProp (Quotient _) = True
    isProp (Axiom _) = True
    isProp _ = False

{- | test a predicate on an expression and all of its subexpressions, including
those inside case branches, guards and local statements.
-}
anyExpression :: (Expression -> Bool) -> Expression -> Bool
anyExpression predicate expression = predicate expression || any (anyExpression predicate) (children expression)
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
