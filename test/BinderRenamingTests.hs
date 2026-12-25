{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-24
-- modified: 2026-12-25

{- | the rules that keep the numbers of variables apart, each tested on terms built by hand.

the binders of a source text have even numbers, those the elaborator adds have odd ones, and those of
stored and renamed terms have negative ones. a variable that a stored term leaves unbound is refused.
-}
module BinderRenamingTests (testBinderRenaming) where

import AST (CaseBranch (..), Expression (..), GuardedRhs (..), Identifier (..), LocalId (..), Pattern (..), RecordField (..), RecordInfo (..), Statement (..), UniverseLevel (..), Visibility (..), localIdentifier)
import Control.Monad (replicateM)
import Data.Either (isLeft, isRight)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Evaluation (Value (..), emptyEnvironment, evaluate, insertVar, quote)
import SourceResolution (expressionIdentifiers, renameBranchBinders, resolveExpression, resolveExpressionIn, resolveStatements, separateBinders, separateTelescope)
import Substitution (alphaEquivalent, freeVariables, freshLocalIdentifier, substitute)
import Support (assert)
import TypeChecker.Meta (applyCodomain, freshMeta, orderedMetaIds, solvePattern, zonk)
import TypeChecker.Types (Context (..), DataInfo (..), Elab, emptyContext, enterBinder, extendContextDefinition, extendContextLet, extendContextMutualDefinitions, extendContextPartialDefinition, extendContextType, freshLocal, openBinder, recordPartialWitness, reserveNumbers, runElab, storeConstructor, storeData, storeGlobalType, storeRecord)
import TypeChecker.Unify (unify)
import TypeChecker.Universe (peelIndexTelescope)

-- | run every group.
testBinderRenaming :: IO ()
testBinderRenaming = do
    testRanges
    testStoredBinders
    testStoredForms
    testStoredTelescopes
    testChosenNames
    testRecordSubject
    testEnteredBinders
    testDependentMetavariables
    testIndexNames
    testUnboundVariables
    testHiddenFields

-- | each source of numbers keeps to its own range.
testRanges :: IO ()
testRanges = do
    assert (all isEven (numbersOf (resolveExpressionIn [numbered 5] sourceTerm))) "a source binder gets a number that is odd or negative"
    assert (all isEven (concatMap statementNumbers (resolveStatements [Evaluation sourceTerm, Evaluation sourceTerm]))) "a binder of a batch gets a number that is odd or negative"
    assert (all (< 0) (numbersOf (resolveExpression sourceTerm))) "a generated binder gets a number of a source text"
    assert (freshNumber [] < 0) "a renamed binder gets a number of a source text"
    assert (freshNumber [numbered 8, Identifier "Nat", numbered (-4), numbered 3] == -5) "a renamed binder is not below every used number"
  where
    sourceTerm = Lambda Explicit (Identifier "x") Nothing (Lambda Explicit (Identifier "y") Nothing (Variable (Identifier "x")))
    isEven number = number >= 0 && even number
    freshNumber used = numberOf (freshLocalIdentifier (numbered 2) (Set.fromList used))
    statementNumbers statement = case statement of
        Evaluation expression -> numbersOf expression
        _ -> []

-- | a stored term has binders with negative numbers only, no two alike, and keeps its meaning.
testStoredBinders :: IO ()
testStoredBinders = mapM_ separated terms
  where
    terms =
        [ ("a product", arrow 3 (variable 3))
        , ("a product below another", arrow 5 (arrow 7 (apply (variable 5) (variable 7))))
        , ("a lambda beside a free variable with its number", apply (variable 3) (lambda 3 (variable 3)))
        , ("a lambda in the domain of another", Lambda Explicit (numbered 7) (Just (arrow 3 (variable 3))) (variable 7))
        , ("a local definition", Let (numbered 3) Nothing (variable 3) (variable 3))
        , ("a motive", Case (variable 3) (Just (numbered 7, variable 7)) [])
        , ("a pattern variable", Case (variable 3) Nothing [branch [PatVar (numbered 7)] (apply (variable 7) (variable 3))])
        , ("a hidden field", Case (variable 3) Nothing [branch [PatHidden (numbered 7), PatWild] (variable 7)])
        , ("two lambdas with one number", lambda 3 (lambda 3 (variable 3)))
        , ("binders with negative numbers already", lambda (-1) (lambda (-2) (apply (variable (-1)) (variable (-2)))))
        ]
    separated (label, term) = do
        let stored = separateBinders term
            bound = [number | number <- numbersOf stored, number < 0]
        assert (all (`elem` map numberOf (Set.toList (freeVariables term))) [number | number <- numbersOf stored, number >= 0]) (label ++ ": a binder keeps its number")
        assert (not (null bound)) (label ++ ": no binder is renamed")
        assert (alphaEquivalent stored term) (label ++ ": the meaning changes")
        assert (freeVariables stored == freeVariables term) (label ++ ": the free variables change")

{- | what a context keeps of a global name has binders with negative numbers only.
the names that are bound around it, which are local, are kept as they are given.
-}
testStoredForms :: IO ()
testStoredForms = do
    mapM_ (\(label, stored) -> assert (all (< 0) (numbersOf stored) && not (null (numbersOf stored))) (label ++ " keeps the number of a binder")) kept
    assert (Map.lookup (numbered 5) (contextTypes (extendContextType (numbered 5) term emptyContext)) == Just term) "the type of a local name is changed"
  where
    name = Identifier "stored"
    term = arrow 3 (variable 3)
    typeOf context = Map.findWithDefault term name (contextTypes context)
    valueOf context = Map.findWithDefault term name (contextValues context)
    kept =
        [ ("the type of a global", typeOf (storeGlobalType name term emptyContext))
        , ("the type of an assumed global", typeOf (extendContextType name term emptyContext))
        , ("the type of a constructor", typeOf (storeConstructor name term emptyContext))
        , ("the type of a definition", typeOf (extendContextDefinition name term term emptyContext))
        , ("the value of a definition", valueOf (extendContextDefinition name term term emptyContext))
        , ("the type of a member of a group", typeOf (extendContextMutualDefinitions [(False, name, term, term)] emptyContext))
        , ("the value of a member of a group", valueOf (extendContextMutualDefinitions [(False, name, term, term)] emptyContext))
        ]

-- | the parameters of a declaration are renamed in the later domains and in what they bind, and in nothing else.
testStoredTelescopes :: IO ()
testStoredTelescopes = do
    assert (map binderNumber parameters == [-1, -2]) "the parameters do not get new numbers in order"
    assert (domains == [Universe TypeLevel, Variable (binderName (head' parameters))]) "a later domain does not follow the parameter"
    assert (freeVariables (rename (apply (variable 2) (apply (variable 4) (variable 9)))) == Set.fromList (numbered 9 : map binderName parameters)) "the body does not follow the parameters"
    assert (all (`notElem` [-1, -2]) [number | number <- numbersOf (rename (lambda 6 (variable 6))), number < 0]) "a binder of the body takes the number of a parameter"
  where
    (parameters, rename) = separateTelescope [(Explicit, numbered 2, Universe TypeLevel), (Explicit, numbered 4, variable 2)]
    domains = [domain | (_, _, domain) <- parameters]
    binderName (_, name, _) = name
    binderNumber = numberOf . binderName
    head' = foldr const (Explicit, numbered 0, variable 0)

-- | the names chosen for the binders of a branch replace them where they are bound and used, and no other binder changes.
testChosenNames :: IO ()
testChosenNames = do
    assert (renamed == expected) ("a branch is renamed to " ++ show renamed)
    assert (renameBranchBinders Map.empty original == original) "a branch without chosen names changes"
  where
    original = CaseBranch (PatAs (numbered 2) (PatCon (Identifier "Succ") [PatHidden (numbered 4), PatVar (numbered 6)])) [GuardedRhs [] (apply (variable 2) (apply (variable 4) (lambda 8 (variable 6))))] [Definition False (numbered 10) Nothing (variable 6)]
    expected = CaseBranch (PatAs (numbered 1) (PatCon (Identifier "Succ") [PatHidden (numbered 3), PatVar (numbered 5)])) [GuardedRhs [] (apply (variable 1) (apply (variable 3) (lambda 8 (variable 5))))] [Definition False (numbered 10) Nothing (variable 5)]
    renamed = renameBranchBinders (Map.fromList [(numbered 2, numbered 1), (numbered 4, numbered 3), (numbered 6, numbered 5)]) original

-- | the record that an update starts from is a use of its variable.
testRecordSubject :: IO ()
testRecordSubject = do
    assert (Set.member (numbered 3) (freeVariables update)) "the subject of an update is not free"
    assert (substitute (numbered 3) (variable 5) update == RecordLiteral (numbered 5) fields) "the subject of an update is not renamed"
    assert (substitute (numbered 3) (variable 5) (lambda 5 update) /= lambda 5 (RecordLiteral (numbered 5) fields)) "a binder captures the subject of an update"
    assert (Set.notMember (numbered 3) (freeVariables (substitute (numbered 3) (apply (variable 5) (variable 7)) update))) "a subject replaced by an application is still free"
  where
    fields = [(Identifier "first", variable 9)]
    update = RecordLiteral (numbered 3) fields

{- | a binder keeps the number of the source text once. a copy of the text, a binder of the checker and
a binder of a type get a number that nothing had before.
-}
testEnteredBinders :: IO ()
testEnteredBinders = do
    assert (numbersFrom (replicateM 3 (freshLocal (Identifier "x"))) == Right [1, 3, 5]) "two added variables share a number"
    assert (numbersFrom (reserveNumbers [numbered 7, numbered 12] >> replicateM 2 (freshLocal (Identifier "x"))) == Right [9, 11]) "a reserved number is given again"
    assert (numbersFrom (replicateM 2 (enterBinder emptyContext (numbered 4) [])) == Right [4, 1]) "a copy of a source binder keeps its number"
    assert (numbersFrom (traverse (\name -> enterBinder emptyContext name []) [numbered (-2), numbered 5, Identifier "x"]) == Right [1, 3, 5]) "a binder that the checker made keeps its number"
    assert (numbersFrom (replicateM 2 (openBinder emptyContext (numbered 4) [])) == Right [1, 3]) "a binder of a type keeps its number"
    assert (numbersFrom (pure <$> openBinder (extendContextType (numbered 4) (Universe TypeLevel) emptyContext) (numbered 4) []) == Right [1]) "a binder of a type takes the number of a variable in scope"

{- | a metavariable made below a binder may be solved by an expression that mentions the binder.
the binder keeps its number then, unless a variable in scope has that number. when the binder is
replaced by an argument or becomes a parameter of a solution, the metavariable may not mention it any
more, and two binders opened together are a variable that no metavariable made outside can mention.
-}
testDependentMetavariables :: IO ()
testDependentMetavariables = do
    assert (numbersFrom (opened emptyContext) == Right [3]) "a binder that a metavariable can mention gets another number"
    assert (numbersFrom (opened inner) == Right [1]) "a binder that a metavariable can mention takes the number of a variable in scope"
    assert (isRight (runElab emptyContext (below >>= solvedByBinder))) "a metavariable cannot be solved by the binder above it"
    assert (isLeft (runElab emptyContext (below >>= applyCodomain (numbered 3) (Universe TypeLevel) >>= solvedByBinder))) "a codomain keeps a metavariable that mentions the parameter after it was replaced"
    assert (isLeft (runElab emptyContext (below >>= asSolution >>= solvedByBinder))) "a solution keeps a metavariable that mentions its parameter"
    assert (isLeft (runElab emptyContext (below >>= \body -> unify inner (arrow 3 body) (arrow 5 (variable 5))))) "a metavariable is solved by the variable of two binders below which it was not made"
  where
    inner = extendContextType (numbered 3) (Universe TypeLevel) emptyContext
    below = freshMeta inner (Universe TypeLevel)
    opened context = below >>= \body -> pure <$> openBinder context (numbered 3) [body]
    solvedByBinder body = unify inner body (variable 3)
    asSolution body = do
        solved <- freshMeta emptyContext (arrow 3 (Universe TypeLevel))
        mapM_ (\solvedId -> solvePattern inner solvedId [(Explicit, numbered 3)] body) (orderedMetaIds solved)
        zonk body

{- | the indices of a datatype come into scope as new variables, also when a definition gives the kind.
the binders of a stored definition have negative numbers, and one in scope could meet another.
-}
testIndexNames :: IO ()
testIndexNames =
    assert (either (const False) ((== [(1, Universe TypeLevel), (3, Variable (numbered 1))]) . map index) (runElab emptyContext (fst <$> peelIndexTelescope context (Variable (Identifier "Family"))))) "an index of a stored kind keeps the number it has there"
  where
    context = extendContextDefinition (Identifier "Family") (Universe TypeLevel) (Pi Explicit (numbered 2) (Universe TypeLevel) (Pi Explicit (numbered 4) (variable 2) (Universe TypeLevel))) emptyContext
    index (_, name, domain) = (numberOf name, domain)

-- | no elaboration returns a context in which the stored form of a global name leaves a variable unbound.
testUnboundVariables :: IO ()
testUnboundVariables = do
    mapM_ (\(label, store) -> assert (isLeft (runElab emptyContext (pure (store (variable 3))))) (label ++ " is stored with an unbound variable")) stores
    mapM_ (\(label, store) -> assert (isRight (runElab emptyContext (pure (store (arrow 3 (variable 3)))))) (label ++ " is refused without an unbound variable")) stores
    assert (isRight (runElab emptyContext (pure (extendContextType (numbered 5) (variable 3) emptyContext)))) "a local variable may not depend on another"
  where
    name = Identifier "stored"
    closedType = Universe TypeLevel
    stores :: [(String, Expression -> Context)]
    stores =
        [ ("the type of a global", \term -> storeGlobalType name term emptyContext)
        , ("the type of an assumed global", \term -> extendContextType name term emptyContext)
        , ("the type of a definition", \term -> extendContextDefinition name term closedType emptyContext)
        , ("the value of a definition", \term -> extendContextDefinition name closedType term emptyContext)
        , ("the value of a local name spelled as a global", \term -> extendContextLet name closedType term emptyContext)
        , ("a partial definition", \term -> extendContextPartialDefinition name closedType term emptyContext)
        , ("a member of a group", \term -> extendContextMutualDefinitions [(False, name, closedType, term)] emptyContext)
        , ("a witness", \term -> recordPartialWitness name term emptyContext)
        , ("a constructor", \term -> storeConstructor name term emptyContext)
        , ("the constructor of a datatype", \term -> storeData name (DataInfo [] [] closedType [(Identifier "Made", term)]) emptyContext)
        , ("the parameter of a datatype", \term -> storeData name (DataInfo [(Explicit, numbered 9, term)] [] closedType []) emptyContext)
        , ("the field of a record", \term -> storeRecord name (RecordInfo name [] closedType [RecordField (Identifier "field") term] (Identifier "mkstored")) emptyContext)
        ]

-- | a match binds the hidden fields of a constructor, which come after the parameters among its hidden arguments.
testHiddenFields :: IO ()
testHiddenFields = do
    assert (result [PatHidden (numbered 3), PatWild] (value [hidden "Nat", hidden "Zero", written "Unit"]) == Variable (Identifier "Zero")) "a hidden field is not read after the parameters"
    assert (result [PatHidden (numbered 3), PatWild] (value [hidden "Zero", written "Unit"]) == Variable (Identifier "Zero")) "a hidden field of a datatype without parameters is not read"
    assert (isStuck (result [PatHidden (numbered 3), PatWild] (value [written "Unit"]))) "a match without the hidden field leaves its variable free"
  where
    result patterns scrutinee = quote Set.empty (evaluate environment (Case scrutinee Nothing [branch patterns (variable 3)]))
    environment = insertVar (Identifier "Made") (VCon (Identifier "Made") []) emptyEnvironment
    value = foldl (\function (visibility, argument) -> Application visibility function argument) (Variable (Identifier "Made"))
    hidden text = (Implicit, Variable (Identifier text))
    written text = (Explicit, Variable (Identifier text))
    isStuck term = case term of
        Case{} -> True
        _ -> False

-- | the numbers of the names that an elaboration gives.
numbersFrom :: Elab [Identifier] -> Either () [Integer]
numbersFrom action = either (const (Left ())) (Right . map numberOf) (runElab emptyContext action)

-- | the numbers of every name in an expression, where it is bound and where it is used.
numbersOf :: Expression -> [Integer]
numbersOf expression = [value | name <- expressionIdentifiers expression, Just (LocalId value) <- [identifierLocalId name]]

-- | the number of a name, or one that no test uses for a name without a number.
numberOf :: Identifier -> Integer
numberOf name = maybe 1000 (\(LocalId value) -> value) (identifierLocalId name)

-- | a local name with a number.
numbered :: Integer -> Identifier
numbered number = localIdentifier (LocalId number) (Identifier "x")

-- | the variable with a number.
variable :: Integer -> Expression
variable = Variable . numbered

-- | an explicit application.
apply :: Expression -> Expression -> Expression
apply = Application Explicit

-- | a product over the types that binds the name with a number.
arrow :: Integer -> Expression -> Expression
arrow number = Pi Explicit (numbered number) (Universe TypeLevel)

-- | a lambda without a written domain that binds the name with a number.
lambda :: Integer -> Expression -> Expression
lambda number = Lambda Explicit (numbered number) Nothing

-- | a branch for one constructor with the given arguments and body.
branch :: [Pattern] -> Expression -> CaseBranch
branch arguments body = CaseBranch (PatCon (Identifier "Made") arguments) [GuardedRhs [] body] []
