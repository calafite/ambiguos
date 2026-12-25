{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-25

module PropGuardTests (testPropGuard) where

import AST (Expression (..), Identifier (..), Statement, Visibility (..))
import Core.Gate (verifyCoreContext, verifyExpression, verifyModuleContext)
import Data.Either (isLeft)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Module
import Parser (parseExpression, parseProgram)
import Support (assert, orFail)
import TypeChecker (Context (..), DataInfo (..), checkStatements, renderTypeDiagnostic, synthesize)

-- | source of a two constructor proposition shared by every probe below.
choiceSource :: Text
choiceSource = "data Choice :: Prop where\n    LeftChoice :: Choice\n    RightChoice :: Choice\n"

-- | source of a single constructor proposition used to build a tampered context.
singleSource :: Text
singleSource = "data Single :: Prop where\n    OnlyChoice :: Single\n\nuse :: Single -> Nat\nuse s = case s of\n    OnlyChoice -> Zero\n"

-- | run every proposition guard probe against a context that already has the prelude.
testPropGuard :: Context -> IO ()
testPropGuard preludeContext = do
    choiceContext <- checkSource "Choice declaration" preludeContext choiceSource
    mapM_ (assertElaboratorRejects choiceContext) elaboratorProbes
    mapM_ (assertAccepted choiceContext) acceptedProbes
    testApplicationProbes choiceContext
    testExpressionProbes choiceContext
    testGate preludeContext choiceContext
    testGateBodies choiceContext
    testGateExpressions preludeContext choiceContext
    testModuleRoutes

-- | programs that only the elaborator should be asked to reject, with the text its diagnostic must contain.
elaboratorProbes :: [(String, Text, Text)]
elaboratorProbes =
    [
        ( "where clause without a signature"
        , "f :: Choice -> Nat\nf c = go c\n  where\n    go LeftChoice = Zero\n    go RightChoice = Succ Zero\n"
        , "cannot eliminate proposition 'Choice'"
        )
    ,
        ( "where clause under guards"
        , "f :: Choice -> Nat\nf c\n    | isLeft = Zero\n    | otherwise = Succ Zero\n  where\n    isLeft = go c\n    go LeftChoice = True\n    go RightChoice = False\n"
        , "cannot eliminate proposition 'Choice'"
        )
    ,
        ( "clauses without any signature"
        , "g LeftChoice = Zero\ng RightChoice = Succ Zero\n"
        , "Choice"
        )
    ,
        ( "a type computed from a proposition"
        , "F :: Nat -> Type\nF n = Choice\n"
        , "Prop"
        )
    ,
        ( "a proposition passed for an implicit type argument"
        , "idT :: {A :: Type} -> A -> A\nidT x = x\n\nuse :: Choice\nuse = idT LeftChoice\n"
        , "Expected: Type  |  Actual: Prop"
        )
    ,
        ( "a proposition stored in an option type"
        , "wrapped :: Maybe Choice\nwrapped = Just LeftChoice\n"
        , "Expected: Type  |  Actual: Prop"
        )
    ,
        ( "an unapplied type family used as a type"
        , "g :: List -> Nat\ng xs = Zero\n"
        , "Expected a Type universe"
        )
    ,
        ( "an unapplied proposition family used as a type"
        , "data Ev :: Nat -> Prop where\n    EvZero :: Ev Zero\n\nh :: Ev -> Nat\nh e = Zero\n"
        , "Expected a Type universe"
        )
    ,
        ( "a path eliminator motive that returns a number"
        , "badJ :: (n :: Nat) -> Id Nat n Zero -> Nat\nbadJ n p = J Nat n (\\z _ -> Zero) Zero Zero p\n"
        , "mismatch"
        )
    ,
        ( "a constructor branch beside a wildcard branch"
        , "f :: Choice -> Nat\nf c = case c of\n    LeftChoice -> Zero\n    _ -> Succ Zero\n"
        , "cannot eliminate proposition 'Choice'"
        )
    ,
        ( "a wildcard branch after every constructor branch"
        , "f :: Choice -> Nat\nf c = case c of\n    LeftChoice -> Zero\n    RightChoice -> Zero\n    _ -> Succ Zero\n"
        , "cannot eliminate proposition 'Choice'"
        )
    ,
        ( "a proposition declared through a definition of its sort"
        , "Sort :: Type\nSort = Prop\n\ndata Hidden :: Sort where\n    FirstHidden :: Hidden\n    SecondHidden :: Hidden\n\npick :: Hidden -> Nat\npick h = case h of\n    FirstHidden -> Zero\n    SecondHidden -> Succ Zero\n"
        , "cannot eliminate proposition 'Hidden'"
        )
    ]

-- | programs that must keep checking, so the guard is not over strict.
acceptedProbes :: [(String, Text)]
acceptedProbes =
    [
        ( "where clause returning a proof"
        , "keep :: Choice -> Choice\nkeep c = go c\n  where\n    go LeftChoice = LeftChoice\n    go RightChoice = RightChoice\n"
        )
    ,
        ( "case returning a proof"
        , "swap :: Choice -> Choice\nswap c = case c of\n    LeftChoice -> RightChoice\n    RightChoice -> LeftChoice\n"
        )
    ,
        ( "a path eliminator whose motive returns a proposition"
        , "moveProof :: (n :: Nat) -> Id Nat n Zero -> Choice -> Choice\nmoveProof n p c = J Nat n (\\z _ -> Choice) c Zero p\n"
        )
    ,
        ( "a path eliminator whose motive returns a universe"
        , "moveType :: (n :: Nat) -> Id Nat n Zero -> Type\nmoveType n p = J Nat n (\\z _ -> Type) Nat Zero p\n"
        )
    ,
        ( "a path eliminator whose motive returns a product into a proposition"
        , "moveFunction :: (n :: Nat) -> Id Nat n Zero -> (Choice -> Choice) -> (Choice -> Choice)\nmoveFunction n p f = J Nat n (\\z _ -> Choice -> Choice) f Zero p\n"
        )
    ,
        ( "case with only a wildcard branch returning data"
        , "ignore :: Choice -> Nat\nignore c = case c of\n    _ -> Zero\n"
        )
    ,
        ( "case with only a variable branch returning data"
        , "ignoreNamed :: Choice -> Nat\nignoreNamed c = case c of\n    other -> Succ Zero\n"
        )
    ,
        ( "case with only a variable branch returning the proof itself"
        , "same :: Choice -> Choice\nsame c = case c of\n    other -> other\n"
        )
    ,
        ( "single constructor proposition declared through a definition of its sort"
        , "Sort :: Type\nSort = Prop\n\ndata Lone :: Sort where\n    OnlyLone :: Lone\n\nuse :: Lone -> Nat\nuse l = case l of\n    OnlyLone -> Zero\n"
        )
    ]

-- | expressions that reach a proposition case without a known scrutinee type.
testApplicationProbes :: Context -> IO ()
testApplicationProbes choiceContext = do
    rejected <- orFail "applied lambda parse" (parseExpression "(\\c -> case c of { LeftChoice -> Zero; RightChoice -> Succ Zero }) LeftChoice")
    case synthesize choiceContext rejected of
        Left diagnostic ->
            assert
                ("cannot eliminate proposition 'Choice'" `Text.isInfixOf` renderTypeDiagnostic Nothing Nothing diagnostic)
                ("an applied lambda eliminating a proposition names it: " ++ show diagnostic)
        Right _ -> assert False "an applied lambda cannot eliminate a two constructor proposition into Type"
    accepted <- orFail "proof case parse" (parseExpression "case LeftChoice of { LeftChoice -> RightChoice; RightChoice -> LeftChoice }")
    case synthesize choiceContext accepted of
        Right (elaborated, expressionType, _) ->
            assert (verifyExpression [] choiceContext elaborated expressionType == Right ()) "the core gate accepts a case that returns proofs"
        Left diagnostic -> assert False ("a case that returns proofs checks: " ++ show diagnostic)
    applied <- orFail "applied proof lambda parse" (parseExpression "(\\c -> case c of { LeftChoice -> RightChoice; RightChoice -> LeftChoice }) LeftChoice")
    case synthesize choiceContext applied of
        Right (elaborated, expressionType, _) -> do
            assert (verifyExpression [] choiceContext elaborated expressionType == Right ()) "the core gate reads an applied lambda that returns proofs"
            assert (isLeft (verifyExpression [] choiceContext elaborated (Variable (Identifier "Nat")))) "the core gate accepts an applied lambda at another type"
        Left diagnostic -> assert False ("a lambda that returns proofs checks: " ++ show diagnostic)
    unverifiable <- orFail "nested case parse" (parseExpression "case (case Just Zero of { Just n -> Just n; Nothing -> Nothing }) of { Just _ -> LeftChoice; Nothing -> RightChoice }")
    case synthesize choiceContext unverifiable of
        Right (elaborated, expressionType, _) ->
            assert (isLeft (verifyExpression [] choiceContext elaborated expressionType)) "the core gate fails closed on a case it cannot lower"
        Left diagnostic -> assert False ("a case over a case checks: " ++ show diagnostic)

-- | expressions without a case that the repl must reject as readably as a declaration.
testExpressionProbes :: Context -> IO ()
testExpressionProbes choiceContext = mapM_ assertExpressionRejected ["[LeftChoice]", "Just LeftChoice"]
  where
    assertExpressionRejected source = do
        expression <- orFail ("expression parse " ++ Text.unpack source) (parseExpression source)
        case synthesize choiceContext expression of
            Left diagnostic ->
                assert
                    ("Expected: Type  |  Actual: Prop" `Text.isInfixOf` renderTypeDiagnostic Nothing Nothing diagnostic)
                    (Text.unpack source ++ ": the diagnostic names the sorts: " ++ show diagnostic)
            Right _ -> assert False (Text.unpack source ++ ": a proposition cannot be stored in a type former")

-- | the core must see the bodies of partial definitions, not only their witnesses.
testGateBodies :: Context -> IO ()
testGateBodies choiceContext = do
    partialContext <- checkSource "partial declaration" choiceContext partialSource
    assert (verifyCoreContext partialContext == Right ()) "the core accepts a well typed partial body"
    let tamperedPartial = withValue "total" (Variable (Identifier "LeftChoice")) partialContext
        tamperedImplicit = withValue "total" illKindedBody partialContext
    assert (isLeft (verifyCoreContext tamperedPartial)) "the core verifies the body of a partial definition, not only its witness"
    assert (isLeft (verifyModuleContext [] tamperedPartial)) "the proposition gate verifies the body of a partial definition"
    assert (isLeft (verifyCoreContext tamperedImplicit)) "the core rejects a proposition passed for an implicit type argument"
  where
    partialSource = "idT :: {A :: Type} -> A -> A\nidT x = x\n\npartial total :: Nat -> Nat\npartial total n = Zero\n"
    withValue name body context = context{contextValues = Map.insert (Identifier name) body (contextValues context)}
    illKindedBody =
        Lambda Explicit (Identifier "n") (Just (Variable (Identifier "Nat"))) $
            Application
                Explicit
                (Lambda Explicit (Identifier "q") (Just (Variable (Identifier "Choice"))) (Variable (Identifier "Zero")))
                (Application Explicit (Application Implicit (Variable (Identifier "idT")) (Variable (Identifier "Choice"))) (Variable (Identifier "LeftChoice")))

-- | the core gate must check an elaborated expression even when it has no case.
testGateExpressions :: Context -> Context -> IO ()
testGateExpressions preludeContext choiceContext = do
    let natType = Variable (Identifier "Nat")
        listOfProofs = Application Explicit (Application Implicit (Variable (Identifier "Just")) (Variable (Identifier "Choice"))) (Variable (Identifier "LeftChoice"))
    assert (isLeft (verifyExpression [] choiceContext listOfProofs (Application Explicit (Variable (Identifier "Maybe")) (Variable (Identifier "Choice"))))) "the gate checks an expression that has no case"
    assert (verifyExpression [] preludeContext (Variable (Identifier "Zero")) natType == Right ()) "the gate accepts a well typed expression without propositions"

-- | the core gate must reject what the elaborator is not asked to see.
testGate :: Context -> Context -> IO ()
testGate preludeContext choiceContext = do
    assert (verifyModuleContext [] preludeContext == Right ()) "a context without propositions passes the gate"
    assert (verifyModuleContext [] choiceContext == Right ()) "a valid proposition context passes the gate"
    singleContext <- checkSource "Single declaration" preludeContext singleSource
    assert (verifyModuleContext [] singleContext == Right ()) "a single constructor proposition may eliminate into Type"
    let tampered = addConstructor singleContext
    case verifyModuleContext [] tampered of
        Left message ->
            assert ("cannot eliminate proposition 'Single' into Type" `Text.isInfixOf` message && not ("PropEliminationForbidden" `Text.isInfixOf` message)) ("the gate names the forbidden elimination: " ++ Text.unpack message)
        Right () -> assert False "the gate rejects a tampered context that eliminates a two constructor proposition into Type"
  where
    addConstructor context =
        context
            { contextData = Map.adjust extend (Identifier "Single") (contextData context)
            , contextTypes = Map.insert (Identifier "OtherChoice") (Variable (Identifier "Single")) (contextTypes context)
            }
    extend info =
        info{dataConstructors = dataConstructors info ++ [(Identifier "OtherChoice", Variable (Identifier "Single"))]}

-- | parse and check a source text, stopping the suite on any failure.
checkSource :: String -> Context -> Text -> IO Context
checkSource label context source = do
    statements <- parseStatements label source
    (updated, _, _) <- orFail label (checkStatements context statements)
    pure updated

-- | parse a source text into statements, stopping the suite on a syntax error.
parseStatements :: String -> Text -> IO [Statement]
parseStatements label source = orFail (label ++ " parse") (parseProgram source)

-- | assert that the elaborator rejects a program with a diagnostic containing the given text.
assertElaboratorRejects :: Context -> (String, Text, Text) -> IO ()
assertElaboratorRejects context (label, source, expected) = do
    statements <- parseStatements label source
    case checkStatements context statements of
        Left diagnostic ->
            assert
                (expected `Text.isInfixOf` renderTypeDiagnostic Nothing Nothing diagnostic)
                (label ++ ": diagnostic does not mention " ++ Text.unpack expected ++ ": " ++ show diagnostic)
        Right _ -> assert False (label ++ ": the elaborator accepted the program")

-- | assert that the elaborator accepts a program and the core gate agrees.
assertAccepted :: Context -> (String, Text) -> IO ()
assertAccepted context (label, source) = do
    updated <- checkSource label context source
    assert (verifyModuleContext [] updated == Right ()) (label ++ ": the core gate rejected the program")

{- | module loading reports local and imported eliminations as readable type
diagnostics, so the user never sees a raw core failure for them.
-}
testModuleRoutes :: IO ()
testModuleRoutes = do
    mapM_ assertReadableRejection ["test/fixtures/PropEliminationWhere.amb", "test/fixtures/PropImportWhere.amb"]

-- | assert that loading a fixture fails in the type checker with the elimination diagnostic.
assertReadableRejection :: FilePath -> IO ()
assertReadableRejection path = do
    result <- Module.loadModule path
    case result of
        Left (Module.ModuleTypeError _ diagnostic) ->
            assert
                ("cannot eliminate proposition 'Choice'" `Text.isInfixOf` renderTypeDiagnostic Nothing Nothing diagnostic)
                (path ++ ": the diagnostic does not name the proposition: " ++ show diagnostic)
        other -> assert False (path ++ ": expected a type diagnostic, got " ++ show other)
