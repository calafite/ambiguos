{-# LANGUAGE OverloadedStrings #-}

module Main (main) where

import AST (UniverseLevel (..), Associativity (..), CaseBranch (..), Clause (..), Expression (..), Fixity (..), Guard (..), GuardedRhs (..), Identifier (..), ImportSpec (..), Literal (..), Pattern (..), PrimOp (..), PrimType (..), Statement (..), Visibility (..))
import Automata.DFA (compileNFAToDFA, exportDFAToJSON)
import Automata.NFA (compileRegexToNFA)
import Automata.Parser (parseRegex)
import qualified Control.Exception as Exception
import Control.Monad (foldM, unless)
import Data.Either (isLeft, isRight)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import Evaluation (Neutral (..), Value (..), areDefinitionallyEqual, emptyEnvironment, evaluate, normalize)
import Lexer (PosToken (..), Token (..), tokenize)
import Layout (insertLayout)
import qualified Module
import Parser (parseExpression, parseProgram)
import Pretty (PrettyConfig (..), defaultPrettyConfig, prettyExpression, prettyExpressionWith)
import System.Exit (exitFailure)
import Substitution (alphaEquivalent, freeVariables, substitute)
import TypeChecker (Context (..), checkStatement, lookupContext, synthesize)
import TypeChecker.Types (UnivConstraint (..))
import TypeChecker.Universe (checkConstraints)

assert :: Bool -> String -> IO ()
assert True _ = pure ()
assert False msg = putStrLn ("FAIL: " ++ msg) >> exitFailure

assertType :: Context -> Text -> String -> IO ()
assertType context name expected =
    case lookupContext (Identifier name) context of
        Left err -> putStrLn ("FAIL: missing binding " ++ Text.unpack name ++ ": " ++ show err) >> exitFailure
        Right inferredType ->
            let actual = Text.unpack (prettyExpression inferredType)
             in assert (actual == expected) ("type of " ++ Text.unpack name ++ " was " ++ actual ++ ", expected " ++ expected)

parseOrDie :: Text -> IO Expression
parseOrDie source = case parseExpression source of
    Right e -> pure e
    Left err -> putStrLn ("FAIL: parse error in " ++ Text.unpack source ++ ": " ++ show err) >> exitFailure

loadOrDie :: FilePath -> IO Context
loadOrDie path = do
    result <- Module.loadModule path
    case result of
        Left err -> putStrLn ("FAIL: module load " ++ path ++ ": " ++ show err) >> exitFailure
        Right context -> pure context

evalOrDie :: Context -> Text -> IO Value
evalOrDie context source = do
    expression <- parseOrDie source
    case synthesize context expression of
        Left err -> putStrLn ("FAIL: type error in " ++ Text.unpack source ++ ": " ++ show err) >> exitFailure
        Right (elaborated, _, _) -> pure (evaluate (contextRuntimeEnv context) elaborated)

defineOrDie :: Context -> Text -> IO Context
defineOrDie context source = do
    statements <- either (\err -> putStrLn ("FAIL: definition parse: " ++ show err) >> exitFailure) pure (parseProgram source)
    foldl define (pure context) statements
  where
    define ioContext statement = do
        current <- ioContext
        case checkStatement current statement of
            Left err -> putStrLn ("FAIL: definition typecheck: " ++ show err) >> exitFailure
            Right (updated, _, goals) -> do
                assert (null goals) ("inference left goals for " ++ Text.unpack source)
                pure updated

main :: IO ()
main = do
    toks <- either (const exitFailure) pure (tokenize "x :: Int; xs@(x : rest)")
    assert (TokenDoubleColon `elem` map tokenValue toks) ":: lexes as a distinct token"
    assert (TokenColon `elem` map tokenValue toks) ": lexes as a distinct token"
    annotated <- parseOrDie "x :: Int"
    assert (prettyExpression annotated == "x :: Int") "annotations use ::"
    consExpr <- parseOrDie "'h' : \"ello\""
    assert (evaluate emptyEnvironment consExpr == VLit (LitString "hello")) "cons fuses into packed Text"
    listExpr <- parseOrDie "['a', 'b', 'c']"
    stringExpr <- parseOrDie "\"abc\""
    assert (areDefinitionallyEqual emptyEnvironment listExpr stringExpr) "character lists equal packed strings"
    aliases <- either (\err -> putStrLn ("FAIL: alias parse: " ++ show err) >> exitFailure) pure
        (parseProgram "type String = [Char]")
    assert (length aliases == 1) "type synonym syntax parses"
    conditional <- parseOrDie "if True then 1 else 2"
    case unwrap conditional of
        Case _ _ branches -> assert (length branches == 2) "if desugars to two branches"
        _ -> assert False "if desugars to Case"
    program <- either (\err -> putStrLn ("FAIL: program parse: " ++ show err) >> exitFailure) pure
        (parseProgram "data Bool = False | True\n\nidentity :: a -> a\nidentity x = x")
    assert (length program == 2) "ordinary data and function declarations parse"
    let pat = PatAs (Identifier "xs") (PatCon (Identifier ":") [PatVar (Identifier "x"), PatWild])
    assert (pat == PatAs (Identifier "xs") (PatCon (Identifier ":") [PatVar (Identifier "x"), PatWild])) "pattern AST supports as/cons"
    clean <- readFile "chuddy.amb"
    case parseProgram (Text.pack clean) of
        Left err -> putStrLn ("FAIL: clean chuddy syntax parses: " ++ show err) >> exitFailure
        Right _ -> pure ()
    prelude <- readFile "prelude.amb"
    case parseProgram "identity :: a -> a\nidentity x = x" of
        Left err -> putStrLn ("FAIL: identity parses: " ++ show err) >> exitFailure
        Right _ -> pure ()
    case parseProgram (Text.pack prelude) of
        Left err -> putStrLn ("FAIL: prelude parses: " ++ show err) >> exitFailure
        Right _ -> pure ()
    preludeContext <- loadOrDie "prelude.amb"
    reversed <- evalOrDie preludeContext "reverse \"hello\""
    assert (reversed == VLit (LitString "olleh")) "prelude reverse evaluates"
    lengthValue <- evalOrDie preludeContext "length \"hello\""
    assert (lengthValue == VLit (LitInt 5)) "prelude length evaluates"
    appended <- evalOrDie preludeContext "append \"foo\" \"bar\""
    assert (appended == VLit (LitString "foobar")) "prelude string append evaluates"
    bindingsContext <- loadOrDie "bindings.amb"
    proof <- evalOrDie bindingsContext "additionZeroRight Zero"
    assert (proof == VRefl (VNeutral (NVar (Identifier "Nat"))) (VCon (Identifier "Zero") [])) "dependent proof evaluates"
    chuddyContext <- loadOrDie "chuddy.amb"
    fibonacciValue <- evalOrDie chuddyContext "fibonacci 8"
    assert (fibonacciValue == VLit (LitInt 21)) "partial fibonacci evaluates"
    lastValue <- evalOrDie chuddyContext "lastElement [1, 2, 3]"
    assert (lastValue == VCon (Identifier "Just") [(Implicit, VPrimType PTInt), (Explicit, VLit (LitInt 3))]) "polymorphic list pattern evaluates"
    inferredContext <- defineOrDie preludeContext "ronaldo x = if x then \"cio\" else \"normal\""
    assert (lookupContext (Identifier "ronaldo") inferredContext == Right (Pi Explicit (Identifier "x") (Variable (Identifier "Bool")) (Application Explicit (Variable (Identifier "List")) (PrimType PTChar)))) "boolean function infers its input type"
    ronaldoTrue <- evalOrDie inferredContext "ronaldo True"
    assert (ronaldoTrue == VLit (LitString "cio")) "inferred boolean function evaluates"
    ronaldoFalse <- evalOrDie inferredContext "ronaldo False"
    assert (ronaldoFalse == VLit (LitString "normal")) "inferred boolean function evaluates on False"
    eqContext <- defineOrDie inferredContext "ronaldoEq x = if x == True then \"cio\" else \"normal\""
    assertType eqContext "ronaldoEq" "(x :: Bool) -> List Char"
    ronaldoEqTrue <- evalOrDie eqContext "ronaldoEq True"
    assert (ronaldoEqTrue == VLit (LitString "cio")) "inferred equality function evaluates"
    inferredContext2 <- defineOrDie eqContext "addOne x = x + 1"
    assertType inferredContext2 "addOne" "(x :: Int) -> Int"
    addOneValue <- evalOrDie inferredContext2 "addOne 41"
    assert (addOneValue == VLit (LitInt 42)) "inferred arithmetic function evaluates"
    invalidExpression <- parseOrDie "True + 1"
    case synthesize preludeContext invalidExpression of
        Left _ -> pure ()
        Right _ -> assert False "invalid arithmetic is rejected"
    floatSum <- evalOrDie preludeContext "1.5 + 1"
    assert (floatSum == VLit (LitFloat 2.5)) "mixed int/float arithmetic coerces to float"
    polymorphicContext <- defineOrDie inferredContext2 "myId x = x\nmyApply f x = f x"
    assertType polymorphicContext "myId" "{a :: Type} -> (x :: a) -> a"
    assertType polymorphicContext "myApply" "{a :: Type} -> {b :: Type} -> (f :: a -> b) -> (x :: a) -> b"
    myIdTrue <- evalOrDie polymorphicContext "myId True"
    myIdInt <- evalOrDie polymorphicContext "myId 42"
    assert (myIdTrue == VCon (Identifier "True") []) "generalized identity accepts Bool"
    assert (myIdInt == VLit (LitInt 42)) "generalized identity accepts Int"
    myApplyValue <- evalOrDie polymorphicContext "myApply not True"
    assert (myApplyValue == VCon (Identifier "False") []) "generalized application evaluates"
    holeProgram <- either (\err -> putStrLn ("FAIL: hole parse: " ++ show err) >> exitFailure) pure
        (parseProgram "foo :: Int -> Int\nfoo x = _")
    case holeProgram of
        [holeStatement] ->
            case checkStatement preludeContext holeStatement of
                Left err -> putStrLn ("FAIL: hole typecheck: " ++ show err) >> exitFailure
                Right (holeContext, _, goals) -> do
                    assert (not (null goals)) "explicit holes report unsolved goals"
                    assert (lookupContext (Identifier "foo") holeContext == Right (Pi Explicit (Identifier "_") (PrimType PTInt) (PrimType PTInt))) "explicit holes keep the declared type"
        _ -> assert False "hole program has a single definition"
    tupleLet <- evalOrDie preludeContext "let (a, b) = (1, 2) in a + b"
    assert (tupleLet == VLit (LitInt 3)) "tuple let binding evaluates"
    tupleLam <- evalOrDie preludeContext "(\\(x, y) -> x + y) (1, 2)"
    assert (tupleLam == VLit (LitInt 3)) "tuple lambda evaluates"
    guarded <- evalOrDie preludeContext "case 1 of { x | x == 1 -> 2 ; _ -> 3 }"
    assert (guarded == VLit (LitInt 2)) "case guard evaluates"
    asPat <- evalOrDie preludeContext "case True of { b@_ -> b ; _ -> False }"
    assert (asPat == VCon (Identifier "True") []) "as-pattern binds the whole scrutinee"
    testEvaluation
    testParser
    testRegressions preludeContext
    putStrLn "ok"

unwrap :: Expression -> Expression
unwrap (Located _ e) = unwrap e
unwrap e = e

testEvaluation :: IO ()
testEvaluation = do
    firstLambda <- parseOrDie "\\a b -> a"
    secondLambda <- parseOrDie "\\a b -> b"
    identityLambda <- parseOrDie "\\x -> x"
    renamedIdentity <- parseOrDie "\\y -> y"
    assert (not (areDefinitionallyEqual emptyEnvironment firstLambda secondLambda)) "closures with distinct bound-variable use are not definitionally equal"
    assert (areDefinitionallyEqual emptyEnvironment identityLambda renamedIdentity) "alpha-equivalent identities are definitionally equal"
    let env = Map.singleton (Identifier "free") (VNeutral (NVar (Identifier "y")))
        quoted = normalize env (Lambda Explicit (Identifier "y") Nothing (Variable (Identifier "free")))
    assert (quoted == Lambda Explicit (Identifier "y1") Nothing (Variable (Identifier "y"))) "quotation freshens a binder that would capture a closure variable"
    let names = map Identifier ["A", "x", "P", "d", "y", "proof"]
        stuckJ = foldl (Application Explicit) J (map Variable names)
    assert (alphaEquivalent (normalize emptyEnvironment stuckJ) stuckJ) "stuck J quotes back to its applications"
    let abortExpr = Application Explicit (Application Explicit Abort (Variable (Identifier "Nat"))) (Variable (Identifier "notVoid"))
    assert (alphaEquivalent (normalize emptyEnvironment abortExpr) abortExpr) "stuck Abort quotes back with its type and argument"
    let caseEnv = Map.singleton (Identifier "captured") (VLit (LitInt 42))
        stuckCase = Case (Variable (Identifier "scrutinee")) Nothing
            [CaseBranch (PatCon (Identifier "Just") [PatVar (Identifier "x")]) [GuardedRhs [] (Variable (Identifier "captured"))] []]
        quotedCase = normalize caseEnv stuckCase
    assert (quotedCase == Case (Variable (Identifier "scrutinee")) Nothing
        [CaseBranch (PatCon (Identifier "Just") [PatVar (Identifier "x")]) [GuardedRhs [] (Literal (LitInt 42))] []]) "stuck cases quote closed-over values"
    let justBranch binder body = CaseBranch (PatCon (Identifier "Just") [PatVar (Identifier binder)]) [GuardedRhs [] body] []
        pairOf l r = Application Explicit (Variable (Identifier l)) (Variable (Identifier r))
        swapEnv = Map.fromList [(Identifier "p", VNeutral (NVar (Identifier "q"))), (Identifier "q", VLit (LitInt 5))]
        swapCase = Case (Variable (Identifier "scrutinee")) Nothing [justBranch "x" (Variable (Identifier "p"))]
    assert (normalize swapEnv swapCase == Case (Variable (Identifier "scrutinee")) Nothing [justBranch "x" (Variable (Identifier "q"))]) "stuck case substitution is simultaneous"
    let captureEnv = Map.singleton (Identifier "outer") (VNeutral (NVar (Identifier "x")))
        binderCase = Case (Variable (Identifier "scrutinee")) Nothing [justBranch "x" (pairOf "outer" "x")]
        expectedCapture = Case (Variable (Identifier "scrutinee")) Nothing [justBranch "x1" (pairOf "x" "x1")]
    assert (alphaEquivalent (normalize captureEnv binderCase) expectedCapture) "stuck case substitution avoids capture by pattern binders"
    emptyString <- parseOrDie "\"\""
    emptyList <- parseOrDie "[]"
    assert (areDefinitionallyEqual emptyEnvironment emptyString emptyList) "empty strings equal empty character lists"
    let apply op args = foldl (\fn (vis, arg) -> Application vis fn arg) (PrimOp op) args
        int n = (Explicit, Literal (LitInt n))
        float n = (Explicit, Literal (LitFloat n))
        stuck op args = case evaluate emptyEnvironment (apply op args) of
            VPrimOp op' _ -> op == op'
            _ -> False
        foldStep = Lambda Explicit (Identifier "i") Nothing
            (Lambda Explicit (Identifier "acc") Nothing
                (apply IntAdd [intVariable "i", intVariable "acc"]))
        intVariable name = (Explicit, Variable (Identifier name))
        natEnvironment = Map.fromList
            [ (Identifier "Succ", VCon (Identifier "Succ") [])
            , (Identifier "Zero", VCon (Identifier "Zero") [])
            ]
        natExpr = Application Explicit (Variable (Identifier "Succ"))
            (Application Explicit (Variable (Identifier "Succ")) (Variable (Identifier "Zero")))
    assert (stuck IntDiv [int 4, int 0]) "division by zero remains stuck"
    assert (stuck IntMod [int 4, int 0]) "modulo by zero remains stuck"
    assert (stuck IntPow [int 2, int (-1)]) "negative integer powers remain stuck"
    assert (stuck IntToChar [int 0x110000]) "out-of-range character conversion remains stuck"
    assert (evaluate emptyEnvironment (apply FloatNeg [float 1.5]) == VLit (LitFloat (-1.5))) "FloatNeg reduces"
    assert (evaluate emptyEnvironment (apply FloatTruncate [float (-1.5)]) == VLit (LitInt (-1))) "FloatTruncate reduces"
    assert (evaluate emptyEnvironment (apply FloatSqrt [float 4]) == VLit (LitFloat 2)) "FloatSqrt reduces"
    assert (evaluate emptyEnvironment (apply FloatSin [float 0]) == VLit (LitFloat 0)) "FloatSin reduces"
    assert (evaluate emptyEnvironment (apply FloatCos [float 0]) == VLit (LitFloat 1)) "FloatCos reduces"
    assert (evaluate emptyEnvironment (apply FloatExp [float 0]) == VLit (LitFloat 1)) "FloatExp reduces"
    assert (evaluate emptyEnvironment (apply FloatLog [float 1]) == VLit (LitFloat 0)) "FloatLog reduces"
    assert (evaluate natEnvironment (Application Explicit (PrimOp NatToInt) natExpr) == VLit (LitInt 2)) "NatToInt reduces"
    assert (evaluate emptyEnvironment (apply IntFold [(Implicit, PrimType PTInt), int 3, int 0, (Explicit, foldStep)]) == VLit (LitInt 3)) "IntFold reduces with its four arguments"
    assert (evaluate emptyEnvironment (apply StringIndex [floatString "abc", int 1]) ==
        VCon (Identifier "Just") [(Implicit, VPrimType PTChar), (Explicit, VLit (LitChar 'b'))]) "StringIndex reduces"
    assert (evaluate emptyEnvironment (apply StringSlice [floatString "abc", int 1]) == VLit (LitString "bc")) "StringSlice reduces"
    assert (alphaEquivalent (Literal (LitFloat (0 / 0))) (Literal (LitFloat (0 / 0)))) "NaN literals are alpha-equivalent"
    assert (alphaEquivalent (PrimType PTInt) (PrimType PTInt) && not (alphaEquivalent (PrimType PTInt) (PrimType PTFloat))) "primitive types compare in alpha-equivalence"
    assert (alphaEquivalent (PrimOp IntAdd) (PrimOp IntAdd) && not (alphaEquivalent (PrimOp IntAdd) (PrimOp IntSub))) "primitive operations compare in alpha-equivalence"
    assert (alphaEquivalent (Projection (Variable (Identifier "r")) (Identifier "x")) (Projection (Variable (Identifier "r")) (Identifier "x"))) "projections compare in alpha-equivalence"
    assert (alphaEquivalent (RecordLiteral (Identifier "R") [(Identifier "x", Literal (LitInt 1))]) (RecordLiteral (Identifier "R") [(Identifier "x", Literal (LitInt 1))])) "record literals compare in alpha-equivalence"
    let branchCase name = Case (Variable (Identifier "target")) Nothing
            [CaseBranch (PatVar (Identifier name)) [GuardedRhs [] (Variable (Identifier name))] []]
        guardCase name = Case (Variable (Identifier "target")) Nothing
            [CaseBranch PatWild [GuardedRhs [PatGuard (PatVar (Identifier name)) (Variable (Identifier "source"))] (Variable (Identifier name))] []]
    assert (alphaEquivalent (branchCase "x") (branchCase "y")) "case branch pattern binders alpha-rename"
    assert (alphaEquivalent (guardCase "x") (guardCase "y")) "pattern guard binders alpha-rename"
    let captureCase = Case (Variable (Identifier "source")) Nothing
            [CaseBranch (PatAs (Identifier "y") (PatVar (Identifier "inside"))) [GuardedRhs [] (Variable (Identifier "source"))] []]
        captureResult = substitute (Identifier "source") (Variable (Identifier "y")) captureCase
    assert (captureResult == Case (Variable (Identifier "y")) Nothing
        [CaseBranch (PatAs (Identifier "y1") (PatVar (Identifier "inside"))) [GuardedRhs [] (Variable (Identifier "y"))] []]) "substitution renames colliding PatAs binders"
    let guardCapture = Case (Variable (Identifier "target")) Nothing
            [CaseBranch PatWild [GuardedRhs [PatGuard (PatVar (Identifier "y")) (Variable (Identifier "source"))] (Variable (Identifier "source"))] []]
    assert (substitute (Identifier "source") (Variable (Identifier "y")) guardCapture ==
        Case (Variable (Identifier "target")) Nothing
            [CaseBranch PatWild [GuardedRhs [PatGuard (PatVar (Identifier "y1")) (Variable (Identifier "y"))] (Variable (Identifier "y"))] []]) "substitution avoids capture by pattern guards"
    let guardedFree = Case (Variable (Identifier "target")) Nothing
            [CaseBranch PatWild [GuardedRhs [PatGuard (PatVar (Identifier "x")) (Variable (Identifier "external"))] (Variable (Identifier "x"))] []]
    assert (freeVariables guardedFree == Set.fromList [Identifier "target", Identifier "external"]) "pattern guards bind only subsequent guards and body"
  where
    floatString value = (Explicit, Literal (LitString value))

testParser :: IO ()
testParser = do
    tokens <- either (const exitFailure) pure (tokenize "refl Refl _ _foo ?foo 1.5e10 1.foo")
    assert (TokenKeywordRefl `elem` map tokenValue tokens) "refl and Refl lex as the reflexivity keyword"
    assert (TokenIdentifier (Identifier "_foo") `elem` map tokenValue tokens) "_foo lexes as an identifier"
    assert (TokenHole Nothing `elem` map tokenValue tokens && TokenHole (Just (Identifier "foo")) `elem` map tokenValue tokens) "_ and ?foo remain holes"
    assert (TokenFloat 1.5e10 `elem` map tokenValue tokens) "fractional floats with exponents lex"
    assert (case dropWhile ((/= TokenNatural 1) . tokenValue) tokens of
        PosToken _ (TokenNatural 1) : PosToken _ TokenDot : _ -> True
        _ -> False) "natural numbers preserve dot adjacency"
    reflLower <- parseOrDie "refl"
    assert (unwrap reflLower == Reflexivity) "refl parses as reflexivity"
    reflUpper <- parseOrDie "Refl"
    assert (unwrap reflUpper == Reflexivity) "Refl parses as reflexivity"
    let layoutInput = "case True of\n  True -> 1\n  False -> 0"
    rawLayout <- either (const exitFailure) pure (tokenize layoutInput)
    let layoutValues = map tokenValue (insertLayout rawLayout)
        afterOf = dropWhile (/= TokenKeywordOf) layoutValues
    assert (case afterOf of TokenKeywordOf : TokenLeftBrace : TokenSemicolon : _ -> False; TokenKeywordOf : TokenLeftBrace : _ -> True; _ -> False) "layout blocks do not start with a semicolon"
    assert (last layoutValues == TokenRightBrace) "virtual layout blocks close at EOF"
    unitPattern <- parseOrDie "case () of { () -> 1 }"
    assert (evaluate emptyEnvironment unitPattern == VLit (LitInt 1)) "unit patterns match Unit"
    let expectedToken = TokenIdentifier (Identifier "_foo")
    assert (expectedToken `elem` map tokenValue tokens) "underscore-prefixed binders remain identifiers"
    program <- either (\err -> putStrLn ("FAIL: extended parse: " ++ show err) >> exitFailure) pure
        (parseProgram "f _unused = _unused\nnegative -1 = True\nnegative _ = False\nwhereTest x = x where\n  local = x\nimport X hiding (foo)")
    assert (any isImportHiding program) "import hiding parses"
    assert (any isWhereClause program) "where blocks on equations parse"
    assert (any hasUnusedBinder program) "_unused parses as a function binder"
    constrained <- either (\err -> putStrLn ("FAIL: constrained instance parse: " ++ show err) >> exitFailure) pure
        (parseProgram "instance Eq a, Ord a => Eq (List a) where { (==) = primBoolEq }")
    assert (any isInstance constrained) "constrained multi-constraint instances parse"
    multiLine <- either (\err -> putStrLn ("FAIL: indented continuation parse: " ++ show err) >> exitFailure) pure
        (parseProgram "multi x =\n  let y = x\n  in y")
    assert (not (null multiLine)) "indented continuation lines parse in definitions"
    tupleLet <- parseOrDie "let (x, (y, z)) = (1, (2, 3)) in x"
    assert (case unwrap tupleLet of Case _ _ _ -> True; _ -> False) "general nested let patterns parse"
    negativePat <- either (\err -> putStrLn ("FAIL: negative pattern parse: " ++ show err) >> exitFailure) pure
        (parseProgram "f -1 = True\nf _ = False")
    assert (not (null negativePat)) "negative numeric equation patterns parse"
    let typedLambda = Lambda Explicit (Identifier "x") (Just (PrimType PTInt)) (Variable (Identifier "x"))
        typedText = prettyExpression typedLambda
    assert (typedText == "\\(x :: Int) -> x") "typed lambda pretty printing uses ::"
    typedAgain <- parseOrDie typedText
    assert (alphaEquivalent typedLambda typedAgain) "typed lambda pretty output reparses"
    assert (prettyExpression (PrimOp FloatAdd) == "primFloatAdd") "primitive operation names pretty print correctly"
    assert (prettyExpression (Application Explicit (Variable (Identifier "f")) (Literal (LitFloat (-1.5)))) == "f (-1.5)") "negative float arguments are parenthesized"
    let customFixities = Map.insert (Identifier "%%") (Fixity AssocRight 8) (prettyFixities defaultPrettyConfig)
        customConfig = defaultPrettyConfig { prettyFixities = customFixities }
        rightNested = Application Explicit (Application Explicit (Variable (Identifier "%%")) (Variable (Identifier "a")))
            (Application Explicit (Application Explicit (Variable (Identifier "%%")) (Variable (Identifier "b"))) (Variable (Identifier "c")))
        caseText = prettyExpressionWith customConfig (Case (Variable (Identifier "x")) Nothing
            [CaseBranch PatWild [GuardedRhs [] rightNested] []])
    assert ("a %% b %% c" `Text.isInfixOf` caseText) "case pretty printing uses the caller's fixities"
  where
    isImportHiding (ImportStmt False [Identifier "X"] (Just (ImportHiding [Identifier "foo"])) Nothing) = True
    isImportHiding _ = False
    isWhereClause (FunctionDefinition _ _ _ clauses) = any (not . null . clauseWhere) clauses
    isWhereClause (FunctionClause clause) = not (null (clauseWhere clause))
    isWhereClause _ = False
    hasUnusedBinder (FunctionDefinition _ _ _ clauses) = any (any (== PatVar (Identifier "_unused")) . clausePats) clauses
    hasUnusedBinder (FunctionClause clause) = PatVar (Identifier "_unused") `elem` clausePats clause
    hasUnusedBinder _ = False
    isInstance (InstanceDeclaration _ _ _ _) = True
    isInstance _ = False

data Probe
    = Evaluates Text Text
    | Total Text
    | Accepts Text
    | Rejects Text
    | RejectsExpression Text

tryDefine :: Context -> Text -> Either String Context
tryDefine context source = case parseProgram source of
    Left err -> Left ("parse error: " ++ show err)
    Right statements -> foldM step context statements
  where
    step current statement = case checkStatement current statement of
        Left err -> Left ("type error: " ++ show err)
        Right (updated, _, _) -> Right updated

tryEval :: Context -> Text -> Either String Value
tryEval context source = case parseExpression source of
    Left err -> Left ("parse error: " ++ show err)
    Right expression -> case synthesize context expression of
        Left err -> Left ("type error: " ++ show err)
        Right (elaborated, _, _) -> Right (evaluate (contextRuntimeEnv context) elaborated)

runProbe :: Context -> Probe -> IO [String]
runProbe context probe = case probe of
    Evaluates source expected -> case (tryEval context source, tryEval context expected) of
        (Right actual, Right wanted)
            | sameRuntimeValue actual wanted -> pure []
            | otherwise -> pure [Text.unpack source ++ " evaluated to " ++ renderValue actual ++ ", expected " ++ renderValue wanted]
        (Left err, _) -> pure [Text.unpack source ++ ": " ++ err]
        (_, Left err) -> pure ["expected value " ++ Text.unpack expected ++ ": " ++ err]
    Total source -> case tryEval context source of
        Left err -> pure [Text.unpack source ++ ": " ++ err]
        Right value -> do
            outcome <- Exception.try (Exception.evaluate (length (show value))) :: IO (Either Exception.SomeException Int)
            pure [Text.unpack source ++ " threw " ++ show err | Left err <- [outcome]]
    Accepts source -> pure [Text.unpack source ++ " should be accepted: " ++ err | Left err <- [tryDefine context source]]
    Rejects source -> pure [Text.unpack source ++ " should be rejected" | Right _ <- [tryDefine context source]]
    RejectsExpression source -> pure [Text.unpack source ++ " should be rejected" | Right _ <- [tryEval context source]]

renderValue :: Value -> String
renderValue value = case value of
    VLit literal -> show literal
    VCon name arguments ->
        show name ++ show [renderValue argument | (Explicit, argument) <- arguments]
    VPrimType primitive -> show primitive
    VNeutral neutral -> show neutral
    VRefl _ _ -> "Refl"
    VLambda {} -> "<function>"
    VPi {} -> "<function type>"
    _ -> "<value>"

sameRuntimeValue :: Value -> Value -> Bool
sameRuntimeValue (VLit left) (VLit right) = left == right
sameRuntimeValue (VCon leftName leftArgs) (VCon rightName rightArgs) =
    leftName == rightName
        && sameRuntimeArgs (filter ((== Explicit) . fst) leftArgs) (filter ((== Explicit) . fst) rightArgs)
  where
    sameRuntimeArgs [] [] = True
    sameRuntimeArgs ((_, left) : ls) ((_, right) : rs) =
        sameRuntimeValue left right && sameRuntimeArgs ls rs
    sameRuntimeArgs _ _ = False
sameRuntimeValue left right = left == right

runGroup :: Context -> String -> Text -> [Probe] -> IO [String]
runGroup context label setup probes = case tryDefine context setup of
    Left err -> pure [label ++ ": setup failed: " ++ err]
    Right extended -> map ((label ++ ": ") ++) . concat <$> mapM (runProbe extended) probes

loadFixture :: FilePath -> IO (Either Module.ModuleError Context)
loadFixture name = Module.loadModule ("test/fixtures/" ++ name)

testRegressions :: Context -> IO ()
testRegressions prelude = do
    groups <- sequence
        [ runGroup prelude "patterns" patternSetup
            [ Evaluates "not False" "True"
            , Evaluates "ifThenElse False 1 2" "2"
            , Evaluates "addition Zero (Succ Zero)" "Succ Zero"
            , Evaluates "isOne (Succ (Succ Zero))" "False"
            , Evaluates "isOne (Succ Zero)" "True"
            , Evaluates "pick True [5] 9" "5"
            , Evaluates "pick True [] 9" "9"
            , Evaluates "pick False [] 9" "0"
            , Evaluates "positive (Just 3)" "3"
            , Evaluates "positive (Just (0 - 3))" "0"
            , Evaluates "positive Nothing" "0"
            , Evaluates "whole (Just 2)" "Just 2"
            , Evaluates "whole (Just (0 - 2))" "(Nothing :: Maybe Int)"
            , Evaluates "isMinusOne (0 - 1)" "True"
            , Evaluates "isMinusOne 1" "False"
            , Evaluates "unitFn ()" "1"
            , Evaluates "firstTwo [1, 2]" "3"
            , Evaluates "firstTwo [1]" "0"
            , Evaluates "greet \"hi\"" "1"
            , Evaluates "greet \"ho\"" "0"
            , Evaluates "whereFn 3" "7"
            , Evaluates "multi 2" "6"
            , Evaluates "describe True" "1"
            , Evaluates "describe False" "0"
            , Evaluates "double (Succ Zero)" "Succ (Succ Zero)"
            ]
        , runGroup prelude "expressions" ""
            [ Evaluates "5 > 3" "True"
            , Evaluates "3 > 5" "False"
            , Evaluates "3 >= 5" "False"
            , Evaluates "5 >= 5" "True"
            , Evaluates "2.5 > 1.5" "True"
            , Evaluates "1.5 > 2.5" "False"
            , Evaluates "1.5 >= 2.5" "False"
            , Evaluates "2.5 >= 2.5" "True"
            , Evaluates "-1.5" "0.0 - 1.5"
            , Evaluates "1.5e10" "15000000000.0"
            , Evaluates "let (x, y, z) = (10, 20, 30) in x + y + z" "60"
            , Evaluates "case Just 3 of { m@(Just x) -> x ; _ -> 0 }" "3"
            , Evaluates "case 5 of { x | x > 10 -> 1 | x > 3 -> 2 ; _ -> 3 }" "2"
            , Evaluates "case 2 of { x | x > 10 -> 1 | x > 3 -> 2 ; _ -> 3 }" "3"
            , Evaluates "case Just 1 of { Just x | Just y <- Just (x + 1) -> y ; _ -> 0 }" "2"
            , Evaluates "(1 :: Float) + 2.5" "3.5"
            , Evaluates "(identity :: Int -> Int) 5" "5"
            , Evaluates "fst ((1, 2) :: (Int, Int))" "1"
            , Evaluates "(==) 1 2" "False"
            , Evaluates "(==) 2 2" "True"
            , Evaluates "and True False" "False"
            , Evaluates "True && True" "True"
            , Evaluates "or False True" "True"
            , Evaluates "False || False" "False"
            , Evaluates "fst (1, 2)" "1"
            , Evaluates "snd (1, 2)" "2"
            , Evaluates "(compare 2 3)" "LT"
            , Evaluates "(compare 2.5 2.5)" "EQ"
            , Evaluates "(compare 'a' 'b')" "LT"
            , Evaluates "(+) 1 2" "3"
            , Evaluates "(+) 1.5 2.5" "4.0"
            , Evaluates "(-) 5 2" "3"
            , Evaluates "(-) 5.0 2.5" "2.5"
            , Evaluates "(*) 3 4" "12"
            , Evaluates "(*) 1.5 2.0" "3.0"
            , Evaluates "(/) 6 2" "3"
            , Evaluates "(/) 5.0 2.0" "2.5"
            , Evaluates "[1, 2] == [1, 2]" "True"
            , Evaluates "Just 2 == Just 2" "True"
            , Evaluates "Nothing == (Nothing :: Maybe Int)" "True"
            , Evaluates "Succ Zero == Succ Zero" "True"
            , Evaluates "Unit == Unit" "True"
            , Evaluates "[1, 2] <> [3]" "([1, 2, 3] :: List Int)"
            , Evaluates "(empty :: List Int)" "[]"
            , Evaluates "(++) [1] [2]" "([1, 2] :: List Int)"
            , Evaluates "\"ab\" ++ \"cd\"" "\"abcd\""
            , Evaluates "[1, 2] ++ [3]" "([1, 2, 3] :: List Int)"
            , Evaluates "primFloatSqrt 4.0" "2.0"
            , Evaluates "primFloatNeg 1.5" "0.0 - 1.5"
            , Evaluates "primFloatTruncate 2.7" "2"
            , Evaluates "primNatToInt (Succ (Succ Zero))" "2"
            , Evaluates "primStringIndex \"abc\" 1" "Just 'b'"
            , Evaluates "primStringIndex \"abc\" 7" "(Nothing :: Maybe Char)"
            , Total "primIntDiv 7 0"
            , Total "primIntMod 7 0"
            , Total "primIntPow 2 (0 - 1)"
            , Total "primIntToChar 1114112"
            , Total "primIntToChar (0 - 1)"
            , RejectsExpression "True + 1"
            , Rejects "absurd :: Id (Int -> Int -> Int) (\\a b -> a) (\\a b -> b)\nabsurd = Refl (Int -> Int -> Int) (\\a b -> a)"
            , Accepts "justSame :: (m :: Maybe Int) -> Id (Maybe Int) m m\njustSame Nothing = Refl (Maybe Int) Nothing\njustSame (Just x) = Refl (Maybe Int) (Just x)"
            , Accepts "symUse :: Id Nat Zero Zero\nsymUse = symmetry (Refl Nat Zero)"
            , Accepts "transUse :: Id Nat Zero Zero\ntransUse = transitivity (Refl Nat Zero) (Refl Nat Zero)"
            , Accepts "congUse :: Id Nat (Succ Zero) (Succ Zero)\ncongUse = congruence Succ (Refl Nat Zero)"
            ]
        , runGroup prelude "aliases and records" recordSetup
            [ Evaluates "fst same" "1"
            , Evaluates "origin.px + origin.py" "3"
            , Evaluates "getX origin" "1"
            , Rejects "typo :: Point\ntypo = Point { px = 1, py = 2, pz = 3 }"
            , Rejects "wrongField :: Int\nwrongField = origin.pz"
            ]
        , runGroup prelude "classes" classSetup
            [ Evaluates "area (Sq 3)" "9"
            , Evaluates "allEq Red Red" "True"
            , Evaluates "allEq Red Green" "False"
            , Evaluates "allEq 1 2" "False"
            , Evaluates "Box 1 == Box 1" "True"
            , Evaluates "Box Red == Box Green" "False"
            , Evaluates "(==) Red Green" "False"
            , Evaluates "unV (V 1 + V 2)" "3"
            , Evaluates "V 1 < V 2" "True"
            , Evaluates "V 3 >= V 4" "False"
            , Evaluates "addOne 41" "42"
            , Evaluates "measure (Marker 3)" "3"
            , Evaluates "twiceMeasure (Marker 3)" "6"
            , Evaluates "both 2 2" "True"
            , RejectsExpression "area (1 :: Int)"
            ]
        , runGroup prelude "checks" ""
            [ Rejects "loop :: Nat -> Nat\nloop x = case x of { y -> loop y }"
            , Rejects "bad :: Nat -> Nat\nbad x = case Succ x of { Succ y -> bad y }"
            , Accepts "fine :: Nat -> Nat\nfine Zero = Zero\nfine (Succ n) = fine n"
            , Accepts "viaAs :: List Int -> Int\nviaAs [] = 0\nviaAs whole@(_ : rest) = viaAs rest"
            , Rejects "type Not a = a -> Void\ndata Bad = MkBad (Not Bad)"
            , Rejects "short :: Int -> Int -> Int\nshort x = x\nshort x y = y"
            , Rejects "tooMany :: Maybe Int -> Int\ntooMany (Just a b) = a\ntooMany Nothing = 0"
            , Rejects "tooManyCase :: Maybe Int -> Int\ntooManyCase m = case m of { Just a b -> a ; Nothing -> 0 }"
            ]
        ]
    filterModule <- Module.loadModule "filter.amb"
    selective <- loadFixture "Selective.amb"
    selectiveBad <- loadFixture "SelectiveBad.amb"
    hiding <- loadFixture "Hiding.amb"
    hidingBad <- loadFixture "HidingBad.amb"
    qualified <- loadFixture "Qualified.amb"
    broken <- loadFixture "Broken.amb"
    badSyntax <- loadFixture "BadSyntax.amb"
    preservedContext <- case tryDefine prelude "kept :: Int\nkept = 7" of
        Left _ -> pure Nothing
        Right ctx -> either (const Nothing) Just <$> Module.loadModuleWithContext ctx "test/fixtures/Selective.amb"
    filterFailures <- case filterModule of
        Left err -> pure ["filter.amb load failed before evaluation: " ++ show err]
        Right ctx -> runGroup ctx "filter" ""
            [ Evaluates "keepEven [1, 2, 3, 4]" "([2, 4] :: List Int)"
            , Evaluates "fst (partition [1, 2, 3, 4])" "([2, 4] :: List Int)"
            , Evaluates "count isEven [1, 2, 3, 4]" "2"
            , Evaluates "takeWhileP (\\x -> x < 4) [1, 2, 3, 4]" "([1, 2, 3] :: List Int)"
            , Evaluates "dropWhileP (\\x -> x < 3) [1, 2, 3, 4]" "([3, 4] :: List Int)"
            ]
    let star = parseRegex "a**"
        quoteJson = fmap (exportDFAToJSON . compileNFAToDFA . compileRegexToNFA) (parseRegex "\"")
        slashJson = fmap (exportDFAToJSON . compileNFAToDFA . compileRegexToNFA) (parseRegex "\\\\")
        direct =
            [ "selective import loads: " ++ show selective | isLeft selective ]
                ++ [ "selective import hides unlisted names" | isRight selectiveBad ]
                ++ [ "hiding import loads: " ++ show hiding | isLeft hiding ]
                ++ [ "hiding import hides listed names" | isRight hidingBad ]
                ++ [ "qualified import with alias loads: " ++ show qualified | isLeft qualified ]
                ++ [ "module type errors keep their diagnostic" | not (isModuleTypeError broken) ]
                ++ [ "syntax errors are reported as ModuleParseError" | not (isModuleParseError badSyntax) ]
                ++ [ "loadModuleWithContext retains existing definitions" | not (maybe False (Map.member (Identifier "kept") . contextTypes) preservedContext) ]
                ++ [ "filter.amb loads: " ++ show filterModule | isLeft filterModule ]
                ++ [ "chained regex stars parse" | isLeft star ]
                ++ [ "trailing alternation is rejected" | isRight (parseRegex "a|") ]
                ++ [ "leading alternation is rejected" | isRight (parseRegex "|a") ]
                ++ [ "JSON export escapes double quotes" | not (either (const False) (Text.isInfixOf "\\\"") quoteJson) ]
                ++ [ "JSON export escapes backslashes" | not (either (const False) (Text.isInfixOf "\\\\") slashJson) ]
                ++ [ "cyclic strict universe constraints are rejected" | isRight (checkConstraints [ULt (UVar 0) (UVar 1), ULt (UVar 1) (UVar 0)]) ]
                ++ [ "cyclic non-strict universe constraints are accepted" | isLeft (checkConstraints [ULeq (UVar 0) (UVar 1), ULeq (UVar 1) (UVar 0)]) ]
                ++ [ "satisfiable universe chains are accepted" | isLeft (checkConstraints [ULt (UFixed 0) (UVar 0), ULt (UVar 0) (UVar 1)]) ]
                ++ [ "universe variables bounded above and below inconsistently are rejected" | isRight (checkConstraints [ULt (UFixed 3) (UVar 0), ULeq (UVar 0) (UFixed 2)]) ]
        failures = concat groups ++ filterFailures ++ direct
    mapM_ (putStrLn . ("FAIL: " ++)) failures
    unless (null failures) $ putStrLn (show (length failures) ++ " regression failures") >> exitFailure
  where
    isModuleTypeError (Left (Module.ModuleTypeError _ _)) = True
    isModuleTypeError _ = False
    isModuleParseError (Left (Module.ModuleParseError _ _)) = True
    isModuleParseError _ = False
    patternSetup = Text.unlines
        [ "isOne :: Nat -> Bool"
        , "isOne (Succ Zero) = True"
        , "isOne _ = False"
        , "pick :: Bool -> List Int -> Int -> Int"
        , "pick _ (x : _) _ = x"
        , "pick True _ z = z"
        , "pick _ _ _ = 0"
        , "positive :: Maybe Int -> Int"
        , "positive (Just x) | x > 0 = x"
        , "positive _ = 0"
        , "whole :: Maybe Int -> Maybe Int"
        , "whole m@(Just x) = if x > 0 then m else Nothing"
        , "whole Nothing = Nothing"
        , "isMinusOne :: Int -> Bool"
        , "isMinusOne -1 = True"
        , "isMinusOne _ = False"
        , "unitFn :: Unit -> Int"
        , "unitFn () = 1"
        , "firstTwo :: List Int -> Int"
        , "firstTwo [a, b] = a + b"
        , "firstTwo _ = 0"
        , "greet :: List Char -> Int"
        , "greet \"hi\" = 1"
        , "greet _ = 0"
        , "whereFn :: Int -> Int"
        , "whereFn x = y + 1 where"
        , "  y = x * 2"
        , "multi :: Int -> Int"
        , "multi x ="
        , "  let y = x + 1"
        , "  in y * 2"
        , "describe :: Bool -> Int"
        , "describe b = case b of"
        , "  True -> 1"
        , "  False -> 0"
        , "double Zero = Zero"
        , "double (Succ n) = Succ (Succ (double n))"
        ]
    recordSetup = Text.unlines
        [ "type PairSame a = Pair a a"
        , "same :: PairSame Int"
        , "same = Pair 1 2"
        , "record Point :: Type where { constructor MkPoint; px :: Int; py :: Int }"
        , "origin :: Point"
        , "origin = Point { px = 1, py = 2 }"
        , "getX :: Point -> Int"
        , "getX (MkPoint a _) = a"
        ]
    classSetup = Text.unlines
        [ "class Shape a where { area :: a -> Int }"
        , "data Sq = Sq Int"
        , "instance Shape Sq where { area = \\s -> case s of { Sq n -> n * n } }"
        , "data Color = Red | Green"
        , "instance Eq Color where { (==) = \\x y -> case x of { Red -> case y of { Red -> True ; Green -> False } ; Green -> case y of { Red -> False ; Green -> True } }; (/=) = \\x y -> False }"
        , "allEq :: Eq a => a -> a -> Bool"
        , "allEq x y = x == y"
        , "data Box a = Box a"
        , "instance Eq a => Eq (Box a) where { (==) = \\x y -> case x of { Box p -> case y of { Box q -> p == q } }; (/=) = \\x y -> False }"
        , "data V = V Int"
        , "unV :: V -> Int"
        , "unV (V n) = n"
        , "instance Add V where { (+) = \\x y -> V (unV x + unV y) }"
        , "instance Ord V where { compare = \\x y -> EQ; (<) = \\x y -> unV x < unV y; (<=) = \\x y -> unV x <= unV y; (>) = \\x y -> unV x > unV y; (>=) = \\x y -> unV x >= unV y }"
        , "addOne x = x + 1"
        , "class Measure a where { measure :: a -> Int; twiceMeasure :: a -> Int }"
        , "data Marker = Marker Int"
        , "instance Measure Marker where { measure = \\m -> case m of { Marker n -> n }; twiceMeasure = \\m -> case m of { Marker n -> n + n } }"
        , "both :: Eq a => Ord a => a -> a -> Bool"
        , "both x y = x == y"
        ]
