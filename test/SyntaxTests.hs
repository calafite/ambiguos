{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-29
-- modified: 2026-12-26

module SyntaxTests (
    testSyntax,
    testParser
  ) where

import AST (Associativity (..), CaseBranch (..), Clause (..), Expression (..), Fixity (..), Guard (..), GuardedRhs (..), Identifier (..), ImportSpec (..), Literal (..), Pattern (..), PrimOp (..), PrimType (..), Statement (..), UniverseLevel (..), Visibility (..), recordUpdateBinder, typeLevelAt)
import Automata.DFA (compileNFAToDFA, matchPrefixDFA)
import Automata.NFA (compileRegexToNFA)
import Automata.Types (Regex (Star), matchAny)
import Control.Monad (void)
import Data.List (isSuffixOf)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import Evaluation (Value (..), areDefinitionallyEqual, emptyEnvironment, evaluate)
import Lexer (LexError (..), PosToken (..), SourcePos (..), Token (..), TokenOrigin (..), tokenize, tokenizeWithEnd)
import Layout (insertLayout)
import qualified Module
import Parser (ParseError (..), defaultFixityEnv, parseExpression, parseProgram, parseProgramWith, renderParseError)
import Pretty (PrettyConfig (..), defaultPrettyConfig, formatProgram, prettyExpression, prettyExpressionWith, prettyProgramWith)
import Repl.Completion (completionCandidates, isFilenameCompletion)
import Repl.Load (renderModuleError)
import Repl.State (emptyReplState)
import System.Directory (listDirectory)
import System.Exit (exitFailure)
import Substitution (alphaEquivalent)
import Support (assert, floatLiteral, orFail, parseOrDie, stripExpressionLocations, stripStatementLocations, unwrap)

-- | check lexing, parsing, printing and formatting of the surface syntax.
testSyntax :: IO ()
testSyntax = do
    propExpr <- parseOrDie "Prop"
    assert (stripExpressionLocations propExpr == Universe PropLevel) "Prop parses as a proposition sort"
    assert (prettyExpression propExpr == "Prop") "Prop pretty-prints as its surface keyword"
    assert (prettyExpression (Universe TypeLevel) == "Type") "the lowest type universe prints with no numeral"
    assert (prettyExpression (Universe (typeLevelAt 1)) == "Type 1") "the next type universe prints with the numeral one"
    formattedProp <- orFail "Prop formatter round trip" (parseProgram "identity :: Prop -> Prop\nidentity x = x")
    assert (formatProgram defaultFixityEnv formattedProp == "identity :: Prop -> Prop\nidentity x = x") "Prop survives formatter round trips"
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
    aliases <- orFail "alias parse"
        (parseProgram "type String = [Char]")
    assert (length aliases == 1) "type synonym syntax parses"
    conditional <- parseOrDie "if True then 1 else 2"
    case unwrap conditional of
        Case _ _ branches -> assert (length branches == 2) "if desugars to two branches"
        _ -> assert False "if desugars to Case"
    program <- orFail "program parse"
        (parseProgram "data Bool = False | True\n\nidentity :: a -> a\nidentity x = x")
    assert (length program == 2) "ordinary data and function declarations parse"
    let pat = PatAs (Identifier "xs") (PatCon (Identifier ":") [PatVar (Identifier "x"), PatWild])
    assert (pat == PatAs (Identifier "xs") (PatCon (Identifier ":") [PatVar (Identifier "x"), PatWild])) "pattern AST supports as/cons"
    clean <- readFile "chuddy.amb"
    void (orFail "clean chuddy syntax parses" (parseProgram (Text.pack clean)))
    prelude <- readFile "prelude.amb"
    void (orFail "identity parses" (parseProgram "identity :: a -> a\nidentity x = x"))
    void (orFail "prelude parses" (parseProgram (Text.pack prelude)))
    importThenOperator <- orFail "operator definition after import parses"
        (parseProgram "import prelude\n(~~) :: Nat -> Nat -> Nat\n(~~) _ y = y")
    case importThenOperator of
        ImportStmt False [Identifier "prelude"] Nothing Nothing : _ ->
            assert (length importThenOperator == 2) "import does not absorb a column-1 operator definition"
        _ -> assert False "import does not absorb a column-1 operator definition"
    fixityThenOperator <- orFail "operator definition after fixity parses"
        (parseProgram "infixr 2 ~~\n(~~) :: Nat -> Nat -> Nat\n(~~) _ y = y")
    case fixityThenOperator of
        FixityDeclaration AssocRight 2 [Identifier "~~"] : _ ->
            assert (length fixityThenOperator == 2) "fixity declaration does not absorb a column-1 operator definition"
        _ -> assert False "fixity declaration does not absorb a column-1 operator definition"
    continuedImport <- orFail "indented import list continues the import"
        (parseProgram "import prelude\n    (map filter)")
    assert
        (continuedImport == [ImportStmt False [Identifier "prelude"] (Just (ImportSelective [Identifier "map", Identifier "filter"])) Nothing])
        "an indented import list continues the import statement"
    let importOf source = case parseProgram source of
            Right [ImportStmt False [Identifier "M"] spec Nothing] -> Right spec
            Right other -> Left ("unexpected statements " ++ show other)
            Left err -> Left (show err)
        selective names = Right (Just (ImportSelective (map Identifier names)))
        hidingSpec names = Right (Just (ImportHiding (map Identifier names)))
        importCase source expected label =
            let actual = importOf source
             in assert (actual == expected) (label ++ ", got " ++ show actual)
        rejectsImport source label = case parseProgram source of
            Left (ExpectedToken _ _ _) -> pure ()
            other -> assert False (label ++ ", got " ++ show other)
    importCase "import M (a, b, c)" (selective ["a", "b", "c"]) "comma-separated import list parses"
    importCase "import M (a, b,)" (selective ["a", "b"]) "import list accepts a trailing comma"
    importCase "import M ((<+>), map)" (selective ["<+>", "map"]) "comma import list accepts parenthesised operators"
    importCase "import M hiding (a, b)" (hidingSpec ["a", "b"]) "comma-separated hiding list parses"
    importCase "import M (a b)" (selective ["a", "b"]) "space-separated import list still parses"
    importCase "import M ((<+>) map)" (selective ["<+>", "map"]) "space-separated import list accepts parenthesised operators"
    importCase "import M ()" (selective []) "empty import list imports nothing"
    importCase "import M hiding ()" (hidingSpec []) "empty hiding list hides nothing"
    importCase "import M (a)" (selective ["a"]) "single-name import list parses"
    importCase "import M\n    ( a\n    , b\n    )" (selective ["a", "b"]) "indented multi-line comma import list parses"
    case parseProgram "import M (a,\n    b)\nb :: Int\nb = 1" of
        Right (ImportStmt False [Identifier "M"] (Just (ImportSelective [Identifier "a", Identifier "b"])) Nothing : rest) ->
            assert (length rest == 1) "statements after a multi-line import list stay separate"
        other -> assert False ("statements after a multi-line import list stay separate, got " ++ show other)
    rejectsImport "import M (a,, b)" "doubled comma in an import list is rejected"
    rejectsImport "import M (a b, c)" "mixing spaces and commas in an import list is rejected"
    rejectsImport "import M (a, b c)" "mixing commas and spaces in an import list is rejected"
    rejectsImport "import M (,)" "a lone comma import list is rejected"
    rejectsImport "import M (, a)" "a leading comma in an import list is rejected"
    rejectsImport "import M (a,\nb)" "a column-1 token inside an import list is rejected"
    case parseProgram "import M (a b, c)" of
        Left (ExpectedToken description TokenComma _) ->
            assert ("comma" `Text.isInfixOf` description) ("mixed-form error mentions commas, got " ++ show description)
        other -> assert False ("mixed-form import list reports the comma, got " ++ show other)
    assert
        (fmap (prettyProgramWith defaultPrettyConfig) (parseProgram "import M (a b)\nimport M hiding ((<+>) c)")
            == Right "import M (a, b)\n\nimport M hiding ((<+>), c)")
        "formatter prints import lists in comma form"
    case parseProgram "infix 3 qed" of
        Left (ExpectedToken "an operator" (TokenIdentifier (Identifier "qed")) _) -> pure ()
        other -> assert False ("fixity declaration without an operator reports a missing operator, got " ++ show other)
    case parseProgram "infix qed" of
        Left (ExpectedToken "a precedence" (TokenIdentifier (Identifier "qed")) _) -> pure ()
        other -> assert False ("fixity declaration without a precedence reports a missing precedence, got " ++ show other)
    testSyntaxErrorLocations
    testLayoutErrorMessages
    testValidSyntaxSweep
    testRecordSyntax
    testOperatorSections
    testOperatorConstructors
    testMaximalMunch
    testProjectionSyntax
    testFormatterKeepsImplicits
    testFormatterRoundTrip
    testConsFixity
    testNegation
    testFixityDeclarationLists
    testInfixDefinitions
    testDerivingSyntax
    testClausePatternGuards
    testConstructorArguments
    testCaseBranchWhere
    testUntypedImplicitBinders

-- | parse an expression and compare it, without locations, to a wanted tree.
expressionParsesAs :: Text.Text -> Expression -> IO ()
expressionParsesAs source wanted = case parseExpression source of
    Right parsed ->
        assert (stripExpressionLocations parsed == wanted)
            (Text.unpack source ++ " parses as " ++ show wanted ++ ", got " ++ show (stripExpressionLocations parsed))
    Left err -> assert False (Text.unpack source ++ " should parse: " ++ show err)

-- | format a program with the default fixities and compare the text.
formatsAs :: Text.Text -> Text.Text -> IO ()
formatsAs source wanted = do
    statements <- orFail ("parse " ++ Text.unpack source) (parseProgram source)
    let formatted = formatProgram defaultFixityEnv statements
    assert (formatted == wanted) (Text.unpack source ++ " formats as " ++ Text.unpack wanted ++ ", got " ++ Text.unpack formatted)

-- | a lambda binds implicit @\\{a}@ and instance @\\{{d}}@ parameters
-- without a type, which is inferred like that of an untyped explicit one.
testUntypedImplicitBinders :: IO ()
testUntypedImplicitBinders = do
    let var = Variable . Identifier
        lam visibility name = Lambda visibility (Identifier name) Nothing
    expressionParsesAs "\\{a} -> x" (lam Implicit "a" (var "x"))
    expressionParsesAs "\\{a b} x -> x" (lam Implicit "a" (lam Implicit "b" (lam Explicit "x" (var "x"))))
    expressionParsesAs "\\{{d}} -> x" (lam Instance "d" (var "x"))
    expressionParsesAs "\\{{d e}} {a} -> x" (lam Instance "d" (lam Instance "e" (lam Implicit "a" (var "x"))))
    expressionParsesAs "Type 0" (Universe TypeLevel)
    expressionParsesAs "Type 1" (Universe (typeLevelAt 1))
    expressionParsesAs "\\{a :: Type} -> x" (Lambda Implicit (Identifier "a") (Just (Universe TypeLevel)) (var "x"))
    expressionParsesAs "\\{_} -> x" (lam Implicit "_" (var "x"))
    assert (prettyExpression (lam Implicit "a" (var "x")) == "\\{a} -> x") "an untyped implicit binder prints without a type"
    assert (prettyExpression (lam Instance "d" (var "x")) == "\\{{d}} -> x") "an untyped instance binder prints without a type"
    case parseExpression "\\{} -> x" of
        Left _ -> pure ()
        Right parsed -> assert False ("an empty implicit binder is rejected, parsed " ++ show parsed)

-- | a case branch may end with a @where@ block, which scopes over the
-- branch's guards and bodies, as in Haskell. a @where@ indented less than
-- the branches still belongs to the enclosing equation.
testCaseBranchWhere :: IO ()
testCaseBranchWhere = do
    let branchWheres expression = case stripExpressionLocations expression of
            Case _ _ branches -> Just [map statementName wheres | CaseBranch _ _ wheres <- branches]
            _ -> Nothing
        statementName statement = case statement of
            FunctionDefinition _ name _ _ -> unIdentifier name
            Definition _ name _ _ -> unIdentifier name
            other -> Text.pack (takeWhile (/= ' ') (show other))
        bodyOf source = case parseProgram source of
            Right [FunctionDefinition _ _ _ [Clause _ _ [GuardedRhs _ body] wheres]] -> Right (body, map statementName wheres)
            Right other -> Left ("unexpected statements " ++ show other)
            Left err -> Left (show err)
        branchesHave source wanted outerWheres = case bodyOf source of
            Right (body, outer) ->
                assert (branchWheres body == Just wanted && outer == outerWheres)
                    (show source ++ " has branch where blocks " ++ show wanted ++ " and equation where block " ++ show outerWheres ++ ", got " ++ show (branchWheres body, outer))
            Left err -> assert False (show source ++ " should parse: " ++ err)
    branchesHave "f x = case x of\n    Just v -> w\n      where w = v\n    Nothing -> 0" [["w"], []] []
    branchesHave "f x = case x of\n    Just v\n        | big -> 2\n        | otherwise -> 1\n      where\n        big = v > 10\n        small = 1\n    Nothing -> 0" [["big", "small"], []] []
    branchesHave "f x = case x of { Just v -> w where { w = v }; Nothing -> 0 }" [["w"], []] []
    branchesHave "f x = case x of A -> y where y = 1" [["y"]] []
    branchesHave "f x = case x of\n    A -> y\n  where y = 1" [[]] ["y"]
    branchesHave "f x = case x of\n    A -> y\n      where y = 1\n  where z = 2" [["y"]] ["z"]
    case parseProgram "f x = case x of\n    A -> y\n      where y =\n    B -> 2" of
        Left _ -> pure ()
        Right parsed -> assert False ("a malformed branch where block is rejected, parsed " ++ show parsed)
    formatsAs "f x = case x of\n    Just v -> w\n      where w = v\n    Nothing -> 0" "f x = case x of { Just v -> w where { w = v }; Nothing -> 0 }"

-- | function clauses take pattern guards, @f x | Just y <- g x = ...@, like
-- case branches, and a guard may be a comma-separated list of conditions and
-- pattern guards, in clauses and case branches alike.
testClausePatternGuards :: IO ()
testClausePatternGuards = do
    let var = Variable . Identifier
        app = Application Explicit
        justY = PatCon (Identifier "Just") [PatVar (Identifier "y")]
        greater left right = app (app (var ">") left) right
        guardsOf source = case parseProgram source of
            Right [FunctionDefinition _ _ _ clauses] -> Right [map stripGuard (guardedRhsGuards rhs) | clause <- clauses, rhs <- clauseRhss clause]
            Right other -> Left ("unexpected statements " ++ show other)
            Left err -> Left (show err)
        stripGuard guard = case guard of
            BoolGuard condition -> BoolGuard (stripExpressionLocations condition)
            PatGuard pattern scrutinee -> PatGuard pattern (stripExpressionLocations scrutinee)
        guards source wanted =
            let actual = guardsOf source
             in assert (actual == Right wanted) (show source ++ " has guards " ++ show wanted ++ ", got " ++ show actual)
    guards "f x | Just y <- g x = y\nf x = 0" [[PatGuard justY (app (var "g") (var "x"))], []]
    guards "f x\n  | Just y <- g x, y > 0 = y\n  | otherwise = 0"
        [[PatGuard justY (app (var "g") (var "x")), BoolGuard (greater (var "y") (Literal (LitInt 0)))], [BoolGuard (var "otherwise")]]
    guards "f xs | y : _ <- xs = y" [[PatGuard (PatCon (Identifier ":") [PatVar (Identifier "y"), PatWild]) (var "xs")]]
    guards "f x | x > 0, x < 9 = x" [[BoolGuard (greater (var "x") (Literal (LitInt 0))), BoolGuard (app (app (var "<") (var "x")) (Literal (LitInt 9)))]]
    guards "f :: Int -> Int\nf x | Just y <- g x = y" [[PatGuard justY (app (var "g") (var "x"))]]
    case parseExpression "case x of { A | Just y <- z, c -> 1; _ -> 0 }" of
        Right parsed -> case stripExpressionLocations parsed of
            Case _ _ (CaseBranch _ [GuardedRhs [PatGuard pattern _, BoolGuard _] _] _ : _) ->
                assert (pattern == justY) ("a case branch takes a list of guards, got " ++ show pattern)
            other -> assert False ("a case branch takes a list of guards, got " ++ show other)
        Left err -> assert False ("case branch with a list of guards parses: " ++ show err)
    case parseProgram "f x | Just y <- = 1" of
        Left _ -> pure ()
        Right parsed -> assert False ("a pattern guard without its expression is rejected, parsed " ++ show parsed)
    formatsAs "f x | Just y <- g x, y > 0 = y" "f x\n    | Just y <- g x, y > 0 = y"

-- | an operator may be defined infix, @a <-> b = ...@, or applied to more
-- arguments, @(a <-> b) c = ...@, as in Haskell. without @=@ or a guard the
-- line stays an expression statement, and a constructor operator (@:@,
-- @:>@) on the left-hand side is a pattern, not a definition.
testInfixDefinitions :: IO ()
testInfixDefinitions = do
    let var = Variable . Identifier
        pvar = PatVar . Identifier
        clausesOf source = case parseProgram source of
            Right [FunctionDefinition _ name _ clauses] -> Right (name, [(clausePats clause, map stripGuardedBody (clauseRhss clause)) | clause <- clauses])
            Right other -> Left ("unexpected statements " ++ show other)
            Left err -> Left (show err)
        stripGuardedBody (GuardedRhs guards body) = (length guards, stripExpressionLocations body)
        defines source wanted =
            let actual = clausesOf source
             in assert (actual == Right wanted) (show source ++ " defines " ++ show wanted ++ ", got " ++ show actual)
        rejects source = case parseProgram source of
            Left _ -> pure ()
            Right parsed -> assert False (show source ++ " should be rejected, parsed as " ++ show parsed)
        kinds source wanted = case parseProgram source of
            Right statements ->
                let actual = map (takeWhile (/= ' ') . show) statements
                 in assert (actual == wanted) (show source ++ " parses into " ++ show wanted ++ ", got " ++ show actual)
            Left err -> assert False (show source ++ " should parse: " ++ show err)
        minus = Application Explicit (Application Explicit (var "-") (var "a")) (var "b")
    defines "a <-> b = a - b" (Identifier "<->", [([pvar "a", pvar "b"], [(0, minus)])])
    defines "(a <-> b) c = a" (Identifier "<->", [([pvar "a", pvar "b", pvar "c"], [(0, var "a")])])
    defines "Just x <+> _ = x" (Identifier "<+>", [([PatCon (Identifier "Just") [pvar "x"], PatWild], [(0, var "x")])])
    defines "(x : xs) +++ ys = x" (Identifier "+++", [([PatCon (Identifier ":") [pvar "x", pvar "xs"], pvar "ys"], [(0, var "x")])])
    defines "[] +++ ys = ys\n(x : xs) +++ ys = x" (Identifier "+++", [([PatCon (Identifier "[]") [], pvar "ys"], [(0, var "ys")]), ([PatCon (Identifier ":") [pvar "x", pvar "xs"], pvar "ys"], [(0, var "x")])])
    defines "x <=> y\n  | x = 1\n  | otherwise = 2" (Identifier "<=>", [([pvar "x", pvar "y"], [(1, Literal (LitInt 1)), (1, Literal (LitInt 2))])])
    defines "a - b = a" (Identifier "-", [([pvar "a", pvar "b"], [(0, var "a")])])
    defines "isMinusOne -1 = True" (Identifier "isMinusOne", [([PatLit (LitInt (-1))], [(0, var "True")])])
    defines "(<->) :: Int -> Int -> Int\na <-> b = a" (Identifier "<->", [([pvar "a", pvar "b"], [(0, var "a")])])
    kinds "a <-> b" ["Evaluation"]
    kinds "a <-> b == c" ["Evaluation"]
    kinds "Just x <+> y" ["Evaluation"]
    kinds "f = g\n  where\n    a <-> b = a" ["FunctionDefinition"]
    kinds "a <-> b = c\n  where\n    c = 1" ["FunctionDefinition"]
    kinds "partial a <-> b = a <-> b" ["FunctionDefinition"]
    case parseProgram "instance Eq T where\n  x == y = True\n  x /= y = False" of
        Right [InstanceDeclaration _ _ _ methods] ->
            assert (map fst methods == map Identifier ["==", "/="] && all ((== [[pvar "x", pvar "y"]]) . map clausePats . snd) methods)
                ("instance methods may be defined infix, got " ++ show methods)
        other -> assert False ("instance with infix methods parses, got " ++ show other)
    mapM_ rejects ["x :> xs = ys", "x : xs = ys", "a <-> = 1", "a <-> b c = 1"]
    formatsAs "a <-> b = a" "a <-> b = a"
    formatsAs "(<->) a b = a" "a <-> b = a"
    formatsAs "(a <-> b) c = a" "(a <-> b) c = a"
    formatsAs "Just x <+> (y : ys) = x" "(Just x) <+> (y : ys) = x"
    formatsAs "(-) a 1 = a" "(-) a 1 = a"
    formatsAs "(<->) a = a" "(<->) a = a"

-- | a fixity declaration lists its operators separated by commas, as in
-- Haskell, or by spaces; one separator throughout, like an import list.
testFixityDeclarationLists :: IO ()
testFixityDeclarationLists = do
    let ops = map Identifier
        declares source wanted = case parseProgram source of
            Right statements ->
                assert (take 1 statements == [wanted]) (show source ++ " declares " ++ show wanted ++ ", got " ++ show statements)
            Left err -> assert False (show source ++ " should parse: " ++ show err)
        rejects source = case parseProgram source of
            Left _ -> pure ()
            Right parsed -> assert False (show source ++ " should be rejected, parsed as " ++ show parsed)
    declares "infixr 5 +++, <:>" (FixityDeclaration AssocRight 5 (ops ["+++", "<:>"]))
    declares "infixl 6 <->, (|>), ***" (FixityDeclaration AssocLeft 6 (ops ["<->", "|>", "***"]))
    declares "infix 4 ===\n    , =/=" (FixityDeclaration AssocNone 4 (ops ["===", "=/="]))
    declares "infixr 5 +++ <:>" (FixityDeclaration AssocRight 5 (ops ["+++", "<:>"]))
    declares "infixr 5 +++" (FixityDeclaration AssocRight 5 (ops ["+++"]))
    mapM_ rejects
        [ "infixr 5 +++, <:> ***"
        , "infixr 5 +++ <:>, ***"
        , "infixr 5 +++,"
        , "infixr 5 , +++"
        , "infixr 5 +++,, <:>"
        , "infixr 5 +++,\n<:> = 1"
        ]
    case parseProgram "infixr 5 +++, <:>\nx = a +++ b <:> c" of
        Right [_, FunctionDefinition _ _ _ [Clause _ [] [GuardedRhs [] body] []]] ->
            assert
                (stripExpressionLocations body == Application Explicit (Application Explicit (Variable (Identifier "+++")) (Variable (Identifier "a"))) (Application Explicit (Application Explicit (Variable (Identifier "<:>")) (Variable (Identifier "b"))) (Variable (Identifier "c"))))
                ("every operator of a comma-separated fixity declaration gets the fixity, got " ++ show body)
        other -> assert False ("comma-separated fixity program parses, got " ++ show other)
    formatsAs "infixr 5 +++ <:>" "infixr 5 +++, <:>"
    formatsAs "infixl 6 (<->)" "infixl 6 <->"

-- | prefix negation has the precedence of binary minus, as in Haskell: it
-- applies to a whole application and to the operators that bind more
-- tightly than @-@, so @-f x@ is @-(f x)@ and @- a * b@ is @-(a * b)@, while
-- @- a + b@ is @(-a) + b@.
testNegation :: IO ()
testNegation = do
    let var = Variable . Identifier
        int = Literal . LitInt
        app = Application Explicit
        neg = app (PrimOp IntNeg)
        infixOp op left right = app (app (var op) left) right
    expressionParsesAs "-f x" (neg (app (var "f") (var "x")))
    expressionParsesAs "- f x y" (neg (app (app (var "f") (var "x")) (var "y")))
    expressionParsesAs "(-x y)" (neg (app (var "x") (var "y")))
    expressionParsesAs "- p.px" (neg (Projection (var "p") (Identifier "px")))
    expressionParsesAs "-1" (neg (int 1))
    expressionParsesAs "-1.5" (app (PrimOp FloatNeg) (Literal (floatLiteral 1.5)))
    expressionParsesAs "(- 1)" (neg (int 1))
    expressionParsesAs "- a * b" (neg (infixOp "*" (var "a") (var "b")))
    expressionParsesAs "- a + b" (infixOp "+" (neg (var "a")) (var "b"))
    expressionParsesAs "- a - b" (infixOp "-" (neg (var "a")) (var "b"))
    expressionParsesAs "-f x == y" (infixOp "==" (neg (app (var "f") (var "x"))) (var "y"))
    expressionParsesAs "a - -b" (infixOp "-" (var "a") (neg (var "b")))
    expressionParsesAs "a == -b" (infixOp "==" (var "a") (neg (var "b")))
    expressionParsesAs "f (-x) y" (app (app (var "f") (neg (var "x"))) (var "y"))
    expressionParsesAs "(-f) x" (app (neg (var "f")) (var "x"))
    expressionParsesAs "- - x" (neg (neg (var "x")))
    expressionParsesAs "-1.5 * x" (app (PrimOp FloatNeg) (infixOp "*" (Literal (floatLiteral 1.5)) (var "x")))
    expressionParsesAs "-f 1.5" (neg (app (var "f") (Literal (floatLiteral 1.5))))
    sectionNegated <- parseOrDie "(-x +)"
    expectedSection <- parseOrDie "\\y -> (-x) + y"
    assert (alphaEquivalent sectionNegated expectedSection) ("(-x +) is a left section of a negation, got " ++ show sectionNegated)
    case parseExpression "(-x *)" of
        Left _ -> pure ()
        Right parsed -> assert False ("(-x *) is rejected, as '*' binds more tightly than negation; parsed " ++ show parsed)
    let printsAs expression wanted =
            assert (prettyExpression expression == wanted) ("prints as " ++ Text.unpack wanted ++ ", got " ++ Text.unpack (prettyExpression expression))
    printsAs (neg (app (var "f") (var "x"))) "-f x"
    printsAs (app (neg (var "f")) (var "x")) "(-f) x"
    printsAs (neg (infixOp "+" (var "a") (var "b"))) "-(a + b)"
    printsAs (neg (infixOp "*" (var "a") (var "b"))) "-a * b"
    printsAs (infixOp "*" (neg (var "a")) (var "b")) "(-a) * b"
    printsAs (infixOp "+" (neg (var "a")) (var "b")) "-a + b"
    printsAs (infixOp "-" (var "a") (neg (var "b"))) "a - -b"
    printsAs (app (var "f") (neg (var "x"))) "f (-x)"
    printsAs (app (PrimOp FloatNeg) (infixOp "*" (Literal (floatLiteral 1.5)) (var "x"))) "-1.5 * x"

-- | @:@ is built-in syntax with Haskell's fixity, @infixr 5@.
testConsFixity :: IO ()
testConsFixity = do
    let var = Variable . Identifier
        int = Literal . LitInt
        infixOp op left right = Application Explicit (Application Explicit (var op) left) right
        cons = infixOp ":"
        nil = var "[]"
    expressionParsesAs "1 : 2 : []" (cons (int 1) (cons (int 2) nil))
    expressionParsesAs "x : y : zs" (cons (var "x") (cons (var "y") (var "zs")))
    expressionParsesAs "x : xs ++ ys" (cons (var "x") (infixOp "++" (var "xs") (var "ys")))
    expressionParsesAs "xs ++ y : ys" (infixOp "++" (var "xs") (cons (var "y") (var "ys")))
    expressionParsesAs "1 + x : xs" (cons (infixOp "+" (int 1) (var "x")) (var "xs"))
    expressionParsesAs "f x : map f xs" (cons (Application Explicit (var "f") (var "x")) (Application Explicit (Application Explicit (var "map") (var "f")) (var "xs")))
    expressionParsesAs "x : xs == ys" (infixOp "==" (cons (var "x") (var "xs")) (var "ys"))
    assert (prettyExpression (cons (var "x") (cons (var "y") (var "zs"))) == "x : y : zs") "a cons chain prints without parentheses"
    assert (prettyExpression (cons (cons (var "x") (var "y")) (var "zs")) == "(x : y) : zs") "a left-nested cons prints parenthesised"
    formatsAs "l = 1 : 2 : []" "l = [1, 2]"
    formatsAs "l = x : y : zs" "l = x : y : zs"
    formatsAs "l = (x : y) : zs" "l = (x : y) : zs"
    case parseProgram "f (x : y : rest) = rest" of
        Right [FunctionDefinition _ _ _ [Clause _ [pattern] _ _]] ->
            assert (pattern == PatCon (Identifier ":") [PatVar (Identifier "x"), PatCon (Identifier ":") [PatVar (Identifier "y"), PatVar (Identifier "rest")]])
                ("a cons pattern chain nests to the right like the expression, got " ++ show pattern)
        other -> assert False ("cons pattern chain parses, got " ++ show other)

-- | a @deriving@ clause after the constructors of a data declaration (simple
-- or GADT-style, on the same or a continuation line) or the fields of a
-- record lists the classes to derive; @deriving@ stays an ordinary name
-- elsewhere.
testDerivingSyntax :: IO ()
testDerivingSyntax = do
    let derivedBy source = case parseProgram source of
            Right [DataDeclaration _ _ _ constructors derived] -> Right (map fst constructors, derived)
            Right [RecordDeclaration _ _ _ _ _ derived] -> Right ([], derived)
            other -> Left (show other)
        ids = map Identifier
        parsesTo source constructors derived =
            assert (derivedBy source == Right (ids constructors, ids derived))
                (Text.unpack source ++ " derives " ++ show derived ++ ", got " ++ show (derivedBy source))
    parsesTo "data C = R | G deriving (Eq, Show)" ["R", "G"] ["Eq", "Show"]
    parsesTo "data C = R | G deriving Eq" ["R", "G"] ["Eq"]
    parsesTo "data C = R | G deriving ()" ["R", "G"] []
    parsesTo "data L a = N | C a (L a)\n  deriving (Eq, Ord)" ["N", "C"] ["Eq", "Ord"]
    parsesTo "data P = Int :* Int deriving (Show)" [":*"] ["Show"]
    parsesTo "data T (a :: Type) :: Type where\n    A :: T a\n    B :: a -> T a\n  deriving (DecEq)" ["A", "B"] ["DecEq"]
    parsesTo "record R :: Type where\n    constructor MkR\n    x :: Int\n  deriving (Eq)" [] ["Eq"]
    parsesTo "data C = R | G" ["R", "G"] []
    case parseProgram "data C = R | G\nderiving = 1" of
        Right [DataDeclaration _ _ _ _ [], FunctionDefinition _ (Identifier "deriving") _ _] -> pure ()
        other -> assert False ("a top-level definition may be named deriving, got " ++ show other)
    case parseProgram "data C = R deriving" of
        Left _ -> pure ()
        Right parsed -> assert False ("a deriving clause needs a class, parsed " ++ show parsed)
    case parseProgram "data C = R deriving (Eq" of
        Left _ -> pure ()
        Right parsed -> assert False ("an unclosed deriving list is an error, parsed " ++ show parsed)

-- | projection binds tighter than application, as with Haskell's
-- @OverloadedRecordDot@, and so does record update: @f p.px@ is
-- @f (p.px)@ and @f r.origin { px = 1 }@ is @f (r.origin { px = 1 })@. a
-- capitalised @R.x@ is one qualified name, a lower-case @r.x@ a projection.
testProjectionSyntax :: IO ()
testProjectionSyntax = do
    let var = Variable . Identifier
        app = Application Explicit
        proj subject field = Projection subject (Identifier field)
        update subject fields =
            Let recordUpdateBinder Nothing subject (RecordLiteral recordUpdateBinder [(Identifier field, value) | (field, value) <- fields])
        parsesAs source wanted = case parseExpression source of
            Right parsed ->
                assert (stripExpressionLocations parsed == wanted)
                    (Text.unpack source ++ " parses as " ++ show wanted ++ ", got " ++ show (stripExpressionLocations parsed))
            Left err -> assert False (Text.unpack source ++ " should parse: " ++ show err)
        one = Literal (LitInt 1)
    parsesAs "f p.px" (app (var "f") (proj (var "p") "px"))
    parsesAs "f p.px q.py" (app (app (var "f") (proj (var "p") "px")) (proj (var "q") "py"))
    parsesAs "a.b.c" (proj (proj (var "a") "b") "c")
    parsesAs "f a.b.c" (app (var "f") (proj (proj (var "a") "b") "c"))
    parsesAs "(f x).px" (proj (app (var "f") (var "x")) "px")
    parsesAs "f (g x).px" (app (var "f") (proj (app (var "g") (var "x")) "px"))
    parsesAs "f R.x r.x" (app (app (var "f") (var "R.x")) (proj (var "r") "x"))
    parsesAs "R.x.y" (proj (var "R.x") "y")
    parsesAs "f . g" (app (app (var ".") (var "f")) (var "g"))
    parsesAs "r.origin { px = 1 }" (update (proj (var "r") "origin") [("px", one)])
    parsesAs "f r.origin { px = 1 }" (app (var "f") (update (proj (var "r") "origin") [("px", one)]))
    parsesAs "f r { px = 1 }.origin" (app (var "f") (proj (update (var "r") [("px", one)]) "origin"))
    parsesAs "f {x.y} z" (Application Implicit (var "f") (proj (var "x") "y") `app` var "z")
    parsesAs "- p.px" (app (PrimOp IntNeg) (proj (var "p") "px"))

-- | the formatter must keep explicitly written implicit and instance
-- arguments: dropping them changes what a program means.
testFormatterKeepsImplicits :: IO ()
testFormatterKeepsImplicits = do
    let source = "kUse = kImp {Nat} Zero\nshown = show {{showNat}} (identity {Nat} Zero)\nlam = \\{a :: Type} (x :: a) -> x"
    statements <- orFail "implicit program parse" (parseProgram source)
    let formatted = formatProgram defaultFixityEnv statements
    assert
        (formatted == "kUse = kImp {Nat} Zero\n\nshown = show {{showNat}} (identity {Nat} Zero)\n\nlam = \\{a :: Type} -> \\(x :: a) -> x")
        ("the formatter keeps explicit implicit and instance arguments, got " ++ Text.unpack formatted)

-- | formatting must not change what a program means: for every repository
-- program and syntax sample, parsing the formatted program gives back the
-- same syntax tree, up to source locations.
testFormatterRoundTrip :: IO ()
testFormatterRoundTrip = do
    -- the built-ins print in the spelling the sources use: @Refl@, not the
    -- @refl@ alias the lexer also accepts.
    formatsAs "r = refl\ns = Refl Nat Zero\nsym Refl = Refl" "r = Refl\n\ns = Refl Nat Zero\n\nsym Refl = Refl"
    formatsAs "j = J p d x y q\nv = abort Void x\ni = Id Nat Zero Zero" "j = J p d x y q\n\nv = abort Void x\n\ni = Id Nat Zero Zero"
    let samples =
            map fst validSyntaxSamples
                ++ [ "kUse = kImp {Nat} Zero\nx = f {{d}} {y} z\ny = (f {a}) {b} c"
                   , "neg = -1\nnegF = -1.5\nnegVar = - x\nnegApp = -f x\nsub = 1 - -2\narg = f (-x) (- 2)\nnegHead = (-f) x\nnegSum = -(a + b)\nnegProd = -a * b\nnegLeft = (-a) * b\nnegCmp = -f x == y\nnegSec = (-x +)\nnegParen = (-x y)\nnegNeg = - -x\nnegFloat = -1.5 * x\nnegFloatSum = -1.5 + x"
                   , "s = \"quote \\\" backslash \\\\ newline \\n tab \\t nul \\0 bell \\x07 \\u00e9\"\nc = '\\''\nd = '\\\\'\ne = '\\n'\nf = 'é'\ng = \"\\x7f\\x1b\""
                   , "t = pair 1 2\nu = Pair Int Bool\nv = (1, 2)\nw = [1, 2]\nl = 1 : 2 : []\nm = x : y : zs\nn = (x : y) : zs\no = x : xs ++ ys\np = (x : xs) ++ ys"
                   , "h = (Foo) { x = 1 }\ni = (M.foo) { x = 1 }\nj = M.Foo { x = 1 }"
                   , "p = f p.px\nq = a.b.c\nr = (f x).px\ns = r.origin { px = 1 }\nt = f r.origin { px = 1 }\nu = (r { px = 1 }).py"
                   , "a = map (+ 1) xs\nb = (2 *)\nc = (- 1)\ne = R.x R.<+> y"
                   , "f x = case x of\n    Zero -> 1\n    Succ n | n > 2 -> 2\n           | otherwise -> 3"
                   , "g = \\x -> x :: Int\nh = (\\x -> x) :: Int -> Int\nk = let y :: Nat = 1 in y"
                   ]
                ++ [ "infixl 6 <->\n(<->) a b = a - b\nx = 1 <-> 2 <-> 3\ndata S a = E | S a ::> a"
                   , "infixr 5 +++, <:>\ninfix 4 ===\nx = a +++ b <:> c === d"
                   , "i = \\{a} x -> x\nj = \\{a b} {{d}} -> x\nk = \\{{d}} {a :: Type} -> d"
                   , "f x = case x of\n    Just v\n        | big -> w\n        | otherwise -> 1\n      where\n        big = v > 10\n        w = g v\n          where\n            g n\n              | n > 2 = n\n              | otherwise = 0\n            h = 1\n        k :: Int\n        k = 2\n    Nothing -> 0\n  where z = 2"
                   , "f x | Just y <- g x, y > 0 = y\n    | y : _ <- h x = y\n    | otherwise = 0\ng x = case x of\n    A | Just y <- z, c -> 1\n      | otherwise -> 2"
                   , "a <-> b = a\n(a <-> b) c = c\nJust x <+> (y : ys) = x\n[] +++ ys = ys\nx <=> y\n  | x = 1\n  | otherwise = 2\n  where\n    p <!> q = p\n(-) a 1 = a\n(<->) a = a\ninstance Eq T where\n    x == y = True"
                   , Text.unlines
                        [ "module A.B"
                        , "import qualified M as N (a, (<+>))"
                        , "infixr 5 +++ <:>"
                        , "data V (n :: Nat) :: Type where"
                        , "    VNil :: V Zero"
                        , "    VCons :: {k :: Nat} -> Int -> V k -> V (Succ k)"
                        , "data D a = A | B a (D a) deriving (Eq, Ord, Show, DecEq)"
                        , "data E = E Int\n  deriving Show"
                        , "record R (a :: Type) :: Type where"
                        , "    constructor MkR"
                        , "    field :: a"
                        , "type Pred a = a -> Bool"
                        , "class Eq a => Ord a where"
                        , "    cmp :: a -> a -> Int"
                        , "    lt :: a -> a -> Bool = \\x y -> cmp x y < 0"
                        , "instance (Eq a, Ord a) => Ord (List a) where"
                        , "    cmp xs ys = 0"
                        , "f :: {{d :: Ord a}} -> (x :: a) -> {n :: Nat} -> Type 1 -> Id Nat n n"
                        , "f x = ?goal"
                        , "g :: (Eq a, Ord a) => a -> a"
                        , "g (-1) = 0"
                        , "g n@(Just (x : xs)) | h x > 0 = y"
                        , "    | otherwise = n"
                        , "  where"
                        , "    h z = z"
                        , "g [a, b] = (a, b)"
                        , "g \"s\" = 'c'"
                        , "partial loop :: Int -> Int"
                        , "loop n = loop n"
                        , "k = case x as y return P y of { Zero -> refl; Succ m -> J abort Void }"
                        , "m = do"
                        , "    x <- getLine"
                        , "    let y = x"
                        , "    putStrLn y"
                        , "i = if a then b else c"
                        , "l = let (p, q) = r in p q"
                        , "o = \\_ -> otherwise"
                        , "u = (f . g) x $ y"
                        , "w = f (g x) {h y} {{i}} (j k).l"
                        ]
                   , "r = Refl\nr2 = Refl Nat Zero\nr3 = refl\nsym :: Id a x y -> Id a y x\nsym Refl = Refl\nsym2 (Refl) = J (\\a b p -> Id Nat b a) (\\x -> Refl) x y q\nv :: Void -> a\nv x = abort a x\ni = Id Nat Zero Zero\nt = (Refl, J, abort, Void, Id)"
                   ]
        sampleFailures = [failure | Just failure <- map (roundTrip defaultFixityEnv) samples]
    programPaths <- do
        fixtures <- listDirectory "test/fixtures"
        pure (["prelude.amb", "wellfounded.amb", "bindings.amb", "chuddy.amb", "filter.amb"] ++ ["test/fixtures/" ++ name | name <- fixtures, ".amb" `isSuffixOf` name])
    fileFailures <- concat <$> mapM fileRoundTrip programPaths
    mapM_ (putStrLn . ("FAIL: " ++)) (sampleFailures ++ fileFailures)
    assert (null (sampleFailures ++ fileFailures)) "formatting preserves the syntax tree of every sample and repository program"
  where
    roundTrip fixities source = case parseProgramWith fixities source of
        Left err -> Just (show source ++ " does not parse: " ++ show err)
        Right statements -> sameAfterFormatting (show source) fixities statements
    fileRoundTrip path = do
        parsed <- Module.parseModuleWithImports path
        pure $ case parsed of
            -- some fixtures are deliberately broken: they have nothing to
            -- preserve.
            Left _ -> []
            Right (fixities, statements) -> [failure | Just failure <- [sameAfterFormatting path fixities statements]]
    sameAfterFormatting label fixities statements =
        let formatted = formatProgram fixities statements
         in case parseProgramWith fixities formatted of
                Left err -> Just (label ++ ": the formatted program does not parse: " ++ show err ++ "\n" ++ Text.unpack formatted)
                Right reparsed ->
                    let original = map stripStatementLocations statements
                        again = map stripStatementLocations reparsed
                        differing = [(before, after) | (before, after) <- zip original again, before /= after]
                     in case differing of
                            _ | length original /= length again ->
                                Just (label ++ ": formatting changes the number of statements:\n" ++ Text.unpack formatted)
                            (before, after) : _ ->
                                Just (label ++ ": formatting changes\n  " ++ show before ++ "\ninto\n  " ++ show after ++ "\nformatted as:\n" ++ Text.unpack formatted)
                            [] -> Nothing

-- | the lexer reads the longest run of operator characters and treats it as a
-- reserved symbol only if all of it is one, as in Haskell.
testMaximalMunch :: IO ()
testMaximalMunch = do
    let lexesAs source wanted =
            case tokenize source of
                Right toks ->
                    assert (map tokenValue toks == wanted)
                        ("lexing " ++ Text.unpack source ++ " gives " ++ show wanted ++ ", got " ++ show (map tokenValue toks))
                Left err -> assert False ("lexing " ++ Text.unpack source ++ " failed: " ++ show err)
        op = TokenOperator . Identifier
        ident = TokenIdentifier . Identifier
    lexesAs "a <-> b" [ident "a", op "<->", ident "b"]
    lexesAs "a->>b" [ident "a", op "->>", ident "b"]
    lexesAs "a ::> b" [ident "a", op "::>", ident "b"]
    lexesAs "a =>> b <-- c" [ident "a", op "=>>", ident "b", op "<--", ident "c"]
    lexesAs "a ||| b |= c" [ident "a", op "|||", ident "b", op "|=", ident "c"]
    lexesAs "a :=: b" [ident "a", op ":=:", ident "b"]
    lexesAs "x->y <- z::T => w = v | u : t"
        [ ident "x", TokenArrow, ident "y", TokenLeftArrow, ident "z", TokenDoubleColon, ident "T"
        , TokenFatArrow, ident "w", TokenEquals, ident "v", TokenPipe, ident "u", TokenColon, ident "t" ]
    lexesAs "a --> b" [ident "a", op "-->", ident "b"]
    lexesAs "a --| b" [ident "a", op "--|", ident "b"]
    lexesAs "a --- comment\nb -- another" [ident "a", ident "b"]
    lexesAs "R.<-> r.x" [op "R.<->", ident "r", TokenDot, ident "x"]

-- | malformed programs must be rejected with an error at the token that is
-- actually wrong, not at a later token left over after the parser backtracked
-- out of the construct (or after it split the construct into extra statements).
-- every probe runs before the battery fails, so one run lists every miss.
testSyntaxErrorLocations :: IO ()
testSyntaxErrorLocations = do
    let probes =
            [ ("import alias that is not a name", "import M as 3", (1, 13), "alias")
            , ("import alias missing before a new statement", "import M as\nx = 1", (2, 1), "alias")
            , ("malformed where block", "f x = y\n  where\n    y = = 2", (3, 9), "Unexpected token '='")
            , ("expression statement in a where block", "f x = y where { y = 1; z w }", (1, 28), "Expected '='")
            , ("guard without a condition", "f x\n  | x = 1\n  | = 2", (3, 5), "Unexpected token '='")
            , ("guard with a broken condition", "f x\n  | x == = 1", (2, 10), "Unexpected token '='")
            , ("empty alternative between data constructors", "data T = A | | B", (1, 14), "Unexpected token '|'")
            , ("data constructor missing its type", "data T :: Type where\n  A :: T\n  B T", (3, 5), "Expected '::'")
            , ("data parameter with a broken kind", "data T (a :: = Type) = A", (1, 14), "Unexpected token '='")
            , ("record field missing its type", "record R :: Type where\n  x :: Int\n  y Int", (3, 5), "Expected '::'")
            , ("class method missing its type", "class C a where\n  m :: a -> a\n  n a", (3, 5), "Expected '::'")
            , ("instance method missing its equals sign", "instance C Int where\n  m x\n  n = 1", (3, 3), "Expected '='")
            , ("function body broken in the middle", "f x = 1 + * 2", (1, 11), "Unexpected token '*'")
            , ("function body left unfinished at the end of its line", "f x = x +\ng = 1", (2, 1), "Unexpected token 'g'")
            , ("type signature left unfinished at the end of its line", "f :: Int ->\nf x = x", (2, 1), "Unexpected token 'f'")
            , ("case branch with the wrong arrow", "f x = case x of\n  A -> 1\n  B => 2", (3, 5), "Expected '->'")
            , ("case branch missing its body", "f x = case x of\n  A -> \n  B -> 2", (3, 3), "'B' at column 3 starts a new item of the indented block")
            , ("case branch missing its arrow before the next branch", "f x = case x of\n  A\n  B -> 2", (3, 3), "Expected '->', but 'B' at column 3 starts a new item")
            , ("let binding missing its value", "f x = let y = in y", (1, 15), "Unexpected end of the indented block before 'in'")
            , ("where binding cut off by a less indented line", "f x = y\n  where\n    y = 1\n    z\ng = 2", (5, 1), "Expected '=', but the indented block ends before 'g'")
            , ("case branch cut off by the end of input", "f x = case x of\n  A ->", (2, 7), "Unexpected end of input")
            , ("where block cut off by the end of input", "f x = y\n  where\n    y", (3, 6), "Expected '=', but reached the end of input")
            , ("right section operand that binds too loosely", "f = (* 1 + 2)", (1, 10), "Expected ')'")
            , ("left section operand that binds too loosely", "f = (1 + 2 *)", (1, 12), "section")
            , ("do bind missing its action", "f x = do\n  y <- = x\n  pure y", (2, 8), "Unexpected token '='")
            , ("lambda without parameters", "f x = \\ -> x", (1, 9), "Unexpected token '->'")
            , ("record update missing a field value", "x = p { px = }", (1, 14), "Unexpected token '}'")
            , ("record update punning a field path", "x = p { corner.px, py = 1 }", (1, 18), "Expected '='")
            , ("record update missing a comma", "x = p { px = 1 py = 2 }", (1, 19), "Expected '}'")
            , ("record update with a trailing comma", "x = p { px = 1, }", (1, 17), "Unexpected token '}'")
            , ("anonymous hole in a fixity declaration", "infixr 5 +++ ???", (1, 14), "Unexpected token '?'")
            , ("named hole in a fixity declaration", "infixr 5 ?op", (1, 10), "found '?op'")
            , ("wildcard in a fixity declaration", "infixr 5 _", (1, 10), "found '_'")
            ]
        check (label, source, (expectedLine, expectedColumn), fragment) = case parseProgram source of
            Right statements ->
                Just (label ++ ": accepted as " ++ show (length statements) ++ " statement(s)")
            Left err ->
                let rendered = renderParseError err
                    location = errorLocation err
                 in if location == Just (expectedLine, expectedColumn) && fragment `Text.isInfixOf` rendered
                        then Nothing
                        else Just (label ++ ": expected " ++ Text.unpack fragment ++ " at " ++ show (expectedLine, expectedColumn) ++ ", got " ++ Text.unpack rendered)
        failures = [failure | Just failure <- map check probes]
    mapM_ (putStrLn . ("FAIL: " ++)) failures
    assert (null failures) "syntax errors are reported where the construct goes wrong"
  where
    errorLocation err = case err of
        ExpectedToken _ _ pos -> Just (posLine pos, posColumn pos)
        UnexpectedToken _ pos -> Just (posLine pos, posColumn pos)
        UnexpectedEndOfInput (Just pos) -> Just (posLine pos, posColumn pos)
        ExpectedAtLayout _ _ _ pos -> Just (posLine pos, posColumn pos)
        UnexpectedLayout _ _ pos -> Just (posLine pos, posColumn pos)
        _ -> Nothing

-- | record literals (headed by a capitalised record name) and punning parse
-- into record literals; a functional update let-binds the updated expression
-- to `record#` and updates that. braces holding a single expression stay
-- implicit arguments.
testRecordSyntax :: IO ()
testRecordSyntax = do
    let name = Identifier
        var = Variable . Identifier
        fieldsOf expr = case unwrap expr of
            RecordLiteral recordName fields -> Just (recordName, [(field, unwrap value) | (field, value) <- fields])
            _ -> Nothing
    punned <- parseOrDie "Point { px, py }"
    assert (fieldsOf punned == Just (name "Point", [(name "px", var "px"), (name "py", var "py")])) "field punning expands to field = field"
    mixed <- parseOrDie "Point { px = 1, py }"
    assert (fieldsOf mixed == Just (name "Point", [(name "px", Literal (LitInt 1)), (name "py", var "py")])) "punned and explicit fields mix"
    let letBound source label = do
            parsed <- parseOrDie source
            case unwrap parsed of
                Let bound Nothing subject body
                    | Just (recordName, fields) <- fieldsOf body -> do
                        assert (recordName == bound && bound == name "record#") label
                        pure (unwrap subject, fields)
                other -> do
                    assert False (label ++ ", got " ++ show other)
                    pure (other, [])
    (updated, updateFields) <- letBound "p { px = 10 }" "an update of a variable let-binds it"
    assert (updated == var "p" && updateFields == [(name "px", Literal (LitInt 10))]) "an update rebuilds the variable with the given fields"
    (_, nestedFields) <- letBound "rect { origin.px = 10 }" "a nested update let-binds the record"
    assert (nestedFields == [(name "origin.px", Literal (LitInt 10))]) "a nested update keeps its field path"
    (projected, _) <- letBound "r.origin { px = 1 }" "an update of a projection let-binds the projection"
    assert (stripSpans projected == Projection (var "r") (name "origin")) "the projection is the updated record"
    (applied, _) <- letBound "(f x) { px = 1 }" "an update of a parenthesised expression let-binds it once"
    assert (stripSpans applied == Application Explicit (var "f") (var "x")) "the parenthesised expression is the updated record"
    implicitType <- parseOrDie "k {Nat}"
    assert (stripSpans implicitType == Application Implicit (var "k") (var "Nat")) "k {Nat} stays an implicit application"
    implicitPath <- parseOrDie "k {r.x}"
    assert (stripSpans implicitPath == Application Implicit (var "k") (Projection (var "r") (name "x"))) "a projection in braces stays an implicit argument"
    let formats source = do
            parsed <- parseOrDie source
            assert (prettyExpression parsed == source) ("formatter prints " ++ Text.unpack source ++ ", got " ++ Text.unpack (prettyExpression parsed))
    mapM_ formats
        [ "Point { px, py = 2 }"
        , "p { px = px }"
        , "rect { origin.px = 10 }"
        , "r.origin { px = 1 }"
        , "(f x) { px = 1 }"
        ]
  where
    stripSpans expr = case expr of
        Located _ inner -> stripSpans inner
        Application visibility function argument -> Application visibility (stripSpans function) (stripSpans argument)
        Projection inner field -> Projection (stripSpans inner) field
        other -> other

-- | errors at a token that layout inserted (a virtual '{', ';' or '}') must
-- describe what the user wrote there instead of the invisible token.
testLayoutErrorMessages :: IO ()
testLayoutErrorMessages = do
    let sources =
            [ "f x = case x of\n  A -> \n  B -> 2"
            , "f x = case x of\n  A\n  B -> 2"
            , "f x = let y = in y"
            , "f x = y\n  where\n    y = 1\n    z\ng = 2"
            , "f x = case x of\n  A ->"
            , "f x = y\n  where\n    y"
            , "main = do\n  x <-\n  pure x"
            ]
        check source = case parseProgram source of
            Right _ -> Just (show source ++ " was accepted")
            Left err ->
                let rendered = renderParseError err
                 in if any (`Text.isInfixOf` rendered) ["';'", "'}'", "'{'"]
                        then Just (show source ++ " blames a layout token: " ++ Text.unpack rendered)
                        else Nothing
        failures = [failure | Just failure <- map check sources]
    mapM_ (putStrLn . ("FAIL: " ++)) failures
    assert (null failures) "syntax errors never mention tokens inserted by layout"
    (tokens, tokensEnd) <- either (const exitFailure) pure (tokenizeWithEnd "f x = case x of\n  A -> y  ")
    case reverse (insertLayout tokensEnd tokens) of
        closing : _ ->
            assert
                (tokenValue closing == TokenRightBrace && tokenPos closing == SourcePos 2 9)
                ("a block closed by the end of input closes after its last token, got " ++ show closing)
        [] -> assert False "layout produced no tokens"
    (explicitTokens, explicitEnd) <- either (const exitFailure) pure (tokenizeWithEnd "f = case x of { A -> 1 }")
    assert (not (any isInserted (insertLayout explicitEnd explicitTokens))) "tokens the user wrote are not marked as inserted"
    assert (any isInserted (insertLayout tokensEnd tokens)) "layout marks the tokens it inserts"
  where
    isInserted token = tokenOrigin token /= Written

-- | operator sections desugar to lambdas over a fresh variable, follow
-- Haskell's precedence rule, and print back as sections.
testOperatorSections :: IO ()
testOperatorSections = do
    let sectionCase source desugared = do
            section <- parseOrDie source
            expected <- parseOrDie desugared
            assert (alphaEquivalent section expected) (Text.unpack source ++ " desugars to " ++ Text.unpack desugared ++ ", got " ++ show section)
        rejected source = case parseExpression source of
            Left _ -> pure ()
            Right parsed -> assert False (Text.unpack source ++ " should be rejected, parsed as " ++ show parsed)
    sectionCase "(+ 1)" "\\y -> y + 1"
    sectionCase "(1 +)" "\\y -> 1 + y"
    sectionCase "(10 -)" "\\y -> 10 - y"
    sectionCase "(R.<+> x)" "\\y -> y R.<+> x"
    sectionCase "(x R.<+>)" "\\y -> x R.<+> y"
    sectionCase "(x ==< p)" "x ==< p"
    sectionCase "(x ==<)" "\\y -> x ==< y"
    sectionCase "(==< p)" "\\y -> y ==< p"
    sectionCase "(: [])" "\\y -> y : []"
    sectionCase "(1 :)" "\\y -> 1 : y"
    sectionCase "(a * b +)" "\\y -> a * b + y"
    sectionCase "(a + b +)" "\\y -> a + b + y"
    sectionCase "(+ a * b)" "\\y -> y + a * b"
    sectionCase "(++ a ++ b)" "\\y -> y ++ (a ++ b)"
    sectionCase "(f x $)" "\\y -> f x $ y"
    sectionCase "(+ f x)" "\\y -> y + f x"
    sectionCase "(+ _section)" "\\y -> y + _section"
    sectionCase "(_section +)" "\\y -> _section + y"
    sectionCase "map (2 *) xs" "map (\\y -> 2 * y) xs"
    sectionCase "(p { px = 1 } +)" "\\y -> p { px = 1 } + y"
    sectionCase "(+ p { px = 1 })" "\\y -> y + p { px = 1 }"
    minusOne <- parseOrDie "(- 1)"
    assert (unwrap minusOne == Application Explicit (PrimOp IntNeg) (Literal (LitInt 1))) "(- 1) stays negation, not a section"
    plus <- parseOrDie "(+)"
    assert (unwrap plus == Variable (Identifier "+")) "(+) stays the prefix operator"
    cons <- parseOrDie "(:)"
    assert (unwrap cons == Variable (Identifier ":")) "(:) is the prefix cons operator"
    mapM_ rejected
        [ "(* 1 + 2)"
        , "(1 + 2 *)"
        , "(a == b ==)"
        , "(== a == b)"
        , "(a ++ b ++)"
        , "(\\x -> x +)"
        , "(x :: Int +)"
        , "(a -> b +)"
        , "(+ 1 *)"
        , "(let x = 1 in x +)"
        , "(if c then a else b +)"
        , "(case x of { A -> a } +)"
        ]
    let printed source expected = do
            parsed <- parseOrDie source
            let text = prettyExpression parsed
            assert (text == expected) (Text.unpack source ++ " prints as " ++ Text.unpack text ++ ", expected " ++ Text.unpack expected)
            reparsed <- parseOrDie text
            assert (alphaEquivalent parsed reparsed) (Text.unpack source ++ " round-trips through the printer")
    printed "(+ 1)" "(+ 1)"
    printed "(1 +)" "(1 +)"
    printed "(10 -)" "(10 -)"
    printed "(a * b +)" "(a * b +)"
    printed "(+ (a + b))" "(+ (a + b))"
    printed "(R.<+> x)" "(R.<+> x)"
    printed "(: [])" "(: [])"
    printed "map (+ 1) xs" "map (+ 1) xs"
    printed "(p { px = 1 } +)" "(p { px = 1 } +)"
    printed "\\y -> y - 1" "\\y -> y - 1"
    formatted <- orFail "section program parse" (parseProgram "f = map (2 *) xs\ng = filter (/= 0) xs")
    let formattedText = prettyProgramWith defaultPrettyConfig formatted
    assert (formattedText == "f = map (2 *) xs\n\ng = filter (/= 0) xs") ("the formatter prints sections as sections, got " ++ Text.unpack formattedText)

-- | constructors named by operators: @(op)@ in simple data declarations and
-- infix @a :> L a@, matched in patterns both ways.
testOperatorConstructors :: IO ()
testOperatorConstructors = do
    opToks <- either (const exitFailure) pure (tokenize "x :> y : z :: T")
    assert
        (map tokenValue opToks
            == [ TokenIdentifier (Identifier "x")
               , TokenOperator (Identifier ":>")
               , TokenIdentifier (Identifier "y")
               , TokenColon
               , TokenIdentifier (Identifier "z")
               , TokenDoubleColon
               , TokenIdentifier (Identifier "T")
               ])
        "operators may start with ':' while ':' and '::' keep their tokens"
    let constructorsOf source = case parseProgram source of
            Right [DataDeclaration _ _ _ constructors _] -> Right [name | (name, _) <- constructors]
            other -> Left (show other)
    assert (constructorsOf "data L a = Nil | (:>) a (L a)" == Right [Identifier "Nil", Identifier ":>"]) "prefix operator constructors parse in simple data declarations"
    assert (constructorsOf "data L a = Nil | a :> L a" == Right [Identifier "Nil", Identifier ":>"]) "infix operator constructors parse in simple data declarations"
    assert (constructorsOf "data P = Int :* Int" == Right [Identifier ":*"]) "infix constructors take applied operand types"
    assert (constructorsOf "data L a :: Type where\n  Nil :: L a\n  (:>) :: a -> L a -> L a" == Right [Identifier "Nil", Identifier ":>"]) "operator constructors parse in GADT-style declarations"
    case (parseProgram "data L a = Nil | (:>) a (L a)", parseProgram "data L a = Nil | a :> L a") of
        (Right prefixForm, Right infixForm) ->
            assert
                (prettyProgramWith defaultPrettyConfig prefixForm == prettyProgramWith defaultPrettyConfig infixForm)
                "infix and prefix constructor declarations agree"
        other -> assert False ("operator constructor declarations parse, got " ++ show other)
    case parseProgram "data L a = Nil | (<>) a (L a)" of
        Left _ -> pure ()
        Right parsed -> assert False ("a constructor operator must start with ':', parsed " ++ show parsed)
    patterns <- orFail "operator constructor patterns parse"
        (parseProgram "f (x :> xs) = x\ng ((:>) x xs) = xs\nh (x :> y :> rest) = rest")
    assert
        (concatMap clausePatterns patterns
            == [ PatCon (Identifier ":>") [PatVar (Identifier "x"), PatVar (Identifier "xs")]
               , PatCon (Identifier ":>") [PatVar (Identifier "x"), PatVar (Identifier "xs")]
               , PatCon (Identifier ":>") [PatVar (Identifier "x"), PatCon (Identifier ":>") [PatVar (Identifier "y"), PatVar (Identifier "rest")]]
               ])
        ("operator constructor patterns parse infix and prefix, got " ++ show (concatMap clausePatterns patterns))
    parsedProgram <- orFail "operator constructor program parse" (parseProgram "data L a = Nil | a :> L a\nf (x :> xs) = x :> xs")
    let text = prettyProgramWith defaultPrettyConfig parsedProgram
    reparsedProgram <- orFail ("reparse " ++ Text.unpack text) (parseProgram text)
    assert (prettyProgramWith defaultPrettyConfig reparsedProgram == text) ("operator constructors round-trip through the formatter: " ++ Text.unpack text)
  where
    clausePatterns statement = case statement of
        FunctionClause clause -> clausePats clause
        FunctionDefinition _ _ _ clauses -> concatMap clausePats clauses
        _ -> []

{- | a constructor among the arguments of a pattern takes no arguments of its own without parentheses, like
in an application of an expression.
-}
testConstructorArguments :: IO ()
testConstructorArguments = mapM_ parsesTo expected
  where
    constructor name = PatCon (Identifier name)
    variable = PatVar . Identifier
    expected =
        [ ("Pair Zero y", constructor "Pair" [constructor "Zero" [], variable "y"])
        , ("Pair Zero Zero", constructor "Pair" [constructor "Zero" [], constructor "Zero" []])
        , ("Triple Zero 1 Nothing", constructor "Triple" [constructor "Zero" [], PatLit (LitInt 1), constructor "Nothing" []])
        , ("Pair Refl y", constructor "Pair" [constructor "Refl" [], variable "y"])
        , ("Pair (Succ n) y", constructor "Pair" [constructor "Succ" [variable "n"], variable "y"])
        , ("Pair (Zero) y", constructor "Pair" [constructor "Zero" [], variable "y"])
        , ("Just Succ n", constructor "Just" [constructor "Succ" [], variable "n"])
        , ("(:>) Zero rest", constructor ":>" [constructor "Zero" [], variable "rest"])
        , ("Just Zero :> rest", constructor ":>" [constructor "Just" [constructor "Zero" []], variable "rest"])
        , ("whole@(Pair Zero y)", PatAs (Identifier "whole") (constructor "Pair" [constructor "Zero" [], variable "y"]))
        ]
    parsesTo (source, pattern) = do
        parsed <- parseOrDie ("case x of { " <> source <> " -> 1 }")
        case stripExpressionLocations parsed of
            Case _ _ [CaseBranch actual _ _] -> assert (actual == pattern) ("the pattern " ++ Text.unpack source ++ " is read as " ++ show actual)
            other -> assert False ("the pattern " ++ Text.unpack source ++ " is read as " ++ show other)

-- | valid syntax that leans on the parser's intentional ambiguity (an
-- expression statement that starts like an equation, a constraint in
-- parentheses that starts like an instance parameter, a record field called
-- @constructor@, ...) must keep parsing into the same statements.
testValidSyntaxSweep :: IO ()
testValidSyntaxSweep = do
    let check (source, expectedKinds) = case parseProgram source of
            Right statements
                | map statementKind statements == expectedKinds -> Nothing
                | otherwise -> Just (show source ++ " parsed as " ++ show (map statementKind statements))
            Left err -> Just (show source ++ " was rejected: " ++ Text.unpack (renderParseError err))
        failures = [failure | Just failure <- map check validSyntaxSamples]
    mapM_ (putStrLn . ("FAIL: " ++)) failures
    assert (null failures) "valid syntax still parses into the same statements"
  where
    statementKind = takeWhile (/= ' ') . show

-- | valid programs and the kinds of statements they parse into.
validSyntaxSamples :: [(Text.Text, [String])]
validSyntaxSamples =
    [ ("f x :: Int", ["Evaluation"])
    , ("f (x :: T, y)", ["Evaluation"])
    , ("f (x :: Int)", ["Evaluation"])
    , ("1 +\n2", ["Evaluation"])
    , ("R { x = 1 }\nx {y}", ["Evaluation"])
    , ("a = p { x, y }\nb = p { x = 1, y }\nc = r { a.b = 1 }\nd = (f x) { a = 1 }\ne = r.a { b = 1 }", ["FunctionDefinition", "FunctionDefinition", "FunctionDefinition", "FunctionDefinition", "FunctionDefinition"])
    , ("a = k {Nat}\nb = k {x} {r.y} {{d}} {M.x}", ["FunctionDefinition", "FunctionDefinition"])
    , ("instance (Show a) => Show (List a) where\n  show x = x", ["InstanceDeclaration"])
    , ("record R :: Type where\n  constructor MkR\n  x :: Int\n  y :: Int", ["RecordDeclaration"])
    , ("record R :: Type where\n  constructor :: Int", ["RecordDeclaration"])
    , ("data T (a :: Type) :: Type where\n  A :: T a\n  B :: a -> T a", ["DataDeclaration"])
    , ("data T :: Type where {}", ["DataDeclaration"])
    , ("data L a = Nil | Cons a (L a) | []", ["DataDeclaration"])
    , ("data C = R | G deriving (Eq, Ord, Show, DecEq)\ndata L a = N | C a (L a)\n  deriving Eq", ["DataDeclaration", "DataDeclaration"])
    , ("data T (a :: Type) :: Type where\n    A :: T a\n    B :: a -> T a\n  deriving (Eq, Show)", ["DataDeclaration"])
    , ("record R (a :: Type) :: Type where\n    constructor MkR\n    x :: a\n    y :: Int\n  deriving (Eq, DecEq)", ["RecordDeclaration"])
    , ("class C (f :: Type -> Type) where\n  m :: f a -> f a\n  n :: f a = m", ["ClassDeclaration"])
    , ("class Eq a => Ord a where\n  cmp :: a -> a -> Int\ninstance Eq a, Ord a => Eq (L a) where { (==) = f; (/=) x y = g }", ["ClassDeclaration", "InstanceDeclaration"])
    , ("g = \\(x, y) -> x\nh = \\{{d}} (x :: Int) {a :: Type} -> x", ["FunctionDefinition", "FunctionDefinition"])
    , ("h = \\x y -> case x of\n  A -> y", ["FunctionDefinition"])
    , ("f x = case x of { A -> 1; B | c -> 2; C | Just y <- z -> 3 }", ["FunctionDefinition"])
    , ("f :: Int\n  -> Int\nf x = case x of\n  0 -> 1\n  n\n    | n > 3 -> 2\n    | otherwise -> 3", ["FunctionDefinition"])
    , ("f :: Int -> Int\n  | 0 = 1\n  | n = n", ["FunctionDefinition"])
    , ("f x = y where { y = 1; z = 2 }", ["FunctionDefinition"])
    , ("f x = x\n  where\n", ["FunctionDefinition"])
    , ("f x\n  | x = 1\n  | otherwise = 2\n  where\n    y = 1", ["FunctionDefinition"])
    , ("f x | x = 1\n    | y = 2\nf _ = 3", ["FunctionDefinition"])
    , ("f x :: Int = x\nf (x :: Int) :: Int = x", ["FunctionDefinition", "FunctionDefinition"])
    , ("main = do\n  x <- getLine\n  let y = x\n      z = y\n  (a, b) <- pure (1, 2)\n  putStrLn y", ["FunctionDefinition"])
    , ("f x = if x then do\n    a\n    b\n  else c", ["FunctionDefinition"])
    , ("f x = let { y = 1 } in y\ng = let (a, b) = p in a", ["FunctionDefinition", "FunctionDefinition"])
    , ("import M as N (a, b)\nimport qualified M as N\nimport M as N hiding (c)", ["ImportStmt", "ImportStmt", "ImportStmt"])
    , ("module A.B\nx = (\\y -> y) 1", ["ModuleHeader", "FunctionDefinition"])
    , ("partial f :: Int -> Int\notherwise = True", ["FunctionDefinition", "Definition"])
    , ("type T a = a -> a\ninfixr 5 +++ <+>", ["TypeAlias", "FixityDeclaration"])
    ]

testParser :: IO ()
testParser = do
    let commandCompletions = completionCandidates emptyReplState ":lo" ":lo"
        indentedCommandCompletions = completionCandidates emptyReplState "  :lo" ":lo"
        typeCompletions = completionCandidates emptyReplState ":t" ":t"
        infoCompletions = completionCandidates emptyReplState ":i" ":i"
        regularCompletions = completionCandidates emptyReplState "partial" "partial"
        misplacedCommandCompletions = completionCandidates emptyReplState "term :lo" ":lo"
    assert (":load" `elem` commandCompletions) "command names complete at the beginning of a line"
    assert (":load" `elem` indentedCommandCompletions) "command names complete after leading spaces"
    assert (":type" `elem` typeCompletions && ":t" `elem` typeCompletions) ":type and :t complete"
    assert (":info" `elem` infoCompletions && ":i" `elem` infoCompletions) ":info and :i complete"
    assert (isFilenameCompletion ":load ") "filename completion activates after :load"
    assert (isFilenameCompletion ":a ") "filename completion activates after :a"
    assert (not (isFilenameCompletion ":type ")) "filename completion stays off after :type"
    assert ("partial" `elem` regularCompletions) "language keywords remain available in regular completion"
    assert (":load" `notElem` misplacedCommandCompletions) "command names do not complete away from the beginning of a line"
    identifierTokens <- either (const exitFailure) pure (tokenize "foo_Bar9 -> 42x")
    assert
        (map tokenValue identifierTokens
            == [ TokenIdentifier (Identifier "foo_Bar9")
               , TokenArrow
               , TokenNatural 42
               , TokenIdentifier (Identifier "x")
               ]
        )
        "identifier, arrow, and natural DFAs preserve token boundaries"
    let characterDfa = compileNFAToDFA (compileRegexToNFA (Star (matchAny "abc")))
    assert (matchPrefixDFA characterDfa "abcz" == Just ("abc", "z")) "character-class star matches the longest accepted prefix"
    assert (matchPrefixDFA characterDfa "xyz" == Just ("", "xyz")) "character-class star rejects characters outside its alphabet"
    tokens <- either (const exitFailure) pure (tokenize "refl Refl _ _foo ?foo 1.5e10 1.foo")
    assert (TokenKeywordRefl `elem` map tokenValue tokens) "refl and Refl lex as the reflexivity keyword"
    assert (TokenIdentifier (Identifier "_foo") `elem` map tokenValue tokens) "_foo lexes as an identifier"
    assert (TokenUnderscore `elem` map tokenValue tokens && TokenHole (Just (Identifier "foo")) `elem` map tokenValue tokens) "_ and ?foo remain holes"
    assert (TokenFloat 1.5e10 `elem` map tokenValue tokens) "fractional floats with exponents lex"
    assert (case dropWhile ((/= TokenNatural 1) . tokenValue) tokens of
        PosToken _ (TokenNatural 1) : PosToken _ TokenDot : _ -> True
        _ -> False) "natural numbers preserve dot adjacency"
    reflLower <- parseOrDie "refl"
    assert (unwrap reflLower == Reflexivity) "refl parses as reflexivity"
    reflUpper <- parseOrDie "Refl"
    assert (unwrap reflUpper == Reflexivity) "Refl parses as reflexivity"
    byRunExpr <- parseOrDie "byRun True"
    assert (unwrap byRunExpr == ByRun (Variable (Identifier "True"))) "byRun parses as ByRun"
    let layoutInput = "case True of\n  True -> 1\n  False -> 0"
    (rawLayout, rawLayoutEnd) <- either (const exitFailure) pure (tokenizeWithEnd layoutInput)
    let layoutValues = map tokenValue (insertLayout rawLayoutEnd rawLayout)
        afterOf = dropWhile (/= TokenKeywordOf) layoutValues
    assert (case afterOf of TokenKeywordOf : TokenLeftBrace : TokenSemicolon : _ -> False; TokenKeywordOf : TokenLeftBrace : _ -> True; _ -> False) "layout blocks do not start with a semicolon"
    assert (last layoutValues == TokenRightBrace) "virtual layout blocks close at EOF"
    let doLetLayoutInput = "main = do\n    let x = 1\n    let y = 2\n    do\n        z\n    w"
    (rawDoLetLayout, rawDoLetLayoutEnd) <- either (const exitFailure) pure (tokenizeWithEnd doLetLayoutInput)
    let doLetLayoutValues = map tokenValue (insertLayout rawDoLetLayoutEnd rawDoLetLayout)
    assert
        ( doLetLayoutValues
            == [ TokenIdentifier (Identifier "main")
               , TokenEquals
               , TokenKeywordDo
               , TokenLeftBrace
               , TokenKeywordLet
               , TokenLeftBrace
               , TokenIdentifier (Identifier "x")
               , TokenEquals
               , TokenNatural 1
               , TokenRightBrace
               , TokenSemicolon
               , TokenKeywordLet
               , TokenLeftBrace
               , TokenIdentifier (Identifier "y")
               , TokenEquals
               , TokenNatural 2
               , TokenRightBrace
               , TokenSemicolon
               , TokenKeywordDo
               , TokenLeftBrace
               , TokenIdentifier (Identifier "z")
               , TokenRightBrace
               , TokenSemicolon
               , TokenIdentifier (Identifier "w")
               , TokenRightBrace
               ]
        )
        "layout emits semicolons before aligned let and do statements in do blocks"
    doProgram <- orFail "multi-declaration layout do program parse"
        ( parseProgram
            ( Text.unlines
                [ "helper :: Int -> Int"
                , "helper n = n + 1"
                , "main :: IO Unit"
                , "main = do"
                , "    let x = 1"
                , "    let y = 2"
                , "    putStrLn (showInt (helper (x + y)))"
                ]
            )
        )
    assert (length doProgram == 2) "multi-declaration program with layout do and consecutive lets at EOF parses"
    explicitDoProgram <- orFail "explicit braced do parse"
        (parseProgram "explicitDo = do { let x = 1; let y = 2; pure (x + y) }")
    assert (length explicitDoProgram == 1) "explicit braced do with consecutive lets parses"
    unitPattern <- parseOrDie "case () of { () -> 1 }"
    assert (evaluate emptyEnvironment unitPattern == VLit (LitInt 1)) "unit patterns match Unit"
    let expectedToken = TokenIdentifier (Identifier "_foo")
    assert (expectedToken `elem` map tokenValue tokens) "underscore-prefixed binders remain identifiers"
    program <- orFail "extended parse"
        (parseProgram "f _unused = _unused\nnegative -1 = True\nnegative _ = False\nwhereTest x = x where\n  local = x\nimport X hiding (foo)")
    assert (any isImportHiding program) "import hiding parses"
    assert (any isWhereClause program) "where blocks on equations parse"
    assert (any hasUnusedBinder program) "_unused parses as a function binder"
    constrained <- orFail "constrained instance parse"
        (parseProgram "instance Eq a, Ord a => Eq (List a) where { (==) = primBoolEq }")
    assert (any isInstance constrained) "constrained multi-constraint instances parse"
    superParsed <- orFail "superclass parse"
        (parseProgram "class (C1 a, C2 a) => D1 a where { d1 :: a -> Int }\nclass C1 a, C2 a => D2 a where { d2 :: a -> Int }")
    assert (length superParsed == 2) "parenthesized and comma-separated class superclasses parse"
    multiLine <- orFail "indented continuation parse"
        (parseProgram "multi x =\n  let y = x\n  in y")
    assert (not (null multiLine)) "indented continuation lines parse in definitions"
    tupleLet <- parseOrDie "let (x, (y, z)) = (1, (2, 3)) in x"
    assert (case unwrap tupleLet of Case _ _ _ -> True; _ -> False) "general nested let patterns parse"
    negativePat <- orFail "negative pattern parse"
        (parseProgram "f -1 = True\nf _ = False")
    assert (not (null negativePat)) "negative numeric equation patterns parse"
    let typedLambda = Lambda Explicit (Identifier "x") (Just (PrimType PTInt)) (Variable (Identifier "x"))
        typedText = prettyExpression typedLambda
    assert (typedText == "\\(x :: Int) -> x") "typed lambda pretty printing uses ::"
    typedAgain <- parseOrDie typedText
    assert (alphaEquivalent typedLambda typedAgain) "typed lambda pretty output reparses"
    assert (prettyExpression (PrimOp FloatAdd) == "primFloatAdd") "primitive operation names pretty print correctly"
    assert (prettyExpression (Application Explicit (Variable (Identifier "f")) (Literal (floatLiteral (-1.5)))) == "f (-1.5)") "negative float arguments are parenthesized"
    let customFixities = Map.insert (Identifier "%%") (Fixity AssocRight 8) (prettyFixities defaultPrettyConfig)
        customConfig = defaultPrettyConfig { prettyFixities = customFixities }
        rightNested = Application Explicit (Application Explicit (Variable (Identifier "%%")) (Variable (Identifier "a")))
            (Application Explicit (Application Explicit (Variable (Identifier "%%")) (Variable (Identifier "b"))) (Variable (Identifier "c")))
        caseText = prettyExpressionWith customConfig (Case (Variable (Identifier "x")) Nothing
            [CaseBranch PatWild [GuardedRhs [] rightNested] []])
    assert ("a %% b %% c" `Text.isInfixOf` caseText) "case pretty printing uses the caller's fixities"
    testLexerEdgeCases
    testPrettyRoundTrips
    let roundTripProgram =
            Text.unlines
                [ "infixl 6 ++"
                , "data Box a = Empty | Wrap a"
                , "record Point :: Type where"
                , "    constructor MkPoint"
                , "    px :: Int"
                , "    py :: Int"
                , "class Showable a where"
                , "    showMe :: a -> Int"
                , "class (Showable a, Eq a) => OrdShow a where"
                , "    cmpShow :: a -> a -> Int"
                , "class FunctorLike (f :: Type -> Type) where"
                , "    mapLike :: (a -> b) -> f a -> f b"
                , "instance Showable Int where"
                , "    showMe x = x"
                , "helper :: Int -> Int"
                , "guarded :: Int -> Int"
                , "guarded n"
                , "    | n <= 0 = 0"
                , "    | otherwise = res"
                , "    where"
                , "        res = n + 1"
                , "sym :: Id a x y -> Id a y x"
                , "sym Refl = refl"
                ]
    parsedRoundTrip <- orFail "round-trip program parse" (parseProgram roundTripProgram)
    let formattedRoundTrip = prettyProgramWith defaultPrettyConfig parsedRoundTrip
    reparsedRoundTrip <- orFail "formatted round-trip program reparse" (parseProgram formattedRoundTrip)
    assert (length reparsedRoundTrip == length parsedRoundTrip) "prettyProgramWith round-trips declarations and guarded where clauses"
    mapM_
        ( \path -> do
            src <- readFile path
            stmts <- orFail ("parse " ++ path) (parseProgram (Text.pack src))
            let formatted = prettyProgramWith defaultPrettyConfig stmts
            reparsed <- orFail ("reparse formatted " ++ path) (parseProgram formatted)
            assert (length reparsed == length stmts) ("formatted " ++ path ++ " preserves top-level statement count")
        )
        ["prelude.amb", "wellfounded.amb", "filter.amb", "chuddy.amb", "bindings.amb"]
  where
    testLexerEdgeCases = do
        punctToks <- either (const exitFailure) pure (tokenize "@ \\ :: : => ==> == = <- -> | || ; ( ) [ ] { } ,")
        assert
            (map tokenValue punctToks
                == [ TokenAt
                   , TokenBackslash
                   , TokenDoubleColon
                   , TokenColon
                   , TokenFatArrow
                   , TokenOperator (Identifier "==>")
                   , TokenOperator (Identifier "==")
                   , TokenEquals
                   , TokenLeftArrow
                   , TokenArrow
                   , TokenPipe
                   , TokenOperator (Identifier "||")
                   , TokenSemicolon
                   , TokenLeftParen
                   , TokenRightParen
                   , TokenLeftBracket
                   , TokenRightBracket
                   , TokenLeftBrace
                   , TokenRightBrace
                   , TokenComma
                   ]
            )
            "punctuation, arrows, and multi-char operators lex consistently"
        dotToks <- either (const exitFailure) pure (tokenize "r.field (a).b r..field f . g")
        assert
            (map tokenValue dotToks
                == [ TokenIdentifier (Identifier "r")
                   , TokenDot
                   , TokenIdentifier (Identifier "field")
                   , TokenLeftParen
                   , TokenIdentifier (Identifier "a")
                   , TokenRightParen
                   , TokenDot
                   , TokenIdentifier (Identifier "b")
                   , TokenIdentifier (Identifier "r")
                   , TokenOperator (Identifier "..")
                   , TokenIdentifier (Identifier "field")
                   , TokenIdentifier (Identifier "f")
                   , TokenOperator (Identifier ".")
                   , TokenIdentifier (Identifier "g")
                   ]
            )
            "contextual dot distinguishes projection from composition and .. operator"
        commentToks <- either (const exitFailure) pure (tokenize "a -- line comment\n{- outer {- inner -} outer -} b")
        assert
            (map tokenValue commentToks == [TokenIdentifier (Identifier "a"), TokenIdentifier (Identifier "b")])
            "line and nested block comments are skipped"
        numToks <- either (const exitFailure) pure (tokenize "-1 1.5e-2 1.5e+2 1e10 ? ?foo_1")
        assert
            (map tokenValue numToks
                == [ TokenOperator (Identifier "-")
                   , TokenNatural 1
                   , TokenFloat 1.5e-2
                   , TokenFloat 1.5e+2
                   , TokenFloat 1.0e10
                   , TokenHole Nothing
                   , TokenHole (Just (Identifier "foo_1"))
                   ]
            )
            "signed operators, scientific floats, and holes lex accurately"
        escapeToks <- either (const exitFailure) pure (tokenize "\"a\\n\\x41\\u0042\\\"\" '\\''")
        assert
            (map tokenValue escapeToks == [TokenString "a\nAB\"", TokenChar '\''])
            "string and character escapes decode properly"
        assert
            (case tokenize "#" of Left (UnexpectedCharacter _ '#') -> True; _ -> False)
            "unexpected characters report lexical errors"
        let modErrText = renderModuleError "Main.amb" (Module.ModuleNameConflict "Main.amb" "Conflicting definitions for imported name 'flag'")
        assert ("Main.amb" `Text.isInfixOf` modErrText && "flag" `Text.isInfixOf` modErrText) "ModuleNameConflict renders path and message"
    testPrettyRoundTrips = do
        let roundTripSample source = do
                parsed <- parseOrDie source
                reparsed <- parseOrDie (prettyExpression parsed)
                assert (alphaEquivalent parsed reparsed) ("round-trip failed for: " ++ Text.unpack source)
        mapM_
            roundTripSample
            [ "1 - (2 - 3)"
            , "2 * (3 * 4)"
            , "(if 1 < 2 then 3 else 4) + 1"
            , "f (if 1 < 2 then 3 else 4)"
            , "f (case 1 < 2 of { True -> 3; False -> 4 })"
            , "(a * b) c"
            , "(1 + 2).x"
            , "Point { px, py }"
            , "Point { px = 1, py }"
            , "p { px = 10 }"
            , "p { px, py = 2 }"
            , "rect { origin.px = 10, width = 1 }"
            , "r.origin { px = 1 }"
            , "(f x) { px = 1 }"
            , "f (p { px = 1 }) q { px = 2 }"
            , "(r.origin { px = 1 }).px"
            , "byRun True"
            , "byRun (hasAtLeast (Succ Zero) (nonstandard ()))"
            , "byRun r.field"
            , "f (byRun True)"
            ]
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
