{-# LANGUAGE OverloadedStrings #-}

module SyntaxTests (
    testSyntax,
    testParser
  ) where

import AST (Associativity (..), CaseBranch (..), Clause (..), Expression (..), Fixity (..), GuardedRhs (..), Identifier (..), ImportSpec (..), Literal (..), Pattern (..), PrimOp (..), PrimType (..), Statement (..), Visibility (..))
import Automata.DFA (compileNFAToDFA, matchPrefixDFA)
import Automata.NFA (compileRegexToNFA)
import Automata.Types (Regex (Star), matchAny)
import Control.Monad (void)
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import Evaluation (Value (..), areDefinitionallyEqual, emptyEnvironment, evaluate)
import Lexer (LexError (..), PosToken (..), Token (..), tokenize)
import Layout (insertLayout)
import Parser (ParseError (..), parseProgram)
import Pretty (PrettyConfig (..), defaultPrettyConfig, prettyExpression, prettyExpressionWith, prettyProgramWith)
import Repl.Completion (completionCandidates, isFilenameCompletion)
import Repl.State (emptyReplState)
import System.Exit (exitFailure)
import Substitution (alphaEquivalent)
import Support (assert, orFail, parseOrDie, unwrap)

testSyntax :: IO ()
testSyntax = do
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
    let doLetLayoutInput = "main = do\n    let x = 1\n    let y = 2\n    do\n        z\n    w"
    rawDoLetLayout <- either (const exitFailure) pure (tokenize doLetLayoutInput)
    let doLetLayoutValues = map tokenValue (insertLayout rawDoLetLayout)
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
    assert (prettyExpression (Application Explicit (Variable (Identifier "f")) (Literal (LitFloat (-1.5)))) == "f (-1.5)") "negative float arguments are parenthesized"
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
        ["prelude.amb", "filter.amb", "chuddy.amb", "bindings.amb"]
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
