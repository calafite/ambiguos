{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-16
-- modified: 2026-12-26

module Parser.Expr (
    parseIdentifier,
    parseParenOp,
    parseLineExpression,
    expressionParser,
    parseAtomicExpression,
    parseApplication,
    negationOperation,
    parseGuards,
) where

import AST (Associativity (..), CaseBranch (..), Expression (..), Fixity (..), Guard (..), GuardedRhs (..), Identifier (..), Literal (..), Pattern (..), PrimOp (..), PrimType (..), UniverseLevel (..), Visibility (..), recordUpdateBinder, typeLevelAt)
import Control.Applicative (Alternative (..), many, optional)
import Data.Char (isAlpha, isUpper)
import qualified Data.Set as Set
import qualified Data.Text as Text
import FloatLiteral (floatFromNumber)
import Lexer (PosToken (..), SourcePos (..), Token (..))
import {-# SOURCE #-} Parser.Decl (parseOptionalWhere)
import Parser.Monad (
    FixityEnv,
    ParseError (..),
    Parser,
    blockItems,
    committed,
    consumeToken,
    expectToken,
    expected,
    fixityOf,
    optionalSemicolon,
    parseFailure,
    parseIdentifier,
    parseParenOp,
    peekPosToken,
    peekSecondToken,
    peekToken,
    separatedBy,
    unexpectedToken,
    withSpan,
    withTokenPrefix,
 )
import Parser.Normalize (normalizePattern)
import Parser.Pattern (parseCasePattern)
import Substitution (freeVariables, freshIdentifier, patternBindings)

-- | parses comma-separated list elements with the current fixity environment.
parseListElements :: FixityEnv -> Parser [Expression]
parseListElements env = separatedBy (expressionParser env) TokenComma "','"

-- | parses list syntax and lowers the elements to constructor applications.
parseListLiteral :: FixityEnv -> Parser Expression
parseListLiteral env = do
    _ <- consumeToken
    nextToken <- peekToken
    case nextToken of
        Just TokenRightBracket -> do
            _ <- consumeToken
            pure (desugarList [])
        _ -> do
            elems <- parseListElements env
            expectToken TokenRightBracket "']'"
            pure (desugarList elems)

{- | parses an atomic expression and applies its postfix projections or record
syntax before enclosing application parsing.
-}
parseAtomicExpression :: FixityEnv -> Parser Expression
parseAtomicExpression env = parseAtom env >>= postfix
  where
    postfix subject = do
        next <- peekToken
        case next of
            Just TokenDot -> do
                _ <- consumeToken
                field <- parseIdentifier
                postfix (Projection subject field)
            _ -> do
                mFields <- optional (parseRecordFields env)
                case mFields of
                    Nothing -> pure subject
                    Just fields -> postfix (recordSyntax subject fields)

-- | parses one atomic source form or reports the unexpected token.
parseAtom :: FixityEnv -> Parser Expression
parseAtom env = do
    mPt <- peekPosToken
    case mPt of
        Just (PosToken _ TokenKeywordType) -> do
            _ <- consumeToken
            nextTok <- peekToken
            case nextTok of
                Just (TokenNatural n) -> do
                    _ <- consumeToken
                    pure (Universe (typeLevelAt (fromInteger n)))
                _ -> pure (Universe TypeLevel)
        Just (PosToken _ TokenKeywordProp) -> Universe PropLevel <$ consumeToken
        Just (PosToken _ TokenKeywordId) -> Identity <$ consumeToken
        Just (PosToken _ TokenKeywordRefl) -> Reflexivity <$ consumeToken
        Just (PosToken _ TokenKeywordJ) -> J <$ consumeToken
        Just (PosToken _ (TokenQuotient constant)) -> Quotient constant <$ consumeToken
        Just (PosToken _ (TokenAxiom constant)) -> Axiom constant <$ consumeToken
        Just (PosToken _ (TokenAccess constant)) -> Access constant <$ consumeToken
        Just (PosToken _ TokenKeywordVoid) -> VoidType <$ consumeToken
        Just (PosToken _ TokenKeywordAbort) -> Abort <$ consumeToken
        Just (PosToken _ TokenKeywordByRun) -> consumeToken *> (ByRun <$> parseAtomicExpression env)
        Just (PosToken _ TokenKeywordInt) -> PrimType PTInt <$ consumeToken
        Just (PosToken _ TokenKeywordFloat) -> PrimType PTFloat <$ consumeToken
        Just (PosToken _ TokenKeywordChar) -> PrimType PTChar <$ consumeToken
        Just (PosToken _ TokenKeywordString) -> Variable (Identifier "String") <$ consumeToken
        Just (PosToken _ TokenKeywordOtherwise) -> Variable (Identifier "otherwise") <$ consumeToken
        Just (PosToken _ (TokenNatural n)) -> Literal (LitInt n) <$ consumeToken
        Just (PosToken _ (TokenFloat n)) -> Literal (LitFloat (floatFromNumber n)) <$ consumeToken
        Just (PosToken _ (TokenChar c)) -> Literal (LitChar c) <$ consumeToken
        Just (PosToken _ (TokenString s)) -> Literal (LitString s) <$ consumeToken
        Just (PosToken _ (TokenHole mIdent)) -> Hole mIdent <$ consumeToken
        Just (PosToken _ TokenUnderscore) -> Hole Nothing <$ consumeToken
        Just (PosToken _ (TokenIdentifier ident)) -> Variable ident <$ consumeToken
        Just (PosToken _ TokenLeftBracket) -> parseListLiteral env
        Just (PosToken _ TokenLeftParen) -> consumeToken *> parseParenthesised env
        Just pt -> parseFailure (unexpectedToken pt)
        Nothing -> parseFailure (UnexpectedEndOfInput Nothing)

{- | parses unit values, operators, negation, sections, tuples, and grouped
expressions while preserving operator precedence and section meaning.
-}
parseParenthesised :: FixityEnv -> Parser Expression
parseParenthesised env = do
    next <- peekToken
    afterNext <- peekSecondToken
    case next >>= operatorOf of
        Just op
            | op /= Identifier "-" || afterNext == Just TokenRightParen -> do
                _ <- consumeToken
                case afterNext of
                    Just TokenRightParen -> Variable op <$ consumeToken
                    _ -> committed $ do
                        let Fixity assoc precedence = fixityOf env op
                        operand <- parseInfixOperand env (Just op) (rightOperandPrecedence assoc precedence)
                        expectToken
                            TokenRightParen
                            ("')' (the operand of a right section must bind at least as tightly as '" <> unIdentifier op <> "')")
                        pure (rightSection op operand)
        _ -> case next of
            Just TokenRightParen -> Tuple [] <$ consumeToken
            _ -> do
                expr <- expressionParser env
                afterExpr <- peekToken
                afterThat <- peekSecondToken
                case (afterExpr, afterExpr >>= operatorOf, afterThat) of
                    (Just TokenComma, _, _) -> do
                        _ <- consumeToken
                        remaining <- separatedBy (expressionParser env) TokenComma "','"
                        expectToken TokenRightParen "')'"
                        pure (Tuple (expr : remaining))
                    (_, Just op, Just TokenRightParen)
                        | infixOperand next expr -> do
                            _ <- consumeToken
                            _ <- consumeToken
                            pure (leftSection expr op)
                        | otherwise ->
                            committed (expected ("')' (the operand of a left section must be an infix expression; parenthesise it to apply '" <> unIdentifier op <> "' to it)"))
                    _ -> expectToken TokenRightParen "')'" *> pure expr
  where
    -- a lambda, binding form, branch form, or conditional extends as far right,
    -- as do arrows, constraints, and annotations, so they cannot be an operator
    -- operand. keyword forms are known by their first token; other forms are
    -- recognized by the location wrapper added during parsing.
    infixOperand firstToken expr
        | firstToken `elem` map Just [TokenBackslash, TokenKeywordLet, TokenKeywordCase, TokenKeywordIf] = False
        | otherwise = case expr of
            Located _ inner -> case inner of
                Pi{} -> False
                Annotation{} -> False
                _ -> True
            _ -> True

-- | returns the operator named by a token in infix position, if any.
operatorOf :: Token -> Maybe Identifier
operatorOf token = case token of
    TokenOperator op -> Just op
    TokenColon -> Just (Identifier ":")
    _ -> Nothing

{- | the binder of a desugared section, recognized by the pretty-printer when
rendering the lambda as a section.
-}
sectionBinder :: Identifier
sectionBinder = Identifier "_section"

-- | parses a right section as a lambda with the operand on the right.
rightSection :: Identifier -> Expression -> Expression
rightSection op operand =
    let binder = freshIdentifier sectionBinder (Set.insert op (freeVariables operand))
     in Lambda Explicit binder Nothing (infixApplication op (Variable binder) operand)

-- | parses a left section as a lambda with the operand on the left.
leftSection :: Expression -> Identifier -> Expression
leftSection operand op =
    let binder = freshIdentifier sectionBinder (Set.insert op (freeVariables operand))
     in Lambda Explicit binder Nothing (infixApplication op operand (Variable binder))

-- | builds the nested applications for one infix operator use.
infixApplication :: Identifier -> Expression -> Expression -> Expression
infixApplication op left right = Application Explicit (Application Explicit (Variable op) left) right

{- | returns the minimum precedence allowed in a right operand for a given
operator fixity.
-}
rightOperandPrecedence :: Associativity -> Int -> Int
rightOperandPrecedence assoc precedence = case assoc of
    AssocRight -> precedence
    _ -> precedence + 1

-- | parses one explicit, implicit, or instance application argument.
parseAppArgument :: FixityEnv -> Parser (Visibility, Expression)
parseAppArgument env = parseInstanceOverride <|> parseImplicitOverride <|> parseExplicitArg env
  where
    parseInstanceOverride = do
        expectToken TokenLeftBrace "'{{'"
        expectToken TokenLeftBrace "'{{'"
        expr <- expressionParser env
        expectToken TokenRightBrace "'}}'"
        expectToken TokenRightBrace "'}}'"
        pure (Instance, expr)
    parseImplicitOverride = do
        expectToken TokenLeftBrace "'{'"
        expr <- expressionParser env
        expectToken TokenRightBrace "'}'"
        pure (Implicit, expr)
    parseExplicitArg e = do
        expr <- parseAtomicExpression e
        pure (Explicit, expr)

-- | parses prefix negation using the language's ordinary negation operation.
negation :: Expression -> Expression
negation operand = Application Explicit (PrimOp (negationOperation operand)) operand

{- | selects floating negation when the leftmost operand is a float literal,
and integer negation otherwise.
-}
negationOperation :: Expression -> PrimOp
negationOperation operand = case leftmostOperand operand of
    Literal (LitFloat _) -> FloatNeg
    _ -> IntNeg
  where
    leftmostOperand expression = case expression of
        Located _ inner -> leftmostOperand inner
        Application Explicit (Application Explicit (Variable (Identifier op)) left) _
            | Just (initial, _) <- Text.uncons op
            , not (isAlpha initial || initial == '_') ->
                leftmostOperand left
        _ -> expression

-- | returns the fixed precedence assigned to prefix negation.
negationPrecedence :: Int
negationPrecedence = 6

{- | distinguishes record construction from record update by the subject form.
updates bind the subject once before applying the field changes.
-}
recordSyntax :: Expression -> [(Identifier, Expression)] -> Expression
recordSyntax subject fields = case subject of
    Variable name@(Identifier text)
        | Just (initial, _) <- Text.uncons (last (Text.splitOn "." text))
        , isUpper initial ->
            RecordLiteral name fields
    _ -> Let recordUpdateBinder Nothing subject (RecordLiteral recordUpdateBinder fields)

{- | parses record fields after an atomic subject.
commits only when the braces begin record syntax and reports malformed fields.
-}
parseRecordFields :: FixityEnv -> Parser [(Identifier, Expression)]
parseRecordFields env = do
    expectToken TokenLeftBrace "'{'"
    next <- peekToken
    case next of
        Just TokenRightBrace -> [] <$ consumeToken
        _ -> do
            firstPath <- parseFieldPath
            marker <- peekToken
            case marker of
                Just TokenEquals -> committed (fieldsFrom firstPath)
                Just TokenComma -> committed (fieldsFrom firstPath)
                _ -> expected "'=' or ','"
  where
    fieldsFrom firstPath = do
        firstField <- fieldValue firstPath
        remaining <- moreFields
        expectToken TokenRightBrace "'}'"
        pure (firstField : remaining)
    moreFields = do
        next <- peekToken
        case next of
            Just TokenComma -> do
                _ <- consumeToken
                field <- parseFieldPath >>= fieldValue
                (field :) <$> moreFields
            _ -> pure []
    fieldValue path = do
        hasValue <- optional (expectToken TokenEquals "'='")
        case (hasValue, path) of
            (Just (), _) -> do
                value <- expressionParser env
                pure (joinFieldPath path, value)
            (Nothing, [name]) -> pure (name, Variable name)
            (Nothing, _) -> expected "'='"
    parseFieldPath = do
        first <- parseFieldName
        rest <- many (expectToken TokenDot "'.'" *> parseFieldName)
        pure (concat (first : rest))
    -- the lexer treats uppercase field projections as qualified names.
    parseFieldName = do
        identifier <- parseIdentifier
        let name = unIdentifier identifier
        pure $ case Text.uncons name of
            Just (initial, _)
                | isAlpha initial || initial == '_' -> map Identifier (Text.splitOn "." name)
            _ -> [Identifier name]
    joinFieldPath = Identifier . Text.intercalate "." . map unIdentifier

-- | parses left-associated application after one atomic expression.
parseApplication :: FixityEnv -> Parser Expression
parseApplication env = do
    headExpr <- parseAtomicExpression env
    argExprs <- many (parseAppArgument env)
    pure (foldl (\acc (vis, arg) -> Application vis acc arg) headExpr argExprs)

-- | parses dependent arrows with explicit, implicit, or instance visibility.
parseDependentArrow :: FixityEnv -> Parser Expression
parseDependentArrow env = parseExplicit <|> parseInstanceTyped <|> parseInstanceUnnamed <|> parseImplicit
  where
    parseExplicit = do
        expectToken TokenLeftParen "'('"
        parameterNames <- some parseIdentifier
        expectToken TokenDoubleColon "'::'"
        domainType <- expressionParser env
        expectToken TokenRightParen "')'"
        expectToken TokenArrow "'->'"
        codomainType <- expressionParser env
        pure (foldr (\name acc -> Pi Explicit name domainType acc) codomainType parameterNames)

    parseImplicit = do
        expectToken TokenLeftBrace "'{'"
        parameterNames <- some parseIdentifier
        expectToken TokenDoubleColon "'::'"
        domainType <- expressionParser env
        expectToken TokenRightBrace "'}'"
        expectToken TokenArrow "'->'"
        codomainType <- expressionParser env
        pure (foldr (\name acc -> Pi Implicit name domainType acc) codomainType parameterNames)

    parseInstanceTyped = do
        expectToken TokenLeftBrace "'{{'"
        expectToken TokenLeftBrace "'{{'"
        parameterNames <- some parseIdentifier
        expectToken TokenDoubleColon "'::'"
        domainType <- expressionParser env
        expectToken TokenRightBrace "'}}'"
        expectToken TokenRightBrace "'}}'"
        expectToken TokenArrow "'->'"
        codomainType <- expressionParser env
        pure (foldr (\name acc -> Pi Instance name domainType acc) codomainType parameterNames)

    parseInstanceUnnamed = do
        expectToken TokenLeftBrace "'{{'"
        expectToken TokenLeftBrace "'{{'"
        constraintType <- expressionParser env
        expectToken TokenRightBrace "'}}'"
        expectToken TokenRightBrace "'}}'"
        expectToken TokenArrow "'->'"
        codomainType <- expressionParser env
        pure (Pi Instance (Identifier "_") constraintType codomainType)

-- | parses a non-dependent arrow as a pi type with an anonymous binder.
parseNonDependentArrow :: FixityEnv -> Parser Expression
parseNonDependentArrow env = do
    domain <- parseInfix env 0
    isArrow <- (True <$ expectToken TokenArrow "'->'") <|> pure False
    if isArrow
        then committed $ do
            codomain <- expressionParser env
            pure (Pi Explicit (Identifier "_") domain codomain)
        else pure domain

-- | selects dependent-arrow syntax before the non-dependent form.
parseArrowOrApplication :: FixityEnv -> Parser Expression
parseArrowOrApplication env = parseDependentArrow env <|> parseNonDependentArrow env

{- | parses infix operators by precedence climbing.
the minimum precedence controls which operator is consumed next.
-}
parseInfix :: FixityEnv -> Int -> Parser Expression
parseInfix env = parseInfixOperand env Nothing

{- | parses one infix operand and continues the precedence-climbing loop.
the outer operator sets the right operand threshold and section boundary.
-}
parseInfixOperand :: FixityEnv -> Maybe Identifier -> Int -> Parser Expression
parseInfixOperand env outer minPrec = do
    next <- peekToken
    left <- case next of
        Just (TokenOperator (Identifier "-")) -> do
            _ <- consumeToken
            negation <$> parseInfixOperand env (Just (Identifier "-")) (max (negationPrecedence + 1) minPrec)
        _ -> parseApplication env
    precLoop left Nothing
  where
    -- after a non-associative operator, another operator at the same precedence
    -- is rejected while a lower-precedence operator may still continue.
    precLoop left nonAssociative = do
        mOp <- peekOperatorFixity env
        afterOp <- peekSecondToken
        case mOp of
            Just (op, p, _)
                | afterOp == Just TokenRightParen -> case outer of
                    Just outerOp
                        | p >= minPrec ->
                            sectionError ("'" <> unIdentifier op <> "' binds more tightly than '" <> unIdentifier outerOp <> "'")
                    Nothing
                        | nonAssociative == Just p ->
                            sectionError ("'" <> unIdentifier op <> "' cannot follow a non-associative operator of the same precedence")
                    _ -> pure left
            Just (op, p, assoc) | p >= minPrec && nonAssociative /= Just p -> do
                _ <- consumeToken
                right <- parseInfixOperand env (Just op) (rightOperandPrecedence assoc p)
                let next = case assoc of
                        AssocNone -> Just p
                        _ -> Nothing
                precLoop (infixApplication op left right) next
            _ -> pure left

    sectionError reason =
        committed (expected ("a left section whose operator binds no more tightly than the operators of its operand (" <> reason <> "; parenthesise the operand)"))

    peekOperatorFixity :: FixityEnv -> Parser (Maybe (Identifier, Int, Associativity))
    peekOperatorFixity e = do
        mPt <- peekPosToken
        case mPt of
            Just (PosToken _ (TokenOperator op)) ->
                let f = fixityOf e op
                 in pure (Just (op, fixityPrec f, fixityAssoc f))
            Just (PosToken _ TokenColon) ->
                let op = Identifier ":"
                    f = fixityOf e op
                 in pure (Just (op, fixityPrec f, fixityAssoc f))
            _ -> pure Nothing

-- | parses constraints or an annotation after an expression.
parseAnnotation :: FixityEnv -> Parser Expression
parseAnnotation env = do
    termExpr <- parseArrowOrApplication env
    nextPos <- peekPosToken
    hasConstraint <- optional (expectToken TokenFatArrow "'=>'")
    case hasConstraint of
        Just () -> committed $ do
            rest <- expressionParser env
            let baseName = case nextPos of
                    Just (PosToken position _) ->
                        "_instance_" <> Text.pack (show (posLine position)) <> "_" <> Text.pack (show (posColumn position))
                    _ -> "_instance"
                constraints = unpackConstraints termExpr
                indexed = zip [0 :: Int ..] constraints
            pure (foldr (\(idx, c) acc -> Pi Instance (Identifier (baseName <> "_" <> Text.pack (show idx))) c acc) rest indexed)
        Nothing -> parseAnnotationTail env termExpr
  where
    unpackConstraints (Located _ inner) = unpackConstraints inner
    unpackConstraints (Tuple cs) = cs
    unpackConstraints other = [other]

-- | attaches an optional type annotation to a parsed term.
parseAnnotationTail :: FixityEnv -> Expression -> Parser Expression
parseAnnotationTail env termExpr = do
    isAnnotated <- (True <$ expectToken TokenDoubleColon "'::'") <|> pure False
    if isAnnotated
        then committed $ do
            annType <- expressionParser env
            pure (Annotation termExpr annType)
        else pure termExpr

-- | represents explicit, implicit, instance, typed, and tuple parameter groups.
data ParameterGroup
    = SimpleParameters Visibility [Identifier]
    | TypedParameters Visibility [Identifier] Expression
    | TupleParameters [Identifier]

-- | parses one lambda parameter group in order of syntactic specificity.
parseParameterGroup :: FixityEnv -> Parser ParameterGroup
parseParameterGroup env = parseTypedInstance <|> parseInstanceNames <|> parseTupleParameters <|> parseTypedParen <|> parseTypedBrace <|> parseImplicitNames <|> parseSimple
  where
    parseTypedInstance = do
        expectToken TokenLeftBrace "'{{'"
        expectToken TokenLeftBrace "'{{'"
        names <- some parseIdentifier
        expectToken TokenDoubleColon "'::'"
        paramType <- expressionParser env
        expectToken TokenRightBrace "'}}'"
        expectToken TokenRightBrace "'}}'"
        pure (TypedParameters Instance names paramType)

    parseInstanceNames = do
        expectToken TokenLeftBrace "'{{'"
        expectToken TokenLeftBrace "'{{'"
        names <- some parseIdentifier
        expectToken TokenRightBrace "'}}'"
        expectToken TokenRightBrace "'}}'"
        pure (SimpleParameters Instance names)

    parseImplicitNames = do
        expectToken TokenLeftBrace "'{'"
        names <- some parseIdentifier
        expectToken TokenRightBrace "'}'"
        pure (SimpleParameters Implicit names)

    parseTypedParen = do
        expectToken TokenLeftParen "'('"
        names <- some parseIdentifier
        expectToken TokenDoubleColon "'::'"
        paramType <- expressionParser env
        expectToken TokenRightParen "')'"
        pure (TypedParameters Explicit names paramType)

    parseTupleParameters = do
        expectToken TokenLeftParen "'('"
        first <- parseIdentifier
        _ <- expectToken TokenComma "','"
        rest <- some (parseIdentifier <* optional (expectToken TokenComma "','"))
        expectToken TokenRightParen "')'"
        pure (TupleParameters (first : rest))

    parseTypedBrace = do
        expectToken TokenLeftBrace "'{'"
        names <- some parseIdentifier
        expectToken TokenDoubleColon "'::'"
        paramType <- expressionParser env
        expectToken TokenRightBrace "'}'"
        pure (TypedParameters Implicit names paramType)

    parseSimple = do
        names <- some parseIdentifier
        pure (SimpleParameters Explicit names)

-- | parses a lambda introducer and commits to its parameter body.
parseLambda :: FixityEnv -> Parser Expression
parseLambda env = do
    expectToken TokenBackslash "'\\'"
    committed (parseLambdaRest env)

-- | parses lambda parameters and expands them around the parsed body.
parseLambdaRest :: FixityEnv -> Parser Expression
parseLambdaRest env = do
    paramGroups <- some (parseParameterGroup env)
    expectToken TokenArrow "'->'"
    body <- expressionParser env
    pure (foldr expandGroup body paramGroups)
  where
    expandGroup (SimpleParameters vis names) acc =
        foldr (\name inner -> Lambda vis name Nothing inner) acc names
    expandGroup (TypedParameters vis names pType) acc =
        foldr (\name inner -> Lambda vis name (Just pType) inner) acc names
    expandGroup (TupleParameters names) acc =
        let binder = freshIdentifier (Identifier "tupleParam") (Set.union (freeVariables acc) (Set.fromList names))
            pattern = PatTuple (map PatVar names)
         in Lambda Explicit binder Nothing (Case (Variable binder) Nothing [CaseBranch pattern [GuardedRhs [] acc] []])

-- | parses a let introducer and commits to its binding form.
parseLet :: FixityEnv -> Parser Expression
parseLet env = do
    expectToken TokenKeywordLet "'let'"
    committed (parseLetRest env)

-- | parses a let pattern, optional type, value, and scoped body.
parseLetRest :: FixityEnv -> Parser Expression
parseLetRest env = do
    _ <- optional (expectToken TokenLeftBrace "'{'") -- layout-inserted block brace
    pat <- normalizePattern <$> parseCasePattern
    maybeType <- optional (expectToken TokenDoubleColon "'::'" *> committed (expressionParser env))
    expectToken TokenEquals "'='"
    valExpr <- expressionParser env
    _ <- optional (expectToken TokenRightBrace "'}") -- close layout block before 'in'
    expectToken TokenKeywordIn "'in'"
    bodyExpr <- expressionParser env
    case pat of
        PatVar name -> pure (Let name maybeType valExpr bodyExpr)
        _ -> pure (Case valExpr Nothing [CaseBranch pat [GuardedRhs [] bodyExpr] []])

-- | parses a conditional introducer and commits to its branches.
parseIf :: FixityEnv -> Parser Expression
parseIf env = do
    expectToken TokenKeywordIf "'if'"
    committed (parseIfRest env)

-- | parses both conditional branches and lowers them to a case expression.
parseIfRest :: FixityEnv -> Parser Expression
parseIfRest env = do
    cond <- expressionParser env
    expectToken TokenKeywordThen "'then'"
    yes <- expressionParser env
    expectToken TokenKeywordElse "'else'"
    no <- expressionParser env
    pure
        ( Case
            cond
            Nothing
            [ CaseBranch (PatCon (Identifier "True") []) [GuardedRhs [] yes] []
            , CaseBranch (PatCon (Identifier "False") []) [GuardedRhs [] no] []
            ]
        )

-- pattern parsing keeps leading identifiers as constructor candidates until
-- checking can distinguish constructors from primitive-value binders.

-- | parses a case introducer and commits to the scrutinee and branches.
parseCase :: FixityEnv -> Parser Expression
parseCase env = do
    expectToken TokenKeywordCase "'case'"
    committed (parseCaseRest env)

-- | parses the scrutinee, optional motive, and case branch block.
parseCaseRest :: FixityEnv -> Parser Expression
parseCaseRest env = do
    target <- expressionParser env
    mMotive <- parseMotive
    expectToken TokenKeywordOf "'of'"
    -- layout always opens a block after the branch keyword.
    branches <- parseBraced
    pure (Case target mMotive [CaseBranch pat rhss wheres | (pat, rhss, wheres) <- branches])
  where
    parseMotive :: Parser (Maybe (Identifier, Expression))
    parseMotive = do
        nextTok <- peekToken
        case nextTok of
            Just TokenKeywordAs ->
                consumeToken
                    *> committed
                        ( do
                            mv <- parseIdentifier
                            expectToken TokenKeywordReturn "'return'"
                            mt <- expressionParser env
                            pure (Just (mv, mt))
                        )
            _ -> pure Nothing
    -- every block entry must be a branch, so malformed input is reported there.
    parseBraced = do
        expectToken TokenLeftBrace "'{'"
        branches <- blockItems parseBracedBranch
        expectToken TokenRightBrace "'}'"
        pure branches
      where
        -- a branch may have local declarations visible to its guards and body.
        parseBracedBranch = do
            pat <- parseCasePattern
            first <- parseCaseGuardedRhs <|> (GuardedRhs [] <$> (expectToken TokenArrow "'->'" *> expressionParser env))
            rest <- many parseCaseGuardedRhs
            wheres <- parseOptionalWhere env
            pure (pat, first : rest, wheres)
        -- guard expressions stop before the branch separator so the body stays distinct.
        parseCaseGuardedRhs = do
            expectToken TokenPipe "'|'"
            committed $ do
                guards <- parseGuards (parseInfix env 0)
                expectToken TokenArrow "'->'"
                body <- expressionParser env
                pure (GuardedRhs guards body)

{- | parses comma-separated boolean and pattern guards using the given
expression parser.
-}
parseGuards :: Parser Expression -> Parser [Guard]
parseGuards guardExpression = do
    first <- parseGuard
    rest <- many (expectToken TokenComma "','" *> committed parseGuard)
    pure (first : rest)
  where
    parseGuard = parsePatternGuard <|> (BoolGuard <$> guardExpression)
    parsePatternGuard = do
        pat <- parseCasePattern
        expectToken TokenLeftArrow "'<-'"
        PatGuard pat <$> committed guardExpression

-- | dispatches source forms before parsing the remaining expression grammar.
expressionParser :: FixityEnv -> Parser Expression
expressionParser env = withSpan $ do
    nextTok <- peekToken
    case nextTok of
        Just TokenBackslash -> parseLambda env
        Just TokenKeywordLet -> parseLet env
        Just TokenKeywordDo -> parseDo env
        Just TokenKeywordCase -> parseCase env
        Just TokenKeywordIf -> parseIf env
        _ -> parseAnnotation env

-- | parses a do block and lowers its statements to core expressions.
parseDo :: FixityEnv -> Parser Expression
parseDo env = do
    expectToken TokenKeywordDo "'do'"
    committed $ do
        expectToken TokenLeftBrace "'{'"
        body <- parseDoBlock env
        expectToken TokenRightBrace "'}'"
        pure body

-- | parses one do statement and recursively lowers the remaining block.
parseDoBlock :: FixityEnv -> Parser Expression
parseDoBlock env = do
    nextTok <- peekToken
    case nextTok of
        Just TokenKeywordLet -> parseDoLet
        _ -> parseDoBindOrExpr
  where
    parseDoLet = do
        expectToken TokenKeywordLet "'let'"
        committed parseDoLetRest

    parseDoLetRest = do
        mOpen <- optional (expectToken TokenLeftBrace "'{'")
        firstBind <- parseDoLetBinding
        moreBinds <- many (expectToken TokenSemicolon "';'" *> parseDoLetBinding)
        mClose <- case mOpen of
            Just () -> optional (optionalSemicolon *> expectToken TokenRightBrace "'}'")
            Nothing -> pure Nothing
        expectToken TokenSemicolon "';'"
        rest <- parseDoBlock env
        case (mOpen, mClose) of
            (Just (), Nothing) -> expectToken TokenRightBrace "'}'"
            _ -> pure ()
        pure (foldr buildLet rest (firstBind : moreBinds))

    parseDoLetBinding = do
        pat <- normalizePattern <$> parseCasePattern
        mTy <- optional (expectToken TokenDoubleColon "'::'" *> committed (expressionParser env))
        expectToken TokenEquals "'='"
        valExpr <- committed (expressionParser env)
        pure (pat, mTy, valExpr)

    buildLet (PatVar name, mTy, valExpr) body = Let name mTy valExpr body
    buildLet (pat, _, valExpr) body =
        Case valExpr Nothing [CaseBranch pat [GuardedRhs [] body] []]

    parseDoBindOrExpr = parseDoBind <|> parseDoExpr

    parseDoBind = do
        pat <- normalizePattern <$> parseCasePattern
        expectToken TokenLeftArrow "'<-'"
        committed $ do
            act <- expressionParser env
            expectToken TokenSemicolon "';'"
            rest <- parseDoBlock env
            pure (desugarBind pat act rest)

    desugarBind (PatVar name) act rest =
        Application
            Explicit
            (Application Explicit (Variable (Identifier ">>=")) act)
            (Lambda Explicit name Nothing rest)
    desugarBind pat act rest =
        let binder =
                freshIdentifier
                    (Identifier "_doBind")
                    (Set.union (freeVariables rest) (Set.fromList (patternBindings pat)))
         in Application
                Explicit
                (Application Explicit (Variable (Identifier ">>=")) act)
                ( Lambda
                    Explicit
                    binder
                    Nothing
                    (Case (Variable binder) Nothing [CaseBranch pat [GuardedRhs [] rest] []])
                )

    parseDoExpr = do
        expr <- expressionParser env
        mSemi <- optional (expectToken TokenSemicolon "';'")
        case mSemi of
            Nothing -> pure expr
            Just () -> do
                afterSemi <- peekToken
                case afterSemi of
                    Just TokenRightBrace -> pure expr
                    _ -> do
                        rest <- parseDoBlock env
                        pure (Application Explicit (Application Explicit (Variable (Identifier ">>")) expr) rest)

-- | lowers list elements to nested list constructor applications.
desugarList :: [Expression] -> Expression
desugarList [] = Variable (Identifier "[]")
desugarList (x : xs) =
    Application
        Explicit
        (Application Explicit (Variable (Identifier ":")) x)
        (desugarList xs)

{- | parses one expression without consuming a later source line.
the grammar coordinator supplies the parser to preserve declaration recursion.
-}
parseLineExpression :: (FixityEnv -> Parser Expression) -> FixityEnv -> Parser Expression
parseLineExpression expressionParserFunction env =
    withTokenPrefix logicalLine (expressionParserFunction env)
  where
    logicalLine tokens = case tokens of
        [] -> []
        PosToken start _ : _ ->
            let (firstLine, rest) = span (sameLine (posLine start)) tokens
             in firstLine ++ continuations rest

    continuations [] = []
    continuations tokens@(PosToken pos token : rest)
        | posColumn pos > 1 =
            let (line, remaining) = span (sameLine (posLine pos)) tokens
             in line ++ continuations remaining
        | token == TokenRightBrace = PosToken pos token : continuations rest
        | otherwise = []

    sameLine line (PosToken pos _) = posLine pos == line
