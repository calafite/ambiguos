{-# LANGUAGE OverloadedStrings #-}

module Parser.Grammar (
    ParseError (..),
    FixityEnv,
    defaultFixityEnv,
    fixityOf,    parseExpression,
    parseExpressionWith,
    parseStatement,
    parseStatementWith,
    parseProgram,
    parseProgramWith,
    groupStatements,
    renderParseError,
    renderParseErrorWithSource,
) where

import AST (CaseBranch (..), Clause (..), Expression (..), Fixity (..), Guard (..), GuardedRhs (..), Identifier (..), ImportSpec (..), Literal (..), Pattern (..), PrimOp (..), PrimType (..), RecordField (..), Statement (..), UniverseLevel (..), Associativity (..), Visibility (..))
import Control.Applicative (Alternative (..), optional)
import Data.Char (isLower, isUpper)
import Data.Maybe (isJust)
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Lexer (
    LexError (..),
    PosToken (..),
    SourcePos (..),
    Token (..),
    prettyToken,
    renderLexError,
    tokenize,
  )
import Diagnostics (SourceSpan (..), formatSourceSnippet)
import Layout (insertLayout)
import Parser.Monad
import Parser.Pattern (parseCasePattern)
import Parser.Decl (groupStatements, normalizeTypeSugar, parseFixityDeclaration)
import Parser.Expr (desugarList, parseIdentifier, parseParenOp)
import qualified Parser.Expr as Expr
import Substitution (freeVariables, freshIdentifier)

parseListElements :: FixityEnv -> Parser [Expression]
parseListElements env = do
    firstElem <- expressionParser env
    restElems <- many (expectToken TokenComma "','" *> expressionParser env)
    pure (firstElem : restElems)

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

-- | Normalize tuple patterns into nested `Pair`/`Unit` constructor patterns so
-- that the existing constructor-matching machinery (type checking and
-- evaluation) handles tuple `let` bindings and tuple lambdas without
-- special-casing `PatTuple` everywhere.  This mirrors `tupleValue` for
-- expressions: `()` ~ `Unit`, `(x, y)` ~ `Pair x y`, `(x, y, z)` ~
-- `Pair x (Pair y z)`, etc.
normalizePatterns :: Expression -> Expression
normalizePatterns expr = case expr of
    Case target mMotive branches ->
        Case (normalizePatterns target)
            ((\(n, t) -> (n, normalizePatterns t)) <$> mMotive)
            (map normalizeBranch branches)
    Lambda vis param mType body ->
        Lambda vis param (normalizePatterns <$> mType) (normalizePatterns body)
    Pi vis param dom codom ->
        Pi vis param (normalizePatterns dom) (normalizePatterns codom)
    Application vis f a -> Application vis (normalizePatterns f) (normalizePatterns a)
    Let param mType def body ->
        Let param (normalizePatterns <$> mType) (normalizePatterns def) (normalizePatterns body)
    Annotation term ty -> Annotation (normalizePatterns term) (normalizePatterns ty)
    Located sp inner -> Located sp (normalizePatterns inner)
    other -> other

normalizeBranch :: CaseBranch -> CaseBranch
normalizeBranch (CaseBranch pat rhss wheres) =
    CaseBranch (normalizePattern pat) (map normalizeRhs rhss) (map normalizeStatement wheres)

normalizeRhs :: GuardedRhs -> GuardedRhs
normalizeRhs (GuardedRhs guards body) = GuardedRhs (map normalizeGuard guards) (normalizePatterns body)

normalizeGuard :: Guard -> Guard
normalizeGuard (BoolGuard expr) = BoolGuard (normalizePatterns expr)
normalizeGuard (PatGuard pat expr) = PatGuard (normalizePattern pat) (normalizePatterns expr)

normalizePattern :: Pattern -> Pattern
normalizePattern (PatTuple []) = PatCon (Identifier "Unit") []
normalizePattern (PatTuple [p]) = normalizePattern p
normalizePattern (PatTuple [p1, p2]) =
    PatCon (Identifier "Pair") [normalizePattern p1, normalizePattern p2]
normalizePattern (PatTuple (p1 : p2 : rest)) =
    PatCon (Identifier "Pair")
        [ normalizePattern p1
        , normalizePattern (PatTuple (p2 : rest))
        ]
normalizePattern (PatList pats) =
    foldr (\pat rest -> PatCon (Identifier ":") [normalizePattern pat, rest]) (PatCon (Identifier "[]") []) pats
normalizePattern (PatLit (LitString str)) =
    foldr (\char rest -> PatCon (Identifier ":") [PatLit (LitChar char), rest]) (PatCon (Identifier "[]") []) (Text.unpack str)
normalizePattern (PatCon n ps) = PatCon n (map normalizePattern ps)
normalizePattern (PatAs n p) = PatAs n (normalizePattern p)
normalizePattern p = p

normalizeStatement :: Statement -> Statement
normalizeStatement stmt = case stmt of
    Definition partial name mType body ->
        Definition partial name (normalizePatterns <$> mType) (normalizePatterns body)
    FunctionDefinition partial name mType clauses ->
        FunctionDefinition partial name (normalizePatterns <$> mType)
            (map normalizeClause clauses)
    FunctionClause clause ->
        FunctionClause (normalizeClause clause)
    TypeSignature name ty ->
        TypeSignature name (normalizePatterns ty)
    DataDeclaration name params univ constructors ->
        DataDeclaration name params (normalizePatterns univ)
            (map normalizeDataConstructor constructors)
    RecordDeclaration name params univ fields mConName ->
        RecordDeclaration name params (normalizePatterns univ)
            (map normalizeRecordField fields) mConName
    ClassDeclaration name params univ fields methods ->
        ClassDeclaration name params (normalizePatterns univ)
            (map normalizeRecordField fields) (map normalizeClassMethod methods)
    InstanceDeclaration className params headType methods ->
        InstanceDeclaration className params (normalizePatterns headType)
            (map normalizeInstanceMethod methods)
    Evaluation expr -> Evaluation (normalizePatterns expr)
    TypeAlias name params body ->
        TypeAlias name params (normalizePatterns body)
    other -> other

normalizeDataConstructor :: (Identifier, Expression) -> (Identifier, Expression)
normalizeDataConstructor (cName, cType) = (cName, normalizePatterns cType)

normalizeRecordField :: RecordField -> RecordField
normalizeRecordField (RecordField n ty) = RecordField n (normalizePatterns ty)

normalizeClassMethod :: (Identifier, [Clause]) -> (Identifier, [Clause])
normalizeClassMethod (n, clauses) = (n, map normalizeClause clauses)

normalizeInstanceMethod :: (Identifier, [Clause]) -> (Identifier, [Clause])
normalizeInstanceMethod (n, clauses) = (n, map normalizeClause clauses)

normalizeClause :: Clause -> Clause
normalizeClause (Clause name pats rhss wheres) =
    Clause name (map normalizePattern pats) (map normalizeRhs rhss) wheres


parseAtomicExpression :: FixityEnv -> Parser Expression
parseAtomicExpression env = do
    mPt <- peekPosToken
    case mPt of
        Just (PosToken _ TokenKeywordType) -> do
            _ <- consumeToken
            nextTok <- peekToken
            case nextTok of
                Just (TokenNatural n) -> do
                    _ <- consumeToken
                    pure (Universe (UFixed (fromInteger n)))
                _ -> pure (Universe (UFixed (-1)))
        Just (PosToken _ TokenKeywordId) -> Identity <$ consumeToken
        Just (PosToken _ TokenKeywordRefl) -> Reflexivity <$ consumeToken
        Just (PosToken _ TokenKeywordJ) -> J <$ consumeToken
        Just (PosToken _ TokenKeywordVoid) -> VoidType <$ consumeToken
        Just (PosToken _ TokenKeywordAbort) -> Abort <$ consumeToken
        Just (PosToken _ TokenKeywordInt) -> PrimType PTInt <$ consumeToken
        Just (PosToken _ TokenKeywordFloat) -> PrimType PTFloat <$ consumeToken
        Just (PosToken _ TokenKeywordChar) -> PrimType PTChar <$ consumeToken
        Just (PosToken _ TokenKeywordString) -> Variable (Identifier "String") <$ consumeToken
        Just (PosToken _ TokenKeywordOtherwise) -> Variable (Identifier "otherwise") <$ consumeToken
        Just (PosToken _ (TokenNatural n)) -> Literal (LitInt n) <$ consumeToken
        Just (PosToken _ (TokenFloat n)) -> Literal (LitFloat n) <$ consumeToken
        Just (PosToken _ (TokenChar c)) -> Literal (LitChar c) <$ consumeToken
        Just (PosToken _ (TokenString s)) -> Literal (LitString s) <$ consumeToken
        Just (PosToken _ (TokenHole mIdent)) -> Hole mIdent <$ consumeToken
        Just (PosToken _ (TokenIdentifier ident)) ->
            parseRecordLiteralAtomic env <|> (Variable ident <$ consumeToken)
        Just (PosToken _ TokenLeftBracket) -> parseListLiteral env
        Just (PosToken _ TokenLeftParen) -> do
            _ <- consumeToken
            nextTok <- peekToken
            case nextTok of
                Just (TokenOperator op) -> do
                    _ <- consumeToken
                    afterOp <- peekToken
                    case afterOp of
                        Just TokenRightParen -> do
                            _ <- consumeToken
                            pure (Variable op)
                        _ | op == Identifier "-" -> do
                            operand <- parsePrefix env
                            expectToken TokenRightParen "')'"
                            let operation = case operand of
                                    Literal (LitFloat _) -> FloatNeg
                                    _ -> IntNeg
                            pure (Application Explicit (PrimOp operation) operand)
                        _ -> Parser $ \_ -> Left (UnexpectedToken (maybe TokenRightParen id afterOp) (SourcePos 0 0))
                _ -> case nextTok of
                    Just TokenRightParen -> consumeToken *> pure (Tuple [])
                    _ -> do
                        expr <- expressionParser env
                        next <- peekToken
                        case next of
                            Just TokenComma -> do
                                _ <- consumeToken
                                second <- expressionParser env
                                rest <- many (expectToken TokenComma "','" *> expressionParser env)
                                expectToken TokenRightParen "')'"
                                pure (Tuple (expr : second : rest))
                            _ -> expectToken TokenRightParen "')'" *> pure expr
        Just (PosToken pos other) -> Parser $ \_ -> Left (UnexpectedToken other pos)
        Nothing -> Parser $ \_ -> Left (UnexpectedEndOfInput Nothing)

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

parsePrefix :: FixityEnv -> Parser Expression
parsePrefix env = do
    mToken <- peekToken
    case mToken of
        Just (TokenOperator (Identifier "-")) -> do
            _ <- consumeToken
            operand <- parsePrefix env
            let operation = case operand of
                    Literal (LitFloat _) -> FloatNeg
                    _ -> IntNeg
            pure (Application Explicit (PrimOp operation) operand)
        _ -> parseAtomicExpression env

parseRecordLiteralFields :: FixityEnv -> Parser [(Identifier, Expression)]
parseRecordLiteralFields env = do
    first <- parseOne
    rest <- many (expectToken TokenComma "','" *> parseOne)
    pure (first : rest)
  where
    parseOne = do
        name <- parseIdentifier
        expectToken TokenEquals "'='"
        value <- expressionParser env
        pure (name, value)

parseRecordLiteralAtomic :: FixityEnv -> Parser Expression
parseRecordLiteralAtomic env = do
    name <- parseIdentifier
    expectToken TokenLeftBrace "'{'"
    fields <- parseRecordLiteralFields env
    expectToken TokenRightBrace "'}'"
    pure (RecordLiteral name fields)

parseApplication :: FixityEnv -> Parser Expression
parseApplication env = do
    headExpr <- parsePrefix env
    argExprs <- many (parseAppArgument env)
    pure (foldl (\acc (vis, arg) -> Application vis acc arg) headExpr argExprs)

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

parseNonDependentArrow :: FixityEnv -> Parser Expression
parseNonDependentArrow env = do
    domain <- parseInfix env 0
    isArrow <- (True <$ expectToken TokenArrow "'->'") <|> pure False
    if isArrow
        then do
            codomain <- expressionParser env
            pure (Pi Explicit (Identifier "_") domain codomain)
        else pure domain

parseArrowOrApplication :: FixityEnv -> Parser Expression
parseArrowOrApplication env = parseDependentArrow env <|> parseNonDependentArrow env

-- | Postfix projection parser: parses `expr.field` chains at atomic precedence.
parsePostfix :: FixityEnv -> Parser Expression
parsePostfix env = do
    left <- parseApplication env
    postfixLoop left
  where
    postfixLoop left = do
        mDot <- peekToken
        case mDot of
            Just TokenDot -> do
                _ <- consumeToken
                field <- parseIdentifier
                postfixLoop (Projection left field)
            _ -> pure left

-- | Precedence-climbing parser for infix operators.
-- `minPrec` is the minimum precedence an operator must have to be consumed.
parseInfix :: FixityEnv -> Int -> Parser Expression
parseInfix env minPrec = do
    left <- parsePostfix env
    precLoop left minPrec
  where
    precLoop left curMin = do
        mOp <- peekOperatorFixity env
        case mOp of
            Just (op, p, assoc) | p >= curMin -> do
                _ <- consumeToken
                let nextMin = case assoc of
                        AssocLeft -> p + 1
                        AssocRight -> p
                        AssocNone -> p + 1
                right <- parseInfix env nextMin
                -- For non-associative operators, reject chaining at the same level.
                let contMin = case assoc of
                        AssocNone -> p + 1
                        _ -> curMin
                precLoop (Application Explicit (Application Explicit (Variable op) left) right) contMin
            _ -> pure left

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

parseAnnotation :: FixityEnv -> Parser Expression
parseAnnotation env = do
    termExpr <- parseArrowOrApplication env
    nextPos <- peekPosToken
    hasConstraint <- optional (expectToken TokenFatArrow "'=>'")
    case hasConstraint of
        Just () -> do
            rest <- expressionParser env
            let binder = case nextPos of
                    Just (PosToken position _) ->
                        Identifier ("_instance_" <> Text.pack (show (posLine position)) <> "_" <> Text.pack (show (posColumn position)))
                    _ -> Identifier "_instance"
            pure (Pi Instance binder termExpr rest)
        Nothing -> parseAnnotationTail env termExpr

parseAnnotationTail :: FixityEnv -> Expression -> Parser Expression
parseAnnotationTail env termExpr = do
    isAnnotated <- (True <$ expectToken TokenDoubleColon "'::'") <|> pure False
    if isAnnotated
        then do
            annType <- expressionParser env
            pure (Annotation termExpr annType)
        else pure termExpr

data ParameterGroup
    = SimpleParameters [Identifier]
    | TypedParameters Visibility [Identifier] Expression
    | TupleParameters [Identifier]

parseParameterGroup :: FixityEnv -> Parser ParameterGroup
parseParameterGroup env = parseTypedInstance <|> parseInstanceNames <|> parseTupleParameters <|> parseTypedParen <|> parseTypedBrace <|> parseSimple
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
        pure (TypedParameters Instance names (Variable (Identifier "_")))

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
        pure (SimpleParameters names)

parseLambda :: FixityEnv -> Parser Expression
parseLambda env = do
    expectToken TokenBackslash "'\\'"
    paramGroups <- some (parseParameterGroup env)
    expectToken TokenArrow "'->'"
    body <- expressionParser env
    pure (foldr expandGroup body paramGroups)
  where
    expandGroup (SimpleParameters names) acc =
        foldr (\name inner -> Lambda Explicit name Nothing inner) acc names
    expandGroup (TypedParameters vis names pType) acc =
        foldr (\name inner -> Lambda vis name (Just pType) inner) acc names
    expandGroup (TupleParameters names) acc =
        let binder = freshIdentifier (Identifier "tupleParam") (Set.union (freeVariables acc) (Set.fromList names))
            pattern = PatTuple (map PatVar names)
         in Lambda Explicit binder Nothing (Case (Variable binder) Nothing [CaseBranch pattern [GuardedRhs [] acc] []])

parseLet :: FixityEnv -> Parser Expression
parseLet env = do
    expectToken TokenKeywordLet "'let'"
    _ <- optional (expectToken TokenLeftBrace "'{'") -- layout-inserted block brace
    pat <- normalizePattern <$> parseCasePattern
    maybeType <- optional (expectToken TokenDoubleColon "'::'" *> expressionParser env)
    expectToken TokenEquals "'='"
    valExpr <- expressionParser env
    _ <- optional (expectToken TokenRightBrace "'}") -- close layout block before 'in'
    expectToken TokenKeywordIn "'in'"
    bodyExpr <- expressionParser env
    case pat of
        PatVar name -> pure (Let name maybeType valExpr bodyExpr)
        _ -> pure (Case valExpr Nothing [CaseBranch pat [GuardedRhs [] bodyExpr] []])

parseIf :: FixityEnv -> Parser Expression
parseIf env = do
    expectToken TokenKeywordIf "'if'"
    cond <- expressionParser env
    expectToken TokenKeywordThen "'then'"
    yes <- expressionParser env
    expectToken TokenKeywordElse "'else'"
    no <- expressionParser env
    pure (Case cond Nothing
        [ CaseBranch (PatCon (Identifier "True") []) [GuardedRhs [] yes] []
        , CaseBranch (PatCon (Identifier "False") []) [GuardedRhs [] no] []
        ])

-- Patterns used by the ordinary `case` form.  A leading identifier is kept as
-- a constructor candidate; the type checker can reinterpret a nullary name as
-- a variable when the scrutinee has a primitive type.
parseCase :: FixityEnv -> Parser Expression
parseCase env = do
    expectToken TokenKeywordCase "'case'"
    target <- expressionParser env
    mMotive <- parseMotive
    expectToken TokenKeywordOf "'of'"
    nextTok <- peekToken
    branches <- case nextTok of
        Just TokenLeftBrace -> parseBraced
        _ -> parsePiped
    pure (Case target mMotive [CaseBranch pat rhss [] | (pat, rhss) <- branches])
  where
    parseMotive :: Parser (Maybe (Identifier, Expression))
    parseMotive = do
        nextTok <- peekToken
        case nextTok of
            Just TokenKeywordAs -> do
                _ <- consumeToken
                mv <- parseIdentifier
                expectToken TokenKeywordReturn "'return'"
                mt <- expressionParser env
                pure (Just (mv, mt))
            _ -> pure Nothing
    parseBraced = do
        expectToken TokenLeftBrace "'{'"
        bs <- many (parseBracedBranch <* optional (expectToken TokenSemicolon "';'"))
        expectToken TokenRightBrace "'}'"
        pure bs
      where
        parseBracedBranch = do
            pat <- parseCasePattern
            first <- parseCaseGuardedRhs <|> (GuardedRhs [] <$> (expectToken TokenArrow "'->'" *> expressionParser env))
            rest <- many parseCaseGuardedRhs
            pure (pat, first : rest)
        parseCaseGuardedRhs = do
            expectToken TokenPipe "'|'"
            guard <- parsePatternGuard <|> (BoolGuard <$> parseInfix env 0)
            expectToken TokenArrow "'->'"
            body <- expressionParser env
            pure (GuardedRhs [guard] body)
        parsePatternGuard = do
            pat <- parseCasePattern
            expectToken TokenLeftArrow "'<-'"
            PatGuard pat <$> parseInfix env 0
    parsePiped = do
        _ <- optional (expectToken TokenPipe "'|'")
        b1 <- parsePipedBranch
        bs <- many (expectToken TokenPipe "'|'" *> parsePipedBranch)
        pure (b1 : bs)
      where
        parsePipedBranch = do
            pat <- parseCasePattern
            expectToken TokenArrow "'->'"
            body <- expressionParser env
            pure (pat, [GuardedRhs [] body])

expressionParser :: FixityEnv -> Parser Expression
expressionParser env = withSpan $ do
    nextTok <- peekToken
    case nextTok of
        Just TokenBackslash -> parseLambda env
        Just TokenKeywordLet -> parseLet env
        Just TokenKeywordCase -> parseCase env
        Just TokenKeywordIf -> parseIf env
        _ -> parseAnnotation env

parseDataParameter :: FixityEnv -> Parser [(Visibility, Identifier, Expression)]
parseDataParameter env = parseExplicit <|> parseImplicit
  where
    parseExplicit = do
        expectToken TokenLeftParen "'('"
        names <- some parseIdentifier
        expectToken TokenDoubleColon "'::'"
        ty <- expressionParser env
        expectToken TokenRightParen "')'"
        pure [(Explicit, n, ty) | n <- names]
    parseImplicit = do
        expectToken TokenLeftBrace "'{'"
        names <- some parseIdentifier
        expectToken TokenDoubleColon "'::'"
        ty <- expressionParser env
        expectToken TokenRightBrace "'}'"
        pure [(Implicit, n, ty) | n <- names]

parseConstructorDecl :: FixityEnv -> Parser (Identifier, Expression)
parseConstructorDecl env = do
    cName <- parseIdentifier
    expectToken TokenDoubleColon "'::'"
    cType <- expressionParser env
    pure (cName, cType)

parseRecordField :: FixityEnv -> Parser RecordField
parseRecordField env = do
    name <- parseIdentifier
    expectToken TokenDoubleColon "'::'"
    ty <- expressionParser env
    pure (RecordField name ty)

parseRecordDeclaration :: FixityEnv -> Parser Statement
parseRecordDeclaration env = do
    expectToken TokenKeywordRecord "'record'"
    name <- parseIdentifier
    paramGroups <- many (parseDataParameter env <|> parseSimpleDataParameter)
    expectToken TokenDoubleColon "'::'"
    univ <- expressionParser env
    expectToken TokenKeywordWhere "'where'"
    expectToken TokenLeftBrace "'{'"
    mExplicitConstructor <- optional parseConstructorClause
    fields <- case mExplicitConstructor of
        Just _ -> optional (expectToken TokenSemicolon "';'") *> parseRecordFields env
        Nothing -> parseRecordFields env
    expectToken TokenRightBrace "'}'"
    let allParams = concat paramGroups
        conName = maybe (Identifier ("mk" <> unIdentifier name)) id mExplicitConstructor
    pure (RecordDeclaration name allParams univ fields (Just conName))
  where
    parseSimpleDataParameter = do
        p <- parseIdentifier
        pure [(Explicit, p, Universe (UFixed (-1)))]

    parseConstructorClause = do
        ident <- parseIdentifier
        if ident == Identifier "constructor"
            then parseIdentifier
            else empty

    parseRecordFields :: FixityEnv -> Parser [RecordField]
    parseRecordFields e = do
        f <- parseRecordField e
        rest <- many (expectToken TokenSemicolon "';'" *> parseRecordField e)
        pure (f : rest)

parseClassDeclaration :: FixityEnv -> Parser Statement
parseClassDeclaration env = parseLegacy <|> parseDetailed
  where
    parseDetailed = do
        expectToken TokenKeywordClass "'class'"
        name <- parseIdentifier
        params <- many (parseDataParameter env <|> parseClassSimpleParameter)
        expectToken TokenKeywordWhere "'where'"
        expectToken TokenLeftBrace "'{'"
        methods <- parseMethods
        expectToken TokenRightBrace "'}'"
        pure $
            let hasDefaults = any (\(_, _, d) -> isJust d) methods
             in if hasDefaults
                    then ClassDeclaration name (concat params) (Universe (UFixed (-1)))
                        [RecordField n t | (n, t, _) <- methods]
                        [(n, [Clause n [] [GuardedRhs [] body] [] | Just body <- [d]]) | (n, _, d) <- methods]
                    else ClassDeclaration name (concat params) (Universe (UFixed (-1)))
                        [RecordField n t | (n, t, _) <- methods]
                        [(n, []) | (n, _, _) <- methods]
    parseMethods = do
        method <- do
            mName <- parseIdentifier
            expectToken TokenDoubleColon "'::'"
            mType <- parseLineExpression env
            defaultBody <- optional (expectToken TokenEquals "'='" *> expressionParser env)
            pure (mName, mType, defaultBody)
        rest <- many (optional (expectToken TokenSemicolon "';'") *> parseMethods)
        pure (method : concat rest)
    parseClassSimpleParameter = do
        p <- parseIdentifier
        pure [(Explicit, p, Universe (UFixed (-1)))]
    parseLegacy = do
        expectToken TokenKeywordClass "'class'"
        name <- parseIdentifier
        params <- many (parseDataParameter env)
        expectToken TokenKeywordWhere "'where'"
        expectToken TokenLeftBrace "'{'"
        fields <- parseClassFields
        expectToken TokenRightBrace "'}'"
        pure (ClassDeclaration name (concat params) (Universe (UFixed (-1))) fields [])
    parseClassFields = do
        f <- parseRecordField env
        rest <- many (optional (expectToken TokenSemicolon "';'") *> parseRecordField env)
        pure (f : rest)

parseInstanceDeclaration :: FixityEnv -> Parser Statement
parseInstanceDeclaration env = do
    expectToken TokenKeywordInstance "'instance'"
    paramGroups <- many (parseDataParameter env)
    firstType <- parseApplication env
    (constraints, instanceClassType) <- parseConstraints [] firstType
    (className, targetType) <- case splitTypeApplication instanceClassType of
        (Variable name, (_, target) : _) -> pure (name, target)
        _ -> empty
    expectToken TokenKeywordWhere "'where'"
    expectToken TokenLeftBrace "'{'"
    methods <- parseMethods
    _ <- optional (expectToken TokenSemicolon "';'")
    expectToken TokenRightBrace "'}'"
    let declaredParams = concat paramGroups
        boundNames = Set.fromList [name | (_, name, _) <- declaredParams]
        inferredParams =
            [ (Implicit, name, Universe (UFixed (-1)))
            | name@(Identifier text) <- Set.toList (Set.unions (map freeVariables constraints ++ [freeVariables targetType]))
            , maybe False (isLower . fst) (Text.uncons text)
            , Set.notMember name boundNames
            ]
        classType = Application Explicit (Variable className) targetType
        constrainedType = foldr (\constraint rest -> Pi Instance (Identifier "_") constraint rest) classType constraints
        storedHeadType
            | null constraints = targetType
            | otherwise = constrainedType
    pure (InstanceDeclaration className (declaredParams ++ inferredParams) storedHeadType (groupMethods methods))
  where
    parseConstraints constraints current = do
        next <- peekToken
        case next of
            Just TokenComma -> do
                _ <- consumeToken
                constraint <- parseApplication env
                parseConstraints (constraints ++ [current]) constraint
            Just TokenFatArrow -> do
                _ <- consumeToken
                nextType <- parseApplication env
                nextNext <- peekToken
                case nextNext of
                    Just TokenComma -> parseConstraints (constraints ++ [current]) nextType
                    Just TokenFatArrow -> parseConstraints (constraints ++ [current]) nextType
                    _ -> pure (constraints ++ [current], nextType)
            _ -> pure (constraints, current)

    splitTypeApplication expr = case expr of
        Located _ inner -> splitTypeApplication inner
        Application visibility fn arg ->
            let (headExpr, args) = splitTypeApplication fn
             in (headExpr, args ++ [(visibility, arg)])
        other -> (other, [])

    parseMethods = do
        first <- parseMethod
        rest <- many (optional (expectToken TokenSemicolon "';'") *> parseMethod)
        pure (first : rest)

    parseMethod = do
        name <- parseIdentifier
        pats <- many parseCasePattern
        expectToken TokenEquals "'='"
        body <- parseLineExpression env
        pure (name, Clause name pats [GuardedRhs [] body] [])

    groupMethods [] = []
    groupMethods ((name, clause) : rest) =
        let (matching, remaining) = span ((== name) . fst) rest
         in (name, clause : map snd matching) : groupMethods remaining

parseModulePath :: Parser [Identifier]
parseModulePath = do
    first <- parseIdentifier
    rest <- many (expectToken TokenDot "'.'" *> parseIdentifier)
    pure (first : rest)

parseModuleHeader :: Parser Statement
parseModuleHeader = do
    expectToken TokenKeywordModule "'module'"
    ModuleHeader <$> parseModulePath

parseImportStatement :: Parser Statement
parseImportStatement = do
    expectToken TokenKeywordImport "'import'"
    qualifiedImport <- (True <$ expectToken TokenKeywordQualified "'qualified'") <|> pure False
    path <- parseModulePath
    alias <- optional (expectToken TokenKeywordAs "'as'" *> parseIdentifier)
    importList <- optional parseImportSpec
    pure (ImportStmt qualifiedImport path importList alias)
  where
    parseImportSpec = do
        hiding <- (True <$ expectToken TokenKeywordHiding "'hiding'") <|> pure False
        expectToken TokenLeftParen "'('"
        names <- some parseIdentifier
        expectToken TokenRightParen "')'"
        pure (if hiding then ImportHiding names else ImportSelective names)

parseDataDeclaration :: FixityEnv -> Parser Statement
parseDataDeclaration env = do
    expectToken TokenKeywordData "'data'"
    name <- parseIdentifier
    paramGroups <- many (parseDataParameter env <|> parseSimpleDataParameter)
    let params = concat paramGroups
        resultType = foldl (Application Explicit) (Variable name)
            [Variable p | (_, p, _) <- params]
    mModern <- optional (expectToken TokenEquals "'='")
    case mModern of
        Just () -> do
            constrs <- parseSimpleConstructors resultType
            pure (DataDeclaration name params (Universe (UFixed (-1))) constrs)
        Nothing -> do
            expectToken TokenDoubleColon "'::'"
            univ <- expressionParser env
            expectToken TokenKeywordWhere "'where'"
            constrs <- parseBraced <|> many (parseConstructorDecl env)
            pure (DataDeclaration name params univ constrs)
  where
    parseSimpleDataParameter = do
        p <- parseIdentifier
        pure [(Explicit, p, Universe (UFixed (-1)))]

    parseSimpleConstructors resultType = do
        first <- parseSimpleConstructor resultType
        rest <- many (expectToken TokenPipe "'|'" *> parseSimpleConstructor resultType)
        pure (first : rest)

    parseSimpleConstructor resultType = do
        start <- peekPosToken
        con <- parseIdentifier <|> parseListConstructor
        let startLine = maybe 0 (posLine . tokenPos) start
        args <- many (parseAtomicExpressionForData startLine)
        let argTypes = zipWith (\i ty -> (Explicit, Identifier ("arg" <> Text.pack (show i)), ty)) [0 :: Int ..] args
            conType = foldr (\(_, p, ty) body -> Pi Explicit p ty body) resultType argTypes
        pure (con, conType)

    parseListConstructor = do
        m <- peekToken
        case m of
            Just TokenLeftBracket -> do
                expectToken TokenLeftBracket "'['"
                expectToken TokenRightBracket "']'"
                pure (Identifier "[]")
            Just TokenLeftParen -> parseParenOp
            _ -> empty

    parseAtomicExpressionForData startLine = do
        here <- peekPosToken
        case here of
            Just pt | posLine (tokenPos pt) /= startLine -> empty
            Nothing -> empty
            _ -> parseAtomicExpressionForDataSameLine

    parseAtomicExpressionForDataSameLine = do
        m <- peekToken
        case m of
            Nothing -> empty
            Just TokenPipe -> empty
            Just TokenSemicolon -> empty
            Just TokenKeywordWhere -> empty
            Just TokenRightBrace -> empty
            _ -> parseAtomicExpression env

    parseBraced = do
        expectToken TokenLeftBrace "'{'"
        cs <- many (parseConstructorDecl env <* optional (expectToken TokenSemicolon "';'"))
        expectToken TokenRightBrace "'}'"
        pure cs

parseTypeAlias :: FixityEnv -> Parser Statement
parseTypeAlias env = do
    expectToken TokenKeywordTypeDecl "'type'"
    name <- parseIdentifier <|> (Identifier "String" <$ expectToken TokenKeywordString "'String'")
    params <- many (parseDataParameter env <|> simpleParam)
    expectToken TokenEquals "'='"
    body <- normalizeTypeSugar <$> parseLineExpression env
    pure (TypeAlias name (concat params) body)
  where
    simpleParam = do
        p <- parseIdentifier
        pure [(Explicit, p, Universe (UFixed (-1)))]

parseEquationLhs :: FixityEnv -> Parser ([Pattern], [(Identifier, Expression)])
parseEquationLhs env = parseLhs [] []
  where
    parseLhs pats typed = do
        next <- peekToken
        case next of
            Just TokenEquals -> pure (pats, typed)
            Just TokenDoubleColon -> pure (pats, typed)
            Just TokenPipe -> pure (pats, typed)
            _ -> do
                (newPats, newTyped) <- parseTypedGroup <|> do
                    p <- equationPattern
                    pure ([p], [])
                parseLhs (pats ++ newPats) (typed ++ newTyped)
    equationPattern = normalize <$> parseEquationPattern
    parseEquationPattern = do
        next <- peekPosToken
        case next of
            Just (PosToken _ (TokenIdentifier n@(Identifier name))) -> do
                following <- Parser $ \tokens -> case tokens of
                    _ : PosToken _ token : _ -> Right (Just token, tokens)
                    _ -> Right (Nothing, tokens)
                case following of
                    Just TokenAt -> parseCasePattern
                    _ -> do
                        _ <- consumeToken
                        pure $ case Text.uncons name of
                            Just (c, _) | isUpper c -> PatCon n []
                            _ -> PatVar n
            _ -> parseCasePattern
    normalize (PatCon n ps) = PatCon n (map normalize ps)
    normalize p = p
    parseTypedGroup = do
        expectToken TokenLeftParen "'('"
        names <- some parseIdentifier
        expectToken TokenDoubleColon "'::'"
        ty <- expressionParser env
        expectToken TokenRightParen "')'"
        pure ([PatVar n | n <- names], [(n, ty) | n <- names])

parsePipedClause :: FixityEnv -> Identifier -> Parser Clause
parsePipedClause env name = do
    expectToken TokenPipe "'|'"
    (patterns, _) <- parseEquationLhs env
    expectToken TokenEquals "'='"
    body <- parseLineExpression env
    wheres <- parseOptionalWhere env
    pure (Clause name patterns [GuardedRhs [] body] wheres)

parseOptionalWhere :: FixityEnv -> Parser [Statement]
parseOptionalWhere env = do
    hasWhere <- optional (expectToken TokenKeywordWhere "'where'")
    case hasWhere of
        Nothing -> pure []
        Just () -> do
            expectToken TokenLeftBrace "'{'"
            statements <- many (optional (expectToken TokenSemicolon "';'") *> statementParser env)
            _ <- optional (expectToken TokenSemicolon "';'")
            expectToken TokenRightBrace "'}'"
            pure (groupStatements statements)

parseFunctionEquation :: FixityEnv -> Bool -> Parser Statement
parseFunctionEquation env isPartial = do
    name <- parseIdentifier
    next <- peekToken
    case next of
        Just TokenDoubleColon -> do
            _ <- consumeToken
            signature <- normalizeTypeSugar <$> parseLineExpression env
            nextAfterSignature <- peekToken
            case nextAfterSignature of
                Just TokenPipe -> do
                    clauses <- some (parsePipedClause env name)
                    pure (FunctionDefinition isPartial name (Just signature) clauses)
                _ -> do
                    hasDefinition <- optional (expectToken TokenEquals "'='")
                    case hasDefinition of
                        Nothing
                            | isPartial -> pure (FunctionDefinition True name (Just signature) [])
                            | otherwise -> pure (TypeSignature name signature)
                        Just () -> do
                            bodyExpr <- parseLineExpression env
                            wheres <- parseOptionalWhere env
                            if null wheres
                                then pure (Definition isPartial name (Just signature) bodyExpr)
                                else pure (FunctionDefinition isPartial name (Just signature) [Clause name [] [GuardedRhs [] bodyExpr] wheres])
        _ -> do
            (patterns, mTypedTypes) <- parseEquationLhs env
            mResultType <- optional (expectToken TokenDoubleColon "'::'" *> expressionParser env)
            guarded <- case mResultType of
                _ -> do
                    mPipe <- optional (expectToken TokenPipe "'|'")
                    case mPipe of
                        Just () -> do
                            cond <- expressionParser env
                            expectToken TokenEquals "'='"
                            body <- parseLineExpression env
                            rest <- many (do
                                expectToken TokenPipe "'|'"
                                c <- expressionParser env
                                expectToken TokenEquals "'='"
                                b <- parseLineExpression env
                                pure (GuardedRhs [BoolGuard c] b))
                            pure (GuardedRhs [BoolGuard cond] body : rest)
                        Nothing -> do
                            expectToken TokenEquals "'='"
                            body <- parseLineExpression env
                            pure [GuardedRhs [] body]
            let declaredType = case mResultType of
                    Nothing -> Nothing
                    Just result -> Just (foldr (\(n, ty) rest -> Pi Explicit n ty rest) result mTypedTypes)
            wheres <- parseOptionalWhere env
            let clause = Clause name patterns guarded wheres
            pure (case declaredType of
                Just ty -> FunctionDefinition isPartial name (Just ty) [clause]
                Nothing -> FunctionClause clause)

parseLineExpression :: FixityEnv -> Parser Expression
parseLineExpression = Expr.parseLineExpression expressionParser

parseEvaluation :: FixityEnv -> Parser Statement
parseEvaluation env = Evaluation <$> expressionParser env

parseOtherwiseDefinition :: FixityEnv -> Parser Statement
parseOtherwiseDefinition env = do
    expectToken TokenKeywordOtherwise "'otherwise'"
    expectToken TokenEquals "'='"
    body <- parseLineExpression env
    pure (Definition False (Identifier "otherwise") Nothing body)

statementParser :: FixityEnv -> Parser Statement
statementParser env = do
    nextTok <- peekToken
    case nextTok of
        Just TokenKeywordModule -> parseModuleHeader
        Just TokenKeywordImport -> parseImportStatement
        Just TokenKeywordClass -> parseClassDeclaration env
        Just TokenKeywordInstance -> parseInstanceDeclaration env
        Just TokenKeywordData -> parseDataDeclaration env
        Just TokenKeywordTypeDecl -> parseTypeAlias env
        Just TokenKeywordOtherwise -> parseOtherwiseDefinition env
        Just TokenKeywordRecord -> parseRecordDeclaration env
        Just TokenKeywordPartial -> do
            _ <- consumeToken
            next <- peekToken
            case next of
                _ -> parseFunctionEquation env True
        Just TokenKeywordInfixL -> parseFixityDeclaration env
        Just TokenKeywordInfixR -> parseFixityDeclaration env
        Just TokenKeywordInfix -> parseFixityDeclaration env
        Just (TokenIdentifier _) -> parseFunctionEquation env False <|> parseEvaluation env
        Just (TokenOperator _) -> parseFunctionEquation env False <|> parseEvaluation env
        Just TokenLeftParen -> parseFunctionEquation env False <|> parseEvaluation env
        _ -> parseEvaluation env

runCompleteParser :: Parser a -> [PosToken] -> Either ParseError a
runCompleteParser parser tokens =
    case runParser parser tokens of
        Right (result, []) -> Right result
        Right (_, PosToken pos unconsumed : _) -> Left (UnexpectedToken unconsumed pos)
        Left err -> Left err

parseExpression :: Text -> Either ParseError Expression
parseExpression = parseExpressionWith defaultFixityEnv

parseExpressionWith :: FixityEnv -> Text -> Either ParseError Expression
parseExpressionWith env input = do
    tokens <- case tokenize input of
        Left lexErr -> Left (ErrorLexical lexErr)
        Right toks -> Right (insertLayout toks)
    expr <- runCompleteParser (expressionParser env) tokens
    pure (normalizePatterns expr)

parseStatement :: Text -> Either ParseError Statement
parseStatement = parseStatementWith defaultFixityEnv

parseStatementWith :: FixityEnv -> Text -> Either ParseError Statement
parseStatementWith env input = do
    statements <- parseProgramWith env input
    case statements of
        [statement] -> Right statement
        _ -> Left (UnexpectedEndOfInput Nothing)

parseProgram :: Text -> Either ParseError [Statement]
parseProgram = parseProgramWith defaultFixityEnv

parseProgramWith :: FixityEnv -> Text -> Either ParseError [Statement]
parseProgramWith env input = do
    tokens <- case tokenize input of
        Left lexErr -> Left (ErrorLexical lexErr)
        Right toks -> Right (insertLayout toks)
    stmts <- groupStatements <$> parseAll env tokens
    pure (map normalizeStatement stmts)
  where
    parseAll :: FixityEnv -> [PosToken] -> Either ParseError [Statement]
    parseAll _ [] = Right []
    parseAll e toks@(PosToken pos t : _) = do
        (stmt, rest) <- runParser (statementParser e) toks
        if length rest == length toks
            then Left (UnexpectedToken t pos)
            else case stmt of
                FixityDeclaration assoc prec ops ->
                    let e' = foldr (\op ex -> Map.insert op (Fixity assoc prec) ex) e ops
                     in (stmt :) <$> parseAll e' rest
                _ -> (stmt :) <$> parseAll e rest

renderParseError :: ParseError -> Text
renderParseError = renderParseErrorWithSource Nothing Nothing

renderParseErrorWithSource :: Maybe FilePath -> Maybe Text -> ParseError -> Text
renderParseErrorWithSource mFile mSource err = case err of
    ErrorLexical lexErr -> case mSource of
        Just src ->
            let pos = case lexErr of
                    UnexpectedCharacter p _ -> p
                    UnterminatedBlockComment p -> p
                    UnterminatedString p -> p
                    InvalidEscape p _ -> p
                    InvalidCharLiteral p -> p
                msg = renderLexError lexErr
             in formatSourceSnippet mFile src (SourceSpan pos pos) msg
        Nothing -> renderLexError lexErr
    UnexpectedEndOfInput mPos ->
        let loc = formatLoc mFile mPos
         in loc <> "Syntax error: Unexpected end of input."
    ExpectedToken expected found pos ->
        let msg = "Syntax error: Expected " <> expected <> ", but found " <> prettyToken found
         in case mSource of
                Just src -> formatSourceSnippet mFile src (SourceSpan pos pos) msg
                Nothing -> formatLoc mFile (Just pos) <> msg
    UnexpectedToken token pos ->
        let msg = "Syntax error: Unexpected token " <> prettyToken token
         in case mSource of
                Just src -> formatSourceSnippet mFile src (SourceSpan pos pos) msg
                Nothing -> formatLoc mFile (Just pos) <> msg
  where
    formatLoc (Just fp) (Just pos) =
        Text.pack fp <> ":" <> Text.pack (show (posLine pos)) <> ":" <> Text.pack (show (posColumn pos)) <> ": "
    formatLoc Nothing (Just pos) =
        "Line " <> Text.pack (show (posLine pos)) <> ", col " <> Text.pack (show (posColumn pos)) <> ": "
    formatLoc (Just fp) Nothing = Text.pack fp <> ": "
    formatLoc Nothing Nothing = ""
