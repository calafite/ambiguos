{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-16
-- modified: 2026-12-23

module Parser.Decl
    ( groupStatements
    , statementParser
    , parseOptionalWhere
    ) where

import AST (Associativity (..), Clause (..), Expression (..), GuardedRhs (..), Identifier (..), ImportSpec (..), Pattern (..), RecordField (..), Statement (..), UniverseLevel (..), Visibility (..))
import Control.Applicative (Alternative (..), many, optional)
import Data.Char (isAlpha, isLower, isUpper)
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Set as Set
import Lexer (PosToken (..), SourcePos (..), Token (..), isConstructorOperator)
import Parser.Expr (expressionParser, parseApplication, parseAtomicExpression)
import qualified Parser.Expr as Expr
import Parser.Monad
    ( FixityEnv
    , ParseError (..)
    , Parser
    , blockItems
    , blockItems1
    , committed
    , consumeToken
    , continuesStatement
    , expectToken
    , expected
    , expectedAt
    , optionalSemicolon
    , parseFailure
    , parseIdentifier
    , parseParenOp
    , peekPosToken
    , peekSecondToken
    , peekToken
    , separatedBy
    )
import Parser.Normalize (normalizeTypeSugar)
import Parser.Pattern (parseCasePattern, parseOperandPattern)
import Substitution (freeVariables)

groupStatements :: [Statement] -> [Statement]
groupStatements [] = []
groupStatements (TypeSignature name sig : rest) =
    let (clauses, remaining) = span matching rest
        cs = [c | FunctionClause c <- clauses]
     in if null cs
            then TypeSignature name sig : groupStatements rest
            else FunctionDefinition False name (Just sig) cs : groupStatements remaining
  where
    matching (FunctionClause (Clause n _ _ _)) = n == name
    matching _ = False
groupStatements (FunctionClause c@(Clause name _ _ _) : rest) =
    let (matching, remaining) = span isMatching rest
     in FunctionDefinition False name Nothing (c : [cl | FunctionClause cl <- matching]) : groupStatements remaining
  where
    isMatching (FunctionClause (Clause n _ _ _)) = n == name
    isMatching _ = False
groupStatements (FunctionDefinition partial name mty clauses : rest) =
    let (matching, remaining) = span isMatching rest
        (extraPartials, extraClauses) = unzip (map extractClause matching)
        anyPartial = partial || or extraPartials
     in FunctionDefinition anyPartial name mty (clauses ++ concat extraClauses) : groupStatements remaining
  where
    isMatching (FunctionClause (Clause n _ _ _)) = n == name
    isMatching (FunctionDefinition _ n Nothing _) = n == name
    isMatching _ = False
    extractClause (FunctionClause cl) = (False, [cl])
    extractClause (FunctionDefinition p _ _ cls) = (p, cls)
    extractClause _ = (False, [])
groupStatements (stmt : rest) = stmt : groupStatements rest

parseDataParameter :: FixityEnv -> Parser [(Visibility, Identifier, Expression)]
parseDataParameter env = parseExplicit <|> parseImplicit
  where
    -- Once @(names ::@ is read the group can only be a typed parameter (a
    -- parenthesised instance constraint has no @::@), so the rest is committed.
    parseExplicit = do
        expectToken TokenLeftParen "'('"
        names <- some parseIdentifier
        expectToken TokenDoubleColon "'::'"
        committed $ do
            ty <- expressionParser env
            expectToken TokenRightParen "')'"
            pure [(Explicit, n, ty) | n <- names]
    parseImplicit = do
        expectToken TokenLeftBrace "'{'"
        names <- some parseIdentifier
        expectToken TokenDoubleColon "'::'"
        committed $ do
            ty <- expressionParser env
            expectToken TokenRightBrace "'}'"
            pure [(Implicit, n, ty) | n <- names]

parseConstructorDecl :: FixityEnv -> Parser (Identifier, Expression)
parseConstructorDecl env = do
    cName <- parseIdentifier <|> parseEmptyListCon
    expectToken TokenDoubleColon "'::'"
    cType <- committed (expressionParser env)
    pure (cName, cType)
  where
    parseEmptyListCon =
        expectToken TokenLeftBracket "'['"
            *> expectToken TokenRightBracket "']'"
            *> pure (Identifier "[]")

parseRecordField :: FixityEnv -> Parser RecordField
parseRecordField env = do
    name <- parseIdentifier
    expectToken TokenDoubleColon "'::'"
    ty <- committed (expressionParser env)
    pure (RecordField name ty)

parseRecordDeclaration :: FixityEnv -> Parser Statement
parseRecordDeclaration env = do
    expectToken TokenKeywordRecord "'record'"
    committed (parseRecordDeclarationRest env)

parseRecordDeclarationRest :: FixityEnv -> Parser Statement
parseRecordDeclarationRest env = do
    name <- parseIdentifier
    paramGroups <- many (parseDataParameter env <|> parseSimpleDataParameter)
    expectToken TokenDoubleColon "'::'"
    univ <- expressionParser env
    expectToken TokenKeywordWhere "'where'"
    expectToken TokenLeftBrace "'{'"
    optionalSemicolon
    mExplicitConstructor <- optional parseConstructorClause
    fields <- blockItems1 "a record field" (parseRecordField env)
    expectToken TokenRightBrace "'}'"
    derived <- parseDerivingClause
    let allParams = concat paramGroups
        conName = maybe (Identifier ("mk" <> unIdentifier name)) id mExplicitConstructor
    pure (RecordDeclaration name allParams univ fields (Just conName) derived)
  where
    parseSimpleDataParameter = do
        p <- parseIdentifier
        pure [(Explicit, p, Universe TypeLevel)]

    parseConstructorClause = do
        ident <- parseIdentifier
        if ident == Identifier "constructor"
            then parseIdentifier
            else empty

parseClassDeclaration :: FixityEnv -> Parser Statement
parseClassDeclaration env = do
    expectToken TokenKeywordClass "'class'"
    committed (parseClassDeclarationRest env)

parseClassDeclarationRest :: FixityEnv -> Parser Statement
parseClassDeclarationRest env = do
    superclasses <- parseSuperclasses
    name <- parseIdentifier
    params <- many (parseClassTypedParameter <|> parseClassSimpleParameter)
    expectToken TokenKeywordWhere "'where'"
    expectToken TokenLeftBrace "'{'"
    methods <- blockItems1 "a class method" parseMethod
    expectToken TokenRightBrace "'}'"
    pure (ClassDeclaration name (map normalizeTypeSugar superclasses) (concat params) (Universe TypeLevel)
        [RecordField method (normalizeTypeSugar methodType) | (method, methodType, _) <- methods]
        [(method, [Clause method [] [GuardedRhs [] body] [] | Just body <- [defaultBody]]) | (method, _, defaultBody) <- methods])
  where
    parseSuperclasses =
        (trySuperclasses <* expectToken TokenFatArrow "'=>'") <|> pure []
    trySuperclasses = parseParenSuperclasses <|> separatedBy (parseApplication env) TokenComma "','"
    parseParenSuperclasses = do
        expectToken TokenLeftParen "'('"
        constraints <- separatedBy (parseApplication env) TokenComma "','"
        expectToken TokenRightParen "')'"
        pure constraints
    parseMethod = do
        mName <- parseIdentifier
        expectToken TokenDoubleColon "'::'"
        mType <- parseLineExpression env
        defaultBody <- optional (expectToken TokenEquals "'='" *> committed (expressionParser env))
        pure (mName, mType, defaultBody)
    parseClassTypedParameter =
        map (\(vis, p, ty) -> (vis, p, Just ty)) <$> parseDataParameter env
    parseClassSimpleParameter = do
        p <- parseIdentifier
        pure [(Explicit, p, Nothing)]

parseInstanceDeclaration :: FixityEnv -> Parser Statement
parseInstanceDeclaration env = do
    expectToken TokenKeywordInstance "'instance'"
    committed (parseInstanceDeclarationRest env)

parseInstanceDeclarationRest :: FixityEnv -> Parser Statement
parseInstanceDeclarationRest env = do
    paramGroups <- many (parseDataParameter env)
    firstType <- parseApplication env
    (rawConstraints, instanceClassType) <- parseConstraints [] firstType
    (className, rawTargetType) <- case splitTypeApplication instanceClassType of
        (Variable name, (_, target) : _) -> pure (name, target)
        _ -> expected "a class applied to an instance type"
    expectToken TokenKeywordWhere "'where'"
    expectToken TokenLeftBrace "'{'"
    methods <- blockItems1 "an instance method" parseMethod
    expectToken TokenRightBrace "'}'"
    let constraints = map normalizeTypeSugar (concatMap unpackConstraints rawConstraints)
        targetType = normalizeTypeSugar rawTargetType
        declaredParams = concat paramGroups
        boundNames = Set.fromList [name | (_, name, _) <- declaredParams]
        inferredParams =
            [ (Implicit, name, Universe TypeLevel)
            | name@(Identifier text) <- Set.toList (Set.unions (map freeVariables constraints ++ [freeVariables targetType]))
            , maybe False (isLower . fst) (Text.uncons text)
            , Set.notMember name boundNames
            ]
        classType = Application Explicit (Variable className) targetType
        constrainedType =
            foldr
                (\(idx, constraint) rest -> Pi Instance (Identifier ("_inst_" <> Text.pack (show idx))) constraint rest)
                classType
                (zip [0 :: Int ..] constraints)
        storedHeadType
            | null constraints = targetType
            | otherwise = constrainedType
    pure (InstanceDeclaration className (declaredParams ++ inferredParams) storedHeadType (groupMethods methods))
  where
    unpackConstraints (Located _ inner) = unpackConstraints inner
    unpackConstraints (Tuple cs) = cs
    unpackConstraints other = [other]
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

    parseMethod = do
        (name, pats) <- parsePrefixMethodLhs <|> parseInfixLhs env
        expectToken TokenEquals "'='"
        body <- committed (parseLineExpression env)
        pure (name, Clause name pats [GuardedRhs [] body] [])
    parsePrefixMethodLhs = do
        name <- parseIdentifier
        (pats, _) <- parseEquationLhs env
        pure (name, pats)

    groupMethods [] = []
    groupMethods ((name, clause) : rest) =
        let (matching, remaining) = span ((== name) . fst) rest
         in (name, clause : map snd matching) : groupMethods remaining

parseModulePath :: Parser [Identifier]
parseModulePath = do
    first <- parseIdentifier
    rest <- many (expectToken TokenDot "'.'" *> parseIdentifier)
    -- The lexer reads a dotted module path as one qualified identifier.
    pure (concatMap (map Identifier . Text.splitOn "." . unIdentifier) (first : rest))

parseModuleHeader :: Parser Statement
parseModuleHeader = do
    expectToken TokenKeywordModule "'module'"
    ModuleHeader <$> parseModulePath

parseImportStatement :: Parser Statement
parseImportStatement = do
    expectToken TokenKeywordImport "'import'"
    qualifiedImport <- (True <$ expectToken TokenKeywordQualified "'qualified'") <|> pure False
    path <- parseModulePath
    alias <- parseImportAlias
    importList <- parseImportSpec
    pure (ImportStmt qualifiedImport path importList alias)
  where
    -- An indented 'as' commits to an alias, which must be a name on the same
    -- statement: @import M as@ followed by a new statement is reported at the
    -- statement instead of taking its first word as the alias.
    parseImportAlias = do
        mNext <- peekPosToken
        case mNext of
            Just (PosToken pos TokenKeywordAs) | posColumn pos > 1 -> do
                _ <- consumeToken
                committed $ do
                    mAlias <- peekPosToken
                    case mAlias of
                        Just (PosToken aliasPos (TokenIdentifier aliasName))
                            | posColumn aliasPos > 1 -> Just aliasName <$ consumeToken
                        _ -> expected "a module alias after 'as'"
            _ -> pure Nothing
    -- Once an indented 'hiding' or '(' follows the module path the import list
    -- is committed: a malformed list is reported where it goes wrong instead of
    -- being backtracked into a spurious top-level expression statement.
    parseImportSpec = do
        mNext <- peekPosToken
        case mNext of
            Just (PosToken pos TokenKeywordHiding) | posColumn pos > 1 -> do
                _ <- consumeToken
                committed $ do
                    expectToken TokenLeftParen "'('"
                    Just . ImportHiding <$> parseImportNames
            Just (PosToken pos TokenLeftParen) | posColumn pos > 1 -> do
                _ <- consumeToken
                committed (Just . ImportSelective <$> parseImportNames)
            _ -> pure Nothing

-- | The names of an import list, after its opening parenthesis. The canonical
-- form is Haskell's: @()@, or comma-separated names with an optional trailing
-- comma. The older space-separated form @(a b)@ is still accepted, but a list
-- must use one separator throughout. Every token of the list must be indented,
-- so a column-1 token still always begins a new statement.
parseImportNames :: Parser [Identifier]
parseImportNames = do
    next <- importListToken "an imported name or ')'"
    case next of
        TokenRightParen -> [] <$ consumeToken
        _ -> do
            first <- importName "an imported name or ')'"
            separator <- importListToken "',' or ')'"
            case separator of
                TokenComma -> consumeToken *> commaSeparated [first]
                _ -> spaceSeparated [first]
  where
    commaSeparated accumulated = do
        next <- importListToken "an imported name or ')'"
        case next of
            TokenRightParen -> reverse accumulated <$ consumeToken
            _ -> do
                name <- importName "an imported name or ')' after ','"
                separator <- importListToken "',' or ')'"
                case separator of
                    TokenComma -> consumeToken *> commaSeparated (name : accumulated)
                    TokenRightParen -> reverse (name : accumulated) <$ consumeToken
                    _ -> importListError "',' or ')' (an import list separated by commas must use commas throughout)"
    spaceSeparated accumulated = do
        next <- importListToken "an imported name or ')'"
        case next of
            TokenRightParen -> reverse accumulated <$ consumeToken
            TokenComma -> importListError "an imported name or ')' (an import list separated by spaces cannot also use commas; use commas throughout)"
            _ -> do
                name <- importName "an imported name or ')'"
                spaceSeparated (name : accumulated)
    importName description = do
        next <- importListToken description
        case next of
            TokenIdentifier _ -> parseIdentifier
            TokenOperator _ -> parseIdentifier
            TokenLeftParen -> parseParenOp
            _ -> importListError description
    importListError = expected

-- | Peek at the next token of an import list, rejecting a token in column 1:
-- it begins a new statement, so the list was left unterminated.
importListToken :: Text -> Parser Token
importListToken description = do
    mNext <- peekPosToken
    case mNext of
        Just pt
            | posColumn (tokenPos pt) > 1 -> pure (tokenValue pt)
            | otherwise -> parseFailure (expectedAt (description <> " (an import list continued on a new line must be indented)") pt)
        Nothing -> parseFailure (UnexpectedEndOfInput Nothing)

parseDataDeclaration :: FixityEnv -> Parser Statement
parseDataDeclaration env = do
    expectToken TokenKeywordData "'data'"
    committed (parseDataDeclarationRest env)

parseDataDeclarationRest :: FixityEnv -> Parser Statement
parseDataDeclarationRest env = do
    name <- parseIdentifier
    paramGroups <- many (parseDataParameter env <|> parseSimpleDataParameter)
    let params = concat paramGroups
        resultType = foldl (Application Explicit) (Variable name)
            [Variable p | (_, p, _) <- params]
    mModern <- optional (expectToken TokenEquals "'='")
    case mModern of
        Just () -> do
            constrs <- parseSimpleConstructors resultType
            derived <- parseDerivingClause
            pure (DataDeclaration name params (Universe TypeLevel) constrs derived)
        Nothing -> do
            expectToken TokenDoubleColon "'::'"
            univ <- expressionParser env
            expectToken TokenKeywordWhere "'where'"
            -- Layout always opens a block after 'where', so the constructors
            -- are braced.
            constrs <- parseBraced
            derived <- parseDerivingClause
            pure (DataDeclaration name params univ constrs derived)
  where
    parseSimpleDataParameter = do
        p <- parseIdentifier
        pure [(Explicit, p, Universe TypeLevel)]

    parseSimpleConstructors resultType = do
        first <- parseSimpleConstructor resultType
        rest <- many (expectToken TokenPipe "'|'" *> committed (parseSimpleConstructor resultType))
        pure (first : rest)

    -- A constructor applied prefix (@Cons a (L a)@, @(:>) a (L a)@) or an
    -- infix constructor operator between two argument types (@a :> L a@).
    parseSimpleConstructor resultType = do
        start <- peekPosToken
        let startLine = maybe 0 (posLine . tokenPos) start
        (con, args) <- parseInfixConstructor startLine <|> parsePrefixConstructor startLine
        let argTypes = zipWith (\i ty -> (Explicit, Identifier ("arg" <> Text.pack (show i)), ty)) [0 :: Int ..] args
            conType = foldr (\(_, p, ty) body -> Pi Explicit p ty body) resultType argTypes
        pure (con, conType)

    parsePrefixConstructor startLine = do
        start <- peekPosToken
        con <- parseIdentifier <|> parseListConstructor
        case start of
            Just startToken
                | symbolicName con && not (isConstructorOperator con) ->
                    committed (parseFailure (expectedAt "a constructor (a constructor operator must start with ':')" startToken))
            _ -> pure ()
        args <- many (parseAtomicExpressionForData startLine)
        pure (con, args)

    parseInfixConstructor startLine = do
        leftType <- parseDataOperand startLine
        next <- peekToken
        op <- case next of
            Just TokenColon -> pure (Identifier ":")
            Just (TokenOperator op) | isConstructorOperator op -> pure op
            _ -> empty
        _ <- consumeToken
        rightType <- committed (parseDataOperand startLine)
        pure (op, [leftType, rightType])

    -- An argument type of an infix constructor: an application of atoms.
    parseDataOperand startLine = do
        headType <- parseAtomicExpressionForData startLine
        argTypes <- many (parseAtomicExpressionForData startLine)
        pure (foldl (Application Explicit) headType argTypes)

    symbolicName (Identifier text) = case Text.uncons text of
        Just (c, _) -> not (isAlpha c || c == '_' || c == '[')
        Nothing -> False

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
            Just token | isDerivingKeyword token -> empty
            _ -> parseAtomicExpression env

    parseBraced = do
        expectToken TokenLeftBrace "'{'"
        constructors <- blockItems (parseConstructorDecl env)
        expectToken TokenRightBrace "'}'"
        pure constructors

-- | @deriving@ is a keyword only where a deriving clause may stand: after
-- the constructors of a data declaration or the fields of a record.
isDerivingKeyword :: Token -> Bool
isDerivingKeyword token = token == TokenIdentifier (Identifier "deriving")

-- | An optional @deriving C@ or @deriving (C1, C2)@ clause continuing the
-- current declaration.
parseDerivingClause :: Parser [Identifier]
parseDerivingClause = do
    mNext <- peekPosToken
    case mNext of
        Just (PosToken position token)
            | posColumn position > 1 && isDerivingKeyword token -> do
                _ <- consumeToken
                committed (parseClassList <|> fmap pure parseClassName)
        _ -> pure []
  where
    parseClassName = parseNamedClass <|> expected "a class name"
    parseNamedClass = do
        mNext <- peekToken
        case mNext of
            Just (TokenIdentifier name) -> consumeToken *> pure name
            _ -> empty
    parseClassList = do
        expectToken TokenLeftParen "'('"
        closesEmpty <- peekToken
        case closesEmpty of
            Just TokenRightParen -> consumeToken *> pure []
            _ -> do
                names <- separatedBy parseClassName TokenComma "','"
                expectToken TokenRightParen "')'"
                pure names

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
        pure [(Explicit, p, Universe TypeLevel)]

parseEquationLhs :: FixityEnv -> Parser ([Pattern], [(Identifier, Expression)])
parseEquationLhs env = parseLhs [] []
  where
    parseLhs pats typed = do
        next <- peekToken
        case next of
            Just TokenEquals -> pure (pats, typed)
            Just TokenDoubleColon -> pure (pats, typed)
            Just TokenPipe -> pure (pats, typed)
            Just TokenSemicolon -> expected "'='"
            Just TokenRightBrace -> expected "'='"
            Nothing -> expected "'='"
            _ -> do
                (newPats, newTyped) <- parseTypedGroup <|> do
                    p <- equationPattern
                    pure ([p], [])
                parseLhs (pats ++ newPats) (typed ++ newTyped)
    equationPattern = normalize <$> parseEquationPattern
    parseEquationPattern = do
        next <- peekPosToken
        case next of
            Just (PosToken _ TokenKeywordRefl) ->
                consumeToken *> pure (PatCon (Identifier "Refl") [])
            Just (PosToken _ (TokenIdentifier n@(Identifier name))) -> do
                following <- peekSecondToken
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
    committed $ do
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
        Just () -> committed $ do
            expectToken TokenLeftBrace "'{'"
            statements <- blockItems (localDeclarationParser env)
            expectToken TokenRightBrace "'}'"
            pure (groupStatements statements)

parseFunctionEquation :: FixityEnv -> Bool -> Parser Statement
parseFunctionEquation env isPartial = do
    name <- parseIdentifier
    next <- peekToken
    case next of
        -- @name ::@ is always a type signature.
        Just TokenDoubleColon -> consumeToken *> committed (parseSignatureRest env isPartial name)
        _ -> parseEquationRest env isPartial name

parseSignatureRest :: FixityEnv -> Bool -> Identifier -> Parser Statement
parseSignatureRest env isPartial name = do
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

-- | The equation after its name. Up to its @=@ or first guard @|@ it may
-- still be an expression statement (@f x@, @f x :: Int@, @f (x :: T, y)@), so
-- only the right-hand side is committed.
parseEquationRest :: FixityEnv -> Bool -> Identifier -> Parser Statement
parseEquationRest env isPartial name = do
    (patterns, mTypedTypes) <- parseEquationLhs env
    mResultType <- optional (expectToken TokenDoubleColon "'::'" *> expressionParser env)
    parseEquationRhs env isPartial name patterns mTypedTypes mResultType

-- | An equation defining an operator infix: @a <-> b = ...@, or applied to
-- more arguments, @(a <-> b) c = ...@. Like a prefix equation it may still be
-- an expression statement (@a <-> b@) up to its @=@ or first guard @|@.
parseInfixEquation :: FixityEnv -> Bool -> Parser Statement
parseInfixEquation env isPartial = do
    (name, patterns) <- parseInfixLhs env
    parseEquationRhs env isPartial name patterns [] Nothing

-- | The left-hand side of an infix definition: the operator and its argument
-- patterns. The operator is any operator but a constructor operator (@:@,
-- @:>@): @x : xs = ...@ would be a pattern binding, not a definition of @:@.
-- Operands are patterns without infix constructor operators, so
-- @(x : xs) +++ ys@ needs its parentheses. A prefix equation is tried first,
-- so @f -1 = ...@ stays an equation of @f@ with a negative literal pattern.
parseInfixLhs :: FixityEnv -> Parser (Identifier, [Pattern])
parseInfixLhs env = parseParenthesisedLhs <|> parseBareLhs
  where
    parseBareLhs = do
        left <- parseOperandPattern
        operator <- parseDefinedOperator
        right <- parseOperandPattern
        pure (operator, [left, right])
    parseParenthesisedLhs = do
        expectToken TokenLeftParen "'('"
        (operator, operands) <- parseBareLhs
        expectToken TokenRightParen "')'"
        (more, _) <- parseEquationLhs env
        pure (operator, operands ++ more)
    parseDefinedOperator = do
        mToken <- peekToken
        case mToken of
            Just (TokenOperator operator)
                | not (isConstructorOperator operator) -> operator <$ consumeToken
            -- Where no operator follows the first pattern, a prefix equation
            -- would have expected its '=' (and reports the same position).
            _ -> expected "'='"

-- | The right-hand side of an equation after its left-hand side: a body after
-- @=@ or guarded bodies after @|@, then an optional @where@ block.
parseEquationRhs :: FixityEnv -> Bool -> Identifier -> [Pattern] -> [(Identifier, Expression)] -> Maybe Expression -> Parser Statement
parseEquationRhs env isPartial name patterns mTypedTypes mResultType = do
    mPipe <- optional (expectToken TokenPipe "'|'")
    guarded <- case mPipe of
        Just () -> committed $ do
            first <- guardedBody
            rest <- many (expectToken TokenPipe "'|'" *> committed guardedBody)
            pure (first : rest)
        Nothing -> do
            expectToken TokenEquals "'='"
            body <- committed (parseLineExpression env)
            pure [GuardedRhs [] body]
    let declaredType = case mResultType of
            Nothing -> Nothing
            Just result -> Just (foldr (\(n, ty) rest -> Pi Explicit n ty rest) result mTypedTypes)
    wheres <- parseOptionalWhere env
    let clause = Clause name patterns guarded wheres
    pure (case declaredType of
        Just ty -> FunctionDefinition isPartial name (Just ty) [clause]
        Nothing
            | isPartial -> FunctionDefinition True name Nothing [clause]
            | otherwise -> FunctionClause clause)
  where
    -- @guard, ... = body@ after a @|@: conditions and pattern guards.
    guardedBody = do
        guards <- Expr.parseGuards (expressionParser env)
        expectToken TokenEquals "'='"
        GuardedRhs guards <$> parseLineExpression env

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
statementParser env = declarationParser env (Just (parseEvaluation env))

-- | A declaration in a @where@ block. Unlike at top level an expression is not
-- a statement there, so a malformed equation is reported as such.
localDeclarationParser :: FixityEnv -> Parser Statement
localDeclarationParser env = declarationParser env Nothing

-- | A statement, given the fallback for one that does not start with a
-- keyword and is not an equation (an expression statement at top level).
-- An equation and an expression statement share their first tokens (@f x@,
-- @f x :: Int@), so the equation is tried first; it commits once its @=@,
-- first guard or @name ::@ signature is read.
declarationParser :: FixityEnv -> Maybe (Parser Statement) -> Parser Statement
declarationParser env fallback = do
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
            parseFunctionEquation env True <|> parseInfixEquation env True
        Just TokenKeywordInfixL -> parseFixityDeclaration env
        Just TokenKeywordInfixR -> parseFixityDeclaration env
        Just TokenKeywordInfix -> parseFixityDeclaration env
        Just (TokenIdentifier _) -> equationOrFallback
        Just (TokenOperator _) -> equationOrFallback
        Just TokenLeftParen -> equationOrFallback
        Just TokenLeftBracket -> infixEquationOrFallback
        Just (TokenHole _) -> infixEquationOrFallback
        Just TokenUnderscore -> infixEquationOrFallback
        Just (TokenNatural _) -> infixEquationOrFallback
        Just (TokenFloat _) -> infixEquationOrFallback
        Just (TokenChar _) -> infixEquationOrFallback
        Just (TokenString _) -> infixEquationOrFallback
        Just TokenKeywordRefl -> infixEquationOrFallback
        _ -> maybe (parseFunctionEquation env False) id fallback
  where
    equationOrFallback = maybe id (flip (<|>)) fallback (parseFunctionEquation env False <|> parseInfixEquation env False)
    infixEquationOrFallback = maybe id (flip (<|>)) fallback (parseInfixEquation env False)

-- | @infixl 6 +, -@: an associativity, a precedence and the operators, bare
-- or parenthesised. As in an import list, the operators are separated by
-- commas (Haskell's form) or by spaces, one separator throughout. Every token
-- after the keyword must be indented, so a column-1 token always begins a
-- new statement.
parseFixityDeclaration :: FixityEnv -> Parser Statement
parseFixityDeclaration _ = do
    associativity <-
        (AssocLeft <$ expectToken TokenKeywordInfixL "'infixl'")
            <|> (AssocRight <$ expectToken TokenKeywordInfixR "'infixr'")
            <|> (AssocNone <$ expectToken TokenKeywordInfix "'infix'")
    mToken <- peekPosToken
    case mToken of
        Just (PosToken _ (TokenNatural precedence)) -> do
            _ <- consumeToken
            firstOperator <- fixityOperator "an operator"
            separator <- optional (continuesStatement *> expectToken TokenComma "','")
            operators <- committed $ case separator of
                Just () -> commaSeparated
                Nothing -> spaceSeparated
            pure (FixityDeclaration associativity (fromInteger precedence) (firstOperator : operators))
        _ -> expected "a precedence"
  where
    commaSeparated = do
        operator <- fixityOperator "an operator after ','"
        next <- nextInStatement
        case next of
            Just TokenComma -> consumeToken *> ((operator :) <$> commaSeparated)
            Just token
                | startsFixityOperator token ->
                    expected "',' (a fixity declaration separated by commas must use commas throughout)"
            _ -> pure [operator]
    spaceSeparated = do
        operators <- many (continuesStatement *> parseFixityOperator)
        next <- nextInStatement
        case next of
            Just TokenComma ->
                expected "an operator (a fixity declaration separated by spaces cannot also use commas; use commas throughout)"
            _ -> pure operators
    nextInStatement = (continuesStatement *> peekToken) <|> pure Nothing
    startsFixityOperator token = case token of
        TokenOperator _ -> True
        TokenLeftParen -> True
        _ -> False
    fixityOperator description = (continuesStatement *> parseFixityOperator) <|> expected description
    parseFixityOperator = parseParenOp <|> do
        mToken <- peekPosToken
        case mToken of
            Just (PosToken _ (TokenOperator operator)) -> consumeToken *> pure operator
            _ -> empty
