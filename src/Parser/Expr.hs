{-# LANGUAGE OverloadedStrings #-}

module Parser.Expr
    ( parseIdentifier
    , parseParenOp
    , parseLineExpression
    , expressionParser
    , parseAtomicExpression
    , parseApplication
    , negationOperation
    , parseGuards
    ) where

import AST (Associativity (..), CaseBranch (..), Expression (..), Fixity (..), Guard (..), GuardedRhs (..), Identifier (..), Literal (..), Pattern (..), PrimOp (..), PrimType (..), UniverseLevel (..), Visibility (..), recordUpdateBinder)
import Control.Applicative (Alternative (..), many, optional)
import Data.Char (isAlpha, isUpper)
import qualified Data.Set as Set
import qualified Data.Text as Text
import Lexer (PosToken (..), SourcePos (..), Token (..))
import Parser.Monad
    ( FixityEnv
    , ParseError (..)
    , Parser
    , blockItems
    , committed
    , consumeToken
    , expectToken
    , expected
    , fixityOf
    , optionalSemicolon
    , parseFailure
    , parseIdentifier
    , parseParenOp
    , peekPosToken
    , peekSecondToken
    , peekToken
    , separatedBy
    , unexpectedToken
    , withSpan
    , withTokenPrefix
    )
import {-# SOURCE #-} Parser.Decl (parseOptionalWhere)
import Parser.Normalize (normalizePattern)
import Parser.Pattern (parseCasePattern)
import Substitution (freeVariables, freshIdentifier, patternBindings)

parseListElements :: FixityEnv -> Parser [Expression]
parseListElements env = separatedBy (expressionParser env) TokenComma "','"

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

-- | An atomic expression, followed by any field projections @.field@ and
-- record braces (record literals, punning and functional updates) that apply
-- to it, in any order: @a.b.c@, @r.origin { px = 1 }@, @r { px = 1 }.py@.
--
-- Like Haskell's @OverloadedRecordDot@ and record update, both bind more
-- tightly than application, so @f p.px@ is @f (p.px)@ and
-- @f r.origin { px = 1 }@ is @f (r.origin { px = 1 })@. The lexer makes a
-- @.@ a projection only when nothing separates it from the expression before
-- it and the field after it (@f . g@ is composition), and it reads a
-- capitalised @R.x@ as one qualified name.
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
                    pure (Universe (UFixed (fromInteger n)))
                _ -> pure (Universe (UFixed (-1)))
        Just (PosToken _ TokenKeywordId) -> Identity <$ consumeToken
        Just (PosToken _ TokenKeywordRefl) -> Reflexivity <$ consumeToken
        Just (PosToken _ TokenKeywordJ) -> J <$ consumeToken
        Just (PosToken _ TokenKeywordVoid) -> VoidType <$ consumeToken
        Just (PosToken _ TokenKeywordAbort) -> Abort <$ consumeToken
        Just (PosToken _ TokenKeywordByRun) -> consumeToken *> (ByRun <$> parseAtomicExpression env)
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
        Just (PosToken _ TokenUnderscore) -> Hole Nothing <$ consumeToken
        Just (PosToken _ (TokenIdentifier ident)) -> Variable ident <$ consumeToken
        Just (PosToken _ TokenLeftBracket) -> parseListLiteral env
        Just (PosToken _ TokenLeftParen) -> consumeToken *> parseParenthesised env
        Just pt -> parseFailure (unexpectedToken pt)
        Nothing -> parseFailure (UnexpectedEndOfInput Nothing)

-- | The rest of a parenthesised form after its @(@: the unit value @()@, a
-- prefix operator @(op)@, a negation @(- e)@, a right section @(op e)@, a
-- left section @(e op)@, a tuple, or a parenthesised expression.
--
-- Sections follow Haskell: @(op e)@ means @\\y -> y op e@ and @(e op)@ means
-- @\\y -> e op y@ (with a fresh @y@), and the operand must bind at least as
-- tightly as the operator, so that the section means the same as the infix
-- expression it abbreviates. @(- e)@ is negation, not a section: a @-@ after
-- @(@ starts an ordinary parenthesised expression, read as it would be
-- anywhere else (so @(-x y)@ is @-(x y)@, as in Haskell).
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
                        expectToken TokenRightParen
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
    -- A lambda, @let@, @case@ or @if@ extends as far right as possible, and
    -- so does an arrow, constraint or annotation, so it would have swallowed
    -- the operator: it cannot be the operand. The keyword forms are known by
    -- their first token; the others by the expression 'expressionParser'
    -- wraps in one 'Located' (an operand in parentheses is wrapped again).
    infixOperand firstToken expr
        | firstToken `elem` map Just [TokenBackslash, TokenKeywordLet, TokenKeywordCase, TokenKeywordIf] = False
        | otherwise = case expr of
            Located _ inner -> case inner of
                Pi {} -> False
                Annotation {} -> False
                _ -> True
            _ -> True

-- | The operator a token names in infix position, if any.
operatorOf :: Token -> Maybe Identifier
operatorOf token = case token of
    TokenOperator op -> Just op
    TokenColon -> Just (Identifier ":")
    _ -> Nothing

-- | The binder of a desugared section. The pretty-printer recognises it to
-- print the lambda back as a section.
sectionBinder :: Identifier
sectionBinder = Identifier "_section"

-- | @(op e)@ as @\\y -> y op e@.
rightSection :: Identifier -> Expression -> Expression
rightSection op operand =
    let binder = freshIdentifier sectionBinder (Set.insert op (freeVariables operand))
     in Lambda Explicit binder Nothing (infixApplication op (Variable binder) operand)

-- | @(e op)@ as @\\y -> e op y@.
leftSection :: Expression -> Identifier -> Expression
leftSection operand op =
    let binder = freshIdentifier sectionBinder (Set.insert op (freeVariables operand))
     in Lambda Explicit binder Nothing (infixApplication op operand (Variable binder))

infixApplication :: Identifier -> Expression -> Expression -> Expression
infixApplication op left right = Application Explicit (Application Explicit (Variable op) left) right

-- | The least precedence of the operators allowed in the right operand of an
-- operator with the given fixity.
rightOperandPrecedence :: Associativity -> Int -> Int
rightOperandPrecedence assoc precedence = case assoc of
    AssocRight -> precedence
    _ -> precedence + 1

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

-- | Prefix negation @-e@, as the primitive 'negationOperation' chooses.
negation :: Expression -> Expression
negation operand = Application Explicit (PrimOp (negationOperation operand)) operand

-- | The primitive a prefix negation of the given operand applies: 'FloatNeg'
-- when the operand is a float literal or an infix expression whose leftmost
-- operand is one (@-1.5@, @-1.5 * x@), and 'IntNeg' otherwise.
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

-- | The precedence of prefix negation, which is that of binary minus
-- whatever fixity @-@ is given, as in Haskell.
negationPrecedence :: Int
negationPrecedence = 6

-- | A capitalised name (or a qualified name ending in one) heads a record
-- literal, as record types are capitalised; any other expression is updated,
-- bound to 'recordUpdateBinder' first so that it is evaluated once.
recordSyntax :: Expression -> [(Identifier, Expression)] -> Expression
recordSyntax subject fields = case subject of
    Variable name@(Identifier text)
        | Just (initial, _) <- Text.uncons (last (Text.splitOn "." text))
        , isUpper initial ->
            RecordLiteral name fields
    _ -> Let recordUpdateBinder Nothing subject (RecordLiteral recordUpdateBinder fields)

-- | The fields between record braces after an atomic expression:
-- @R { f = e, g }@ builds a record of type @R@, and @e { f = v, g, h.i = w }@
-- updates the record @e@. Braces are record syntax only when they are empty
-- or their first field (a name or a dotted path) is followed by @=@ or @,@;
-- any other braces, such as @k {Nat}@ or @f {x}@, are left to be read as an
-- implicit argument. So a lone punned field @{x}@ is an implicit argument:
-- write @{x = x}@ instead.
--
-- A field is @path = expression@ or a punned @name@, standing for
-- @name = name@; a dotted path @a.b@ names a field of a nested record. Once
-- the first field shows that the braces are record syntax the parser commits
-- to them, so a malformed field is reported where it goes wrong.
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
    -- The lexer reads a capitalised @Name.field@ as one qualified name.
    parseFieldName = do
        Identifier name <- parseIdentifier
        pure $ case Text.uncons name of
            Just (initial, _)
                | isAlpha initial || initial == '_' -> map Identifier (Text.splitOn "." name)
            _ -> [Identifier name]
    joinFieldPath = Identifier . Text.intercalate "." . map unIdentifier

parseApplication :: FixityEnv -> Parser Expression
parseApplication env = do
    headExpr <- parseAtomicExpression env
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
        then committed $ do
            codomain <- expressionParser env
            pure (Pi Explicit (Identifier "_") domain codomain)
        else pure domain

parseArrowOrApplication :: FixityEnv -> Parser Expression
parseArrowOrApplication env = parseDependentArrow env <|> parseNonDependentArrow env

-- | Precedence-climbing parser for infix operators.
-- `minPrec` is the minimum precedence an operator must have to be consumed.
parseInfix :: FixityEnv -> Int -> Parser Expression
parseInfix env = parseInfixOperand env Nothing

-- | 'parseInfix' for the right operand of the given operator, if any.
--
-- An operand may start with prefix negation, which applies to the operators
-- after it that bind more tightly than binary minus, as in Haskell:
-- @-f x@ is @-(f x)@, @- a * b@ is @-(a * b)@ and @- a + b@ is @(-a) + b@.
-- Unlike Haskell, a negation may also follow an operator (@a - -b@,
-- @a * -b@), where it extends only as far as an operand of that operator.
--
-- An operator directly followed by @)@ ends a left section @(e op)@ and is
-- left for 'parseParenthesised'. The section is valid only if the operator
-- applies to everything before it in the parentheses, so it is rejected here
-- when it would bind more tightly than an enclosing operator (@(a + b *)@)
-- or chain a non-associative one (@(a == b ==)@).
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
    -- After a non-associative operator, the next operator must not have the
    -- same precedence (@a == b == c@ is rejected), but one of lower
    -- precedence still applies to the whole: @a == b && c@.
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

parseAnnotationTail :: FixityEnv -> Expression -> Parser Expression
parseAnnotationTail env termExpr = do
    isAnnotated <- (True <$ expectToken TokenDoubleColon "'::'") <|> pure False
    if isAnnotated
        then committed $ do
            annType <- expressionParser env
            pure (Annotation termExpr annType)
        else pure termExpr

-- | Lambda parameters: untyped explicit names @x y@, typed names
-- @(x y :: T)@, @{a :: T}@ or @{{d :: C a}}@, untyped implicit or instance
-- names @{a b}@ or @{{d}}@, whose types are inferred, and a tuple @(x, y)@.
data ParameterGroup
    = SimpleParameters Visibility [Identifier]
    | TypedParameters Visibility [Identifier] Expression
    | TupleParameters [Identifier]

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

parseLambda :: FixityEnv -> Parser Expression
parseLambda env = do
    expectToken TokenBackslash "'\\'"
    committed (parseLambdaRest env)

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

parseLet :: FixityEnv -> Parser Expression
parseLet env = do
    expectToken TokenKeywordLet "'let'"
    committed (parseLetRest env)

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

parseIf :: FixityEnv -> Parser Expression
parseIf env = do
    expectToken TokenKeywordIf "'if'"
    committed (parseIfRest env)

parseIfRest :: FixityEnv -> Parser Expression
parseIfRest env = do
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
    committed (parseCaseRest env)

parseCaseRest :: FixityEnv -> Parser Expression
parseCaseRest env = do
    target <- expressionParser env
    mMotive <- parseMotive
    expectToken TokenKeywordOf "'of'"
    -- Layout always opens a block after 'of', so the branches are braced.
    branches <- parseBraced
    pure (Case target mMotive [CaseBranch pat rhss wheres | (pat, rhss, wheres) <- branches])
  where
    parseMotive :: Parser (Maybe (Identifier, Expression))
    parseMotive = do
        nextTok <- peekToken
        case nextTok of
            Just TokenKeywordAs -> consumeToken *> committed (do
                mv <- parseIdentifier
                expectToken TokenKeywordReturn "'return'"
                mt <- expressionParser env
                pure (Just (mv, mt)))
            _ -> pure Nothing
    -- Every entry of the block must be a branch, so a malformed branch is
    -- reported where it goes wrong.
    parseBraced = do
        expectToken TokenLeftBrace "'{'"
        branches <- blockItems parseBracedBranch
        expectToken TokenRightBrace "'}'"
        pure branches
      where
        -- A branch may end with a @where@ block over its guards and bodies.
        parseBracedBranch = do
            pat <- parseCasePattern
            first <- parseCaseGuardedRhs <|> (GuardedRhs [] <$> (expectToken TokenArrow "'->'" *> expressionParser env))
            rest <- many parseCaseGuardedRhs
            wheres <- parseOptionalWhere env
            pure (pat, first : rest, wheres)
        -- A guard's expressions stop before the branch's @->@, which an
        -- arrow type would swallow.
        parseCaseGuardedRhs = do
            expectToken TokenPipe "'|'"
            committed $ do
                guards <- parseGuards (parseInfix env 0)
                expectToken TokenArrow "'->'"
                body <- expressionParser env
                pure (GuardedRhs guards body)

-- | The guards after a @|@, separated by commas: boolean conditions and
-- pattern guards @pattern <- expression@, each expression read by the given
-- parser.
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

parseDo :: FixityEnv -> Parser Expression
parseDo env = do
    expectToken TokenKeywordDo "'do'"
    committed $ do
        expectToken TokenLeftBrace "'{'"
        body <- parseDoBlock env
        expectToken TokenRightBrace "'}'"
        pure body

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
        Application Explicit
            (Application Explicit (Variable (Identifier ">>=")) act)
            (Lambda Explicit name Nothing rest)
    desugarBind pat act rest =
        let binder =
                freshIdentifier
                    (Identifier "_doBind")
                    (Set.union (freeVariables rest) (Set.fromList (patternBindings pat)))
         in Application Explicit
                (Application Explicit (Variable (Identifier ">>=")) act)
                ( Lambda Explicit binder Nothing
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

desugarList :: [Expression] -> Expression
desugarList [] = Variable (Identifier "[]")
desugarList (x : xs) =
    Application Explicit
        (Application Explicit (Variable (Identifier ":")) x)
        (desugarList xs)

-- | Parse an expression without consuming tokens from a later source line.
-- The expression parser is supplied by the grammar coordinator because the
-- full expression grammar is mutually recursive with declarations.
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
