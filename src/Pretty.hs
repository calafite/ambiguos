{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-10-31
-- modified: 2026-12-26

module Pretty
    ( PrettyConfig (..)
    , defaultPrettyConfig
    , prettyExpression
    , prettyExpressionWith
    , prettyIdentifier
    , prettyPattern
    , prettyPrimType
    , prettyStatement
    , prettyProgram
    , prettyProgramWith
    , formatterConfig
    , formatProgram
    ) where

import AST
    ( Associativity (..)
    , CaseBranch (..)
    , Clause (..)
    , Expression (..)
    , Fixity (..)
    , Guard (..)
    , GuardedRhs (..)
    , Identifier (..)
    , ImportSpec (..)
    , Literal (..)
    , Pattern (..)
    , PrimOp (..)
    , PrimType (..)
    , RecordField (..)
    , Statement (..)
    , UniverseLevel (..)
    , typeRank
    , Visibility (..)
    , explicitPatterns
    , fieldOfFieldFunction
    , quotientName
    , axiomName
    , accessName
    , recordUpdateBinder
    )
import Data.Char (isAlphaNum, isUpper, ord)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text
import qualified Data.Set as Set
import Numeric (showHex)
import FloatLiteral (isNegativeFloat)
import Lexer (isConstructorOperator)
import Parser (FixityEnv, defaultFixityEnv, fixityOf, negationOperation)
import Substitution (freeVariables)

-- | how to print expressions. diagnostics hide implicit arguments and show
-- a pair or a list built with implicit arguments as a tuple or a list;
-- 'prettySourceSyntax' (the formatter) instead prints exactly the syntax tree
-- the parser would read back, so that formatting never changes a program.
data PrettyConfig = PrettyConfig
    { prettyShowImplicits :: !Bool
    , prettyFixities      :: !FixityEnv
    , prettyMetaNames     :: !(Map Int Identifier)
    , prettySourceSyntax  :: !Bool
    }
    deriving (Eq, Show)

defaultPrettyConfig :: PrettyConfig
defaultPrettyConfig = PrettyConfig False defaultFixityEnv Map.empty False

prettyExpression :: Expression -> Text
prettyExpression = prettyExpressionWith defaultPrettyConfig

prettyExpressionWith :: PrettyConfig -> Expression -> Text
prettyExpressionWith c = prettyWithConfig c 0

-- | the configuration of `ambiguos format`: the fixities in scope (imported
-- ones, then the program's own declarations), every implicit @{e}@ and
-- instance @{{e}}@ argument the program writes, and no sugar the parser
-- would not read back as the same syntax tree.
formatterConfig :: FixityEnv -> [Statement] -> PrettyConfig
formatterConfig importedFixities statements =
    defaultPrettyConfig
        { prettyShowImplicits = True
        , prettySourceSyntax = True
        , prettyFixities =
            foldl addFixity (Map.union importedFixities (prettyFixities defaultPrettyConfig)) statements
        }
  where
    addFixity fixities (FixityDeclaration associativity precedence names) =
        foldr
            (\name -> Map.insert name (Fixity associativity precedence))
            fixities
            names
    addFixity fixities _ = fixities

-- | a program as `ambiguos format` prints it, given the imported fixities.
formatProgram :: FixityEnv -> [Statement] -> Text
formatProgram importedFixities statements =
    prettyProgramWith (formatterConfig importedFixities statements) statements

prettyProgram :: [Statement] -> Text
prettyProgram = prettyProgramWith defaultPrettyConfig

prettyProgramWith :: PrettyConfig -> [Statement] -> Text
prettyProgramWith config = Text.intercalate "\n\n" . map (prettyStatement config)

-- | print one statement. an empty data declaration prints with empty braces so
-- that it parses back to the same declaration.
prettyStatement :: PrettyConfig -> Statement -> Text
prettyStatement config statement = case statement of
    TypeSignature name ty -> prettyIdentifier name <> " :: " <> expressionText ty
    Definition partial name maybeType body ->
        (if partial then "partial " else "")
            <> prettyIdentifier name
            <> maybe "" (\ty -> " :: " <> expressionText ty) maybeType
            <> " = "
            <> expressionText body
    FunctionClause clause -> prettyClause config False clause
    FunctionDefinition partial name maybeType clauses ->
        let signature = case maybeType of
                Just ty -> [(if partial then "partial " else "") <> prettyIdentifier name <> " :: " <> expressionText ty]
                Nothing -> []
            clausesText =
                case (maybeType, clauses) of
                    (Nothing, firstClause : rest) ->
                        prettyClause config partial firstClause : map (prettyClause config False) rest
                    _ -> map (prettyClause config False) clauses
         in Text.intercalate "\n" (signature ++ clausesText)
    Evaluation expression -> expressionText expression
    DataDeclaration name params universe constructors derived ->
        let header = "data " <> prettyIdentifier name <> parametersText config params <> " :: " <> expressionText universe <> " where"
            declarationLines = if null constructors then [header <> " {}"] else header : map prettyConstructor constructors
         in Text.intercalate "\n" (declarationLines ++ derivingLines derived)
    TypeAlias name params body ->
        "type " <> prettyIdentifier name <> parametersText config params <> " = " <> expressionText body
    FixityDeclaration associativity precedence operators ->
        associativityText associativity
            <> " "
            <> Text.pack (show precedence)
            <> " "
            <> Text.intercalate ", " (map unIdentifier operators)
    RecordDeclaration name params universe fields constructorName derived ->
        let header = "record " <> prettyIdentifier name <> parametersText config params <> " :: " <> expressionText universe <> " where"
            constructorLine = maybe [] (\constructor -> ["    constructor " <> prettyIdentifier constructor]) constructorName
            fieldLines = map (\field -> "    " <> prettyRecordField config field) fields
         in Text.intercalate "\n" (header : constructorLine ++ fieldLines ++ derivingLines derived)
    ModuleHeader path -> "module " <> Text.intercalate "." (map prettyIdentifier path)
    ImportStmt isQualified path importSpec alias ->
        "import "
            <> (if isQualified then "qualified " else "")
            <> Text.intercalate "." (map prettyIdentifier path)
            <> maybe "" (\name -> " as " <> prettyIdentifier name) alias
            <> maybe "" importSpecText importSpec
    ClassDeclaration name superclasses params _ fields methods ->
        let superclassText = case superclasses of
                [] -> ""
                [c] -> expressionText c <> " => "
                _ -> "(" <> Text.intercalate ", " (map expressionText superclasses) <> ") => "
            header = "class " <> superclassText <> prettyIdentifier name <> classParametersText config params <> " where"
            methodLines = concatMap (prettyClassMethod config methods) fields
         in Text.intercalate "\n" (header : map ("    " <>) methodLines)
    InstanceDeclaration className params headType methods ->
        let (constraints, rawTarget) = instanceConstraints headType
            targetType = case (constraints, stripLoc rawTarget) of
                (_ : _, Application Explicit f arg)
                    | stripLoc f == Variable className -> arg
                _ -> rawTarget
            constraintText = case constraints of
                [] -> ""
                [c] -> expressionText c <> " => "
                _ -> "(" <> Text.intercalate ", " (map expressionText constraints) <> ") => "
            header =
                "instance"
                    <> parametersText config params
                    <> " "
                    <> constraintText
                    <> prettyIdentifier className
                    <> " "
                    <> prettyWithConfig config 11 targetType
                    <> " where"
            methodLines = concatMap (prettyClauseGroup config) methods
         in Text.intercalate "\n" (header : map ("    " <>) methodLines)
  where
    expressionText = prettyExpressionWith config
    prettyConstructor (name, ty) = "    " <> prettyIdentifier name <> " :: " <> expressionText ty
    -- indented less than the constructors, so layout closes their block.
    derivingLines [] = []
    derivingLines classes = ["  deriving (" <> Text.intercalate ", " (map prettyIdentifier classes) <> ")"]

classParametersText :: PrettyConfig -> [(Visibility, Identifier, Maybe Expression)] -> Text
classParametersText config = Text.concat . map ((" " <>) . prettyClassParameter config)

prettyClassParameter :: PrettyConfig -> (Visibility, Identifier, Maybe Expression) -> Text
prettyClassParameter _ (visibility, name, Nothing) = case visibility of
    Explicit -> prettyIdentifier name
    Implicit -> "{" <> prettyIdentifier name <> "}"
    Instance -> "{{" <> prettyIdentifier name <> "}}"
prettyClassParameter config (visibility, name, Just ty) =
    prettyParameter config (visibility, name, ty)

parametersText :: PrettyConfig -> [(Visibility, Identifier, Expression)] -> Text
parametersText config = Text.concat . map ((" " <>) . prettyParameter config)

prettyParameter :: PrettyConfig -> (Visibility, Identifier, Expression) -> Text
prettyParameter config (visibility, name, ty)
    | visibility == Explicit && stripLoc ty == Universe TypeLevel = prettyIdentifier name
    | visibility == Explicit = "(" <> prettyIdentifier name <> " :: " <> prettyExpressionWith config ty <> ")"
    | visibility == Implicit = "{" <> prettyIdentifier name <> " :: " <> prettyExpressionWith config ty <> "}"
    | otherwise = "{{" <> prettyIdentifier name <> " :: " <> prettyExpressionWith config ty <> "}}"

prettyRecordField :: PrettyConfig -> RecordField -> Text
prettyRecordField config (RecordField name ty) =
    prettyIdentifier name <> " :: " <> prettyExpressionWith config ty

prettyClassMethod :: PrettyConfig -> [(Identifier, [Clause])] -> RecordField -> [Text]
prettyClassMethod config defaults (RecordField name ty) =
    case lookup name defaults of
        Just [Clause _ [] [GuardedRhs [] body] []] ->
            [prettyIdentifier name <> " :: " <> prettyExpressionWith config ty <> " = " <> prettyExpressionWith config body]
        _ -> [prettyIdentifier name <> " :: " <> prettyExpressionWith config ty]

prettyClauseGroup :: PrettyConfig -> (Identifier, [Clause]) -> [Text]
prettyClauseGroup config (_, clauses) = map (prettyClause config False) clauses

prettyClause :: PrettyConfig -> Bool -> Clause -> Text
prettyClause config partial (Clause name patterns rhss wheres) =
    (if partial then "partial " else "")
        <> lhsText
        <> rhsText
        <> whereText
  where
    -- an operator is defined infix, @a <-> b = ...@ or @(a <-> b) c = ...@,
    -- except @-@: @a - 1 = ...@ would read back as an equation of @a@.
    lhsText = case patterns of
        left : right : more
            | isSymbolic name
            , not (isConstructorOperator name)
            , name /= Identifier "-"
            , name /= Identifier ":" ->
                let infixText = prettyPatternAtom left <> " " <> unIdentifier name <> " " <> prettyPatternAtom right
                 in if null more
                        then infixText
                        else "(" <> infixText <> ") " <> Text.intercalate " " (map prettyPatternAtom more)
        _ ->
            prettyIdentifier name
                <> (if null patterns then "" else " " <> Text.intercalate " " (map prettyPatternAtom patterns))
    rhsText = case rhss of
        [GuardedRhs [] body] -> " = " <> prettyExpressionWith config body
        [] -> " = ?"
        _ ->
            "\n"
                <> Text.intercalate
                    "\n"
                    [ "    | "
                        <> Text.intercalate ", " (map (prettyGuardText config) guards)
                        <> " = "
                        <> prettyExpressionWith config body
                    | GuardedRhs guards body <- rhss
                    ]
    whereText
        | null wheres = ""
        | otherwise =
            "\n    where\n"
                <> indentText 8 (prettyProgramWith config wheres)

prettyGuardText :: PrettyConfig -> Guard -> Text
prettyGuardText config guard = case guard of
    BoolGuard expression -> prettyExpressionWith config expression
    PatGuard pattern expression ->
        prettyPattern pattern <> " <- " <> prettyExpressionWith config expression

prettyImportSpec :: ImportSpec -> Text
prettyImportSpec importSpec = case importSpec of
    ImportSelective names -> " (" <> Text.intercalate ", " (map prettyIdentifier names) <> ")"
    ImportHiding names -> " hiding (" <> Text.intercalate ", " (map prettyIdentifier names) <> ")"

importSpecText :: ImportSpec -> Text
importSpecText = prettyImportSpec

associativityText :: Associativity -> Text
associativityText associativity = case associativity of
    AssocLeft -> "infixl"
    AssocRight -> "infixr"
    AssocNone -> "infix"

instanceConstraints :: Expression -> ([Expression], Expression)
instanceConstraints (Pi Instance _ constraint rest) =
    let (constraints, targetType) = instanceConstraints rest
     in (constraint : constraints, targetType)
instanceConstraints (Located _ expression) = instanceConstraints expression
instanceConstraints expression = ([], expression)

indentText :: Int -> Text -> Text
indentText count text =
    Text.intercalate
        "\n"
        [ if Text.null line then "" else Text.replicate count " " <> line
        | line <- Text.lines text
        ]

stripLoc :: Expression -> Expression
stripLoc (Located _ inner) = stripLoc inner
stripLoc expr = expr

prettyWithConfig :: PrettyConfig -> Int -> Expression -> Text
prettyWithConfig c p e
    | Just n <- peanoToInteger e = Text.pack (show n)
    | not source, Just xs <- pairToElements e = tupleText c xs
    | not source, Just xs <- pairTypeToElements e = tupleText c xs
    | Just xs <- listToElements (if source then stripLoc else stripImplicit) e = listText c xs
    | otherwise = case e of
        Tuple xs -> tupleText c xs
        Located _ x -> prettyWithConfig c p x
        Variable x
            | x == Identifier "unit" -> "()"
            | otherwise -> prettyIdentifier x
        Universe x -> prettyUniverseLevel x
        Identity -> "Id"
        Reflexivity -> "Refl"
        J -> "J"
        Quotient constant -> quotientName constant
        Axiom constant -> axiomName constant
        Access constant -> accessName constant
        VoidType -> "Void"
        Abort -> "abort"
        ByRun expr -> parenthesizeIf (p > 10) ("byRun " <> prettyWithConfig c 11 expr)
        Literal x -> parenthesizeIf (p >= 7 && isNegativeLiteral x) (prettyLiteral x)
        PrimType x -> prettyPrimType x
        PrimOp x -> prettyPrimOp x
        Hole Nothing -> "?"
        Hole (Just (Identifier x)) -> "?" <> x
        MetaVar i ->
            case Map.lookup i (prettyMetaNames c) of
                Just (Identifier name) -> "?" <> name
                Nothing -> "?" <> Text.pack (show i)
        Projection x f -> postfixSubject c x <> "." <> prettyIdentifier f
        RecordLiteral n fs -> prettyIdentifier n <> recordFieldsText c fs
        Case t mMotive bs ->
            parenthesizeIf
                (p > 2)
                ( "case "
                    <> prettyWithConfig c 0 t
                    <> maybe "" (\(mv, mt) -> " as " <> prettyIdentifier mv <> " return " <> prettyWithConfig c 0 mt) mMotive
                    <> " of { "
                    <> Text.intercalate "; " [prettyCaseBranch c q | q <- bs]
                    <> " }"
                )
        Annotation x t -> parenthesizeIf (p > 1) (prettyWithConfig c 3 x <> " :: " <> prettyWithConfig c 0 t)
        Lambda Explicit n Nothing b
            | Just section <- sectionText c n b -> section
        Lambda v n mt b -> parenthesizeIf (p > 2) (lambdaText c v n mt b)
        -- an elaborated projection applies the internal field function.
        Application _ f a
            | Variable name <- stripImplicit f
            , Just field <- fieldOfFieldFunction name ->
                postfixSubject c a <> "." <> prettyIdentifier field
        Application Explicit f a
            | Application Explicit h x <- stripLoc f
            , Variable op <- stripLoc h
            , isSymbolic op ->
                prettyInfixApp c (prettyFixities c) op x a p
        Application Explicit (PrimOp op) a
            | Just text <- negationText c op a -> parenthesizeIf (p > 6) text
        Application Explicit f a ->
            parenthesizeIf (p > 10) (prettyWithConfig c 10 f <> " " <> prettyWithConfig c 11 a)
        Application Implicit f a
            | prettyShowImplicits c ->
                parenthesizeIf (p > 10) (prettyWithConfig c 10 f <> " " <> bracedArgument c "{" "}" a)
            | otherwise ->
                prettyWithConfig c p f
        Application Instance f a ->
            parenthesizeIf (p > 10) (prettyWithConfig c 10 f <> " " <> bracedArgument c "{{" "}}" a)
        Pi Explicit (Identifier "_") d r ->
            parenthesizeIf (p > 3) (prettyWithConfig c 7 d <> " -> " <> prettyWithConfig c 3 r)
        Pi Explicit n d r ->
            parenthesizeIf (p > 3) ("(" <> prettyIdentifier n <> " :: " <> prettyWithConfig c 0 d <> ") -> " <> prettyWithConfig c 3 r)
        Pi Implicit n d r ->
            parenthesizeIf (p > 3) ("{" <> prettyIdentifier n <> " :: " <> prettyWithConfig c 0 d <> "} -> " <> prettyWithConfig c 3 r)
        Pi Instance n d r
            | n == Identifier "_" || Text.isPrefixOf "_instance" (unIdentifier n) ->
                parenthesizeIf (p > 3) (prettyWithConfig c 7 d <> " => " <> prettyWithConfig c 3 r)
            | otherwise ->
                parenthesizeIf (p > 3) ("{{" <> prettyIdentifier n <> " :: " <> prettyWithConfig c 0 d <> "}} -> " <> prettyWithConfig c 3 r)
        Let n Nothing subject (RecordLiteral r fs)
            | n == recordUpdateBinder && r == recordUpdateBinder ->
                postfixSubject c subject <> recordFieldsText c fs
        Let n mt d b ->
            parenthesizeIf (p > 2) ("let " <> prettyIdentifier n <> maybe "" (\t -> " :: " <> prettyWithConfig c 0 t) mt <> " = " <> prettyWithConfig c 0 d <> " in " <> prettyWithConfig c 0 b)
  where
    source = prettySourceSyntax c

-- | the expression a postfix projection @.field@ or record braces apply to.
-- both bind more tightly than application, so the expression must be atomic.
-- a capitalised name is parenthesised, as @R.x@ would read back as one
-- qualified name and @R { x = 1 }@ as a record literal, and so is anything
-- not ending in a name or a bracket, as a @.@ right after it would read back
-- as an operator.
postfixSubject :: PrettyConfig -> Expression -> Text
postfixSubject c subject
    | Variable (Identifier name) <- stripLoc subject
    , Just (initial, _) <- Text.uncons name
    , isUpper initial =
        "(" <> text <> ")"
    | Just (_, final) <- Text.unsnoc text
    , isAlphaNum final || final `elem` ("_)]}" :: String) =
        text
    | otherwise = "(" <> text <> ")"
  where
    text = prettyWithConfig c 12 subject

-- | an implicit @{e}@ or instance @{{e}}@ argument. a space keeps a leading
-- @-@ from opening a block comment @{-@.
bracedArgument :: PrettyConfig -> Text -> Text -> Expression -> Text
bracedArgument c open close argument =
    open <> (if Text.isPrefixOf "-" text then " " else "") <> text <> close
  where
    text = prettyWithConfig c 0 argument

-- | prefix negation @-e@, which the parser reads as a negation primitive
-- applied to the operators after it that bind more tightly than binary minus
-- (precedence 6), choosing the primitive with 'negationOperation'.
negationText :: PrettyConfig -> PrimOp -> Expression -> Maybe Text
negationText c op operand
    | op `elem` [IntNeg, FloatNeg] && negationOperation operand == op = Just negated
    | otherwise = Nothing
  where
    negated = "-" <> prettyWithConfig c 7 operand

-- | an operator section, from the lambda the parser desugars it to: a binder
-- named @_section@ (or a fresh variant) applied as one operand of an infix
-- operator and not used in the other. @\\y -> y - e@ is not printed as
-- @(- e)@, which is negation.
sectionText :: PrettyConfig -> Identifier -> Expression -> Maybe Text
sectionText c binder@(Identifier binderName) body
    | not (Text.isPrefixOf "_section" binderName) = Nothing
    | otherwise = case stripLoc body of
        Application Explicit f right
            | Application Explicit h left <- stripLoc f
            , Variable op <- stripLoc h
            , isSymbolic op ->
                let env = prettyFixities c
                    Fixity assoc q = fixityOf env op
                    Identifier opText = op
                    isBinder x = stripLoc x == Variable binder
                    unused x = Set.notMember binder (freeVariables x)
                 in if isBinder left && unused right && op /= Identifier "-"
                        then Just ("(" <> opText <> " " <> infixOperand c env q assoc False right <> ")")
                        else if isBinder right && unused left
                            then Just ("(" <> infixOperand c env q assoc True left <> " " <> opText <> ")")
                            else Nothing
        _ -> Nothing

lambdaText :: PrettyConfig -> Visibility -> Identifier -> Maybe Expression -> Expression -> Text
lambdaText c v n mt b = "\\" <> binder <> " -> " <> prettyWithConfig c 0 b
  where
    binder = case (v, mt) of
        (Explicit, Nothing) -> prettyIdentifier n
        (Explicit, Just t) -> "(" <> prettyIdentifier n <> " :: " <> prettyWithConfig c 0 t <> ")"
        (Implicit, Nothing) -> "{" <> prettyIdentifier n <> "}"
        (Implicit, Just t) -> "{" <> prettyIdentifier n <> " :: " <> prettyWithConfig c 0 t <> "}"
        (Instance, Nothing) -> "{{" <> prettyIdentifier n <> "}}"
        (Instance, Just t) -> "{{" <> prettyIdentifier n <> " :: " <> prettyWithConfig c 0 t <> "}}"

-- | the braces of a record literal or update. a field set to the variable of
-- the same name is punned, unless it is the only field: a lone @{x}@ would
-- read back as an implicit argument.
recordFieldsText :: PrettyConfig -> [(Identifier, Expression)] -> Text
recordFieldsText _ [] = " {}"
recordFieldsText c fs = " { " <> Text.intercalate ", " (map field fs) <> " }"
  where
    field (f, x)
        | length fs > 1
        , Variable v <- stripLoc x
        , v == f
        , not (Text.elem '.' (unIdentifier f)) =
            prettyIdentifier f
        | otherwise = prettyIdentifier f <> " = " <> prettyWithConfig c 0 x

tupleText :: PrettyConfig -> [Expression] -> Text
tupleText c xs = "(" <> Text.intercalate ", " (map (prettyWithConfig c 0) xs) <> ")"

listText :: PrettyConfig -> [Expression] -> Text
listText c xs = "[" <> Text.intercalate ", " (map (prettyWithConfig c 0) xs) <> "]"

parenthesizeIf :: Bool -> Text -> Text
parenthesizeIf True x = "(" <> x <> ")"
parenthesizeIf False x = x

prettyIdentifier :: Identifier -> Text
prettyIdentifier i@(Identifier n)
    | n == "<proof>" = n
    | isSymbolic i = "(" <> n <> ")"
    | otherwise = n

prettyPattern :: Pattern -> Text
prettyPattern pattern = case pattern of
    PatWild -> "_"
    PatVar n -> prettyIdentifier n
    PatAs n p -> prettyIdentifier n <> "@" <> prettyPatternAtom p
    PatLit n -> prettyLiteral n
    PatHidden n -> "{" <> prettyIdentifier n <> "}"
    PatCon op@(Identifier opText) arguments
        | isConstructorOperator op, [x, xs] <- explicitPatterns arguments -> prettyPatternConsLeft x <> " " <> opText <> " " <> prettyPattern xs
    PatCon n arguments -> Text.unwords (prettyIdentifier n : map prettyPatternAtom (explicitPatterns arguments))
    PatTuple xs -> tupleTextPattern xs
    PatList xs -> "[" <> Text.intercalate ", " (map prettyPattern xs) <> "]"
  where
    prettyPatternConsLeft p@(PatCon op arguments) | isConstructorOperator op, [_, _] <- explicitPatterns arguments = "(" <> prettyPattern p <> ")"
    prettyPatternConsLeft p@(PatAs _ _) = "(" <> prettyPattern p <> ")"
    prettyPatternConsLeft p = prettyPattern p

prettyPatternAtom :: Pattern -> Text
prettyPatternAtom pattern = case pattern of
    PatWild -> "_"
    PatVar n -> prettyIdentifier n
    PatLit n
        | isNegativeLiteral n -> "(" <> prettyLiteral n <> ")"
        | otherwise -> prettyLiteral n
    PatCon _ arguments | null (explicitPatterns arguments) -> prettyPattern pattern
    PatTuple xs -> tupleTextPattern xs
    PatList xs -> "[" <> Text.intercalate ", " (map prettyPattern xs) <> "]"
    _ -> "(" <> prettyPattern pattern <> ")"

prettyCaseBranch :: PrettyConfig -> CaseBranch -> Text
prettyCaseBranch c (CaseBranch pat rhss wheres) = branchText <> whereText
  where
    branchText = case rhss of
        [GuardedRhs [] body] -> prettyPattern pat <> " -> " <> prettyWithConfig c 0 body
        _ -> prettyPattern pat <> " " <> Text.intercalate " " [prettyGuardedRhs r | r <- rhss]
    -- the branch is printed inside the braces of its case, so its @where@
    -- block is braced too, its declarations separated by @;@. a declaration
    -- line printed unindented (a signature, a clause) starts a declaration;
    -- an indented one (a guard, a nested @where@) continues the previous
    -- line. when there are continuations every line goes on its own,
    -- indented line, and each declaration starts with its @;@, which closes
    -- any block layout opened by the line before.
    whereText
        | null wheres = ""
        | not (any continues declarationLines) = " where { " <> Text.intercalate "; " declarationLines <> " }"
        | otherwise = case declarationLines of
            firstLine : rest ->
                " where { "
                    <> firstLine
                    <> Text.concat [if continues line then "\n    " <> line else "\n    ; " <> line | line <- rest]
                    <> "\n    }"
            [] -> ""
    declarationLines = filter (not . Text.null) (concatMap (Text.lines . prettyStatement c) wheres)
    continues line = Text.isPrefixOf " " line
    prettyGuardedRhs (GuardedRhs [] body) = "-> " <> prettyWithConfig c 0 body
    prettyGuardedRhs (GuardedRhs guards body) =
        "| " <> Text.intercalate ", " [prettyGuard g | g <- guards] <> " -> " <> prettyWithConfig c 0 body
    prettyGuard (BoolGuard e) = prettyWithConfig c 0 e
    prettyGuard (PatGuard p e) = prettyPattern p <> " <- " <> prettyWithConfig c 0 e

tupleTextPattern :: [Pattern] -> Text
tupleTextPattern xs = "(" <> Text.intercalate ", " (map prettyPattern xs) <> ")"

prettyLiteral :: Literal -> Text
prettyLiteral (LitInt n) = Text.pack (show n)
prettyLiteral (LitFloat n) = Text.pack (show n)
prettyLiteral (LitChar x) = "'" <> escapeChar '\'' x <> "'"
prettyLiteral (LitString x) = "\"" <> Text.concatMap (escapeChar '"') x <> "\""

-- | a character inside a literal delimited by the given quote, escaped the
-- way the lexer reads it back.
escapeChar :: Char -> Char -> Text
escapeChar quote x = case x of
    '\\' -> "\\\\"
    '\n' -> "\\n"
    '\t' -> "\\t"
    '\r' -> "\\r"
    '\0' -> "\\0"
    _ | x == quote -> Text.pack ['\\', x]
      | ord x < 0x20 || ord x == 0x7f -> "\\x" <> hexDigits 2 (ord x)
      | otherwise -> Text.singleton x
  where
    hexDigits width n =
        let digits = Text.pack (showHex n "")
         in Text.replicate (width - Text.length digits) "0" <> digits

-- | tell whether a literal is written with a minus and so needs parentheses as an argument.
isNegativeLiteral :: Literal -> Bool
isNegativeLiteral (LitInt n) = n < 0
isNegativeLiteral (LitFloat n) = isNegativeFloat n
isNegativeLiteral _ = False

prettyPrimType :: PrimType -> Text
prettyPrimType PTInt = "Int"
prettyPrimType PTFloat = "Float"
prettyPrimType PTChar = "Char"
prettyPrimType PTIO = "IO"
prettyPrimType PTArray = "Array"

-- | print a universe level as the user writes it: the proposition sort as its
-- keyword and a type universe as the numeral of its level, so the lowest one
-- prints with no numeral.
prettyUniverseLevel :: UniverseLevel -> Text
prettyUniverseLevel PropLevel = "Prop"
prettyUniverseLevel TypeLevel = "Type"
prettyUniverseLevel (UFixed n) = "Type " <> Text.pack (show (n - typeRank))
prettyUniverseLevel (UVar n) = "Type ?" <> Text.pack (show n)
prettyUniverseLevel (UMax a b) = "Type (max " <> prettyUniverseArgument a <> " " <> prettyUniverseArgument b <> ")"
prettyUniverseLevel (USucc a) = "Type (succ " <> prettyUniverseArgument a <> ")"

prettyUniverseArgument :: UniverseLevel -> Text
prettyUniverseArgument PropLevel = "Prop"
prettyUniverseArgument (UFixed n) = Text.pack (show (n - typeRank))
prettyUniverseArgument (UVar n) = "?" <> Text.pack (show n)
prettyUniverseArgument (UMax a b) = "(max " <> prettyUniverseArgument a <> " " <> prettyUniverseArgument b <> ")"
prettyUniverseArgument (USucc a) = "(succ " <> prettyUniverseArgument a <> ")"

prettyPrimOp :: PrimOp -> Text
prettyPrimOp op = "prim" <> Text.pack (show op)

isSymbolic :: Identifier -> Bool
isSymbolic (Identifier n)
    | n == ":" = True
    | otherwise = case Text.uncons (unqualifiedPart n) of
        Just (x, _) -> x `elem` ("+-*/<>=!&|$%^~.:" :: String)
        Nothing -> False
  where
    -- a qualified operator such as @R.<+>@ is symbolic after its qualifier.
    unqualifiedPart name = case Text.uncons name of
        Just (c, _)
            | isUpper c
            , (qualifier, rest) <- Text.breakOn "." name
            , not (Text.null rest)
            , Text.all (\q -> isAlphaNum q || q == '_' || q == '.') qualifier ->
                unqualifiedPart (Text.drop 1 rest)
        _ -> name

peanoToInteger :: Expression -> Maybe Integer
peanoToInteger _ = Nothing

stripImplicit :: Expression -> Expression
stripImplicit (Application Implicit x _) = stripImplicit x
stripImplicit (Located _ x) = stripImplicit x
stripImplicit x = x

-- | the elements of a list built from @:@ and @[]@, looking through what the
-- given function strips (locations, and for diagnostics implicit arguments).
listToElements :: (Expression -> Expression) -> Expression -> Maybe [Expression]
listToElements strip x = case strip x of
    Variable (Identifier "[]") -> Just []
    Application Explicit f r
        | Application Explicit h a <- stripLoc f
        , strip h == Variable (Identifier ":") ->
            (a :) <$> listToElements strip r
    _ -> Nothing

pairToElements :: Expression -> Maybe [Expression]
pairToElements x = case stripImplicit x of
    Application Explicit f b
        | Application Explicit h a <- stripLoc f
        , stripImplicit h == Variable (Identifier "pair") ->
            Just (a : maybe [b] id (pairToElements b))
    _ -> Nothing

pairTypeToElements :: Expression -> Maybe [Expression]
pairTypeToElements x = case stripImplicit x of
    Application Explicit f b
        | Application Explicit h a <- stripLoc f
        , stripImplicit h == Variable (Identifier "Pair") ->
            Just (a : maybe [b] id (pairTypeToElements b))
    _ -> Nothing

prettyInfixApp :: PrettyConfig -> FixityEnv -> Identifier -> Expression -> Expression -> Int -> Text
prettyInfixApp c env op a b p =
    parenthesizeIf (p > q) (infixOperand c env q assoc True a <> " " <> n <> " " <> rightText)
  where
    Fixity assoc q = fixityOf env op
    Identifier n = op
    rightText = infixOperand c env q assoc False b


infixOperand :: PrettyConfig -> FixityEnv -> Int -> Associativity -> Bool -> Expression -> Text
infixOperand c env q assoc left x = case stripLoc x of
    Application Explicit f b
        | Application Explicit h a <- stripLoc f
        , Variable op <- stripLoc h
        , isSymbolic op ->
            let Fixity assoc2 q2 = fixityOf env op
                rendered = prettyInfixApp c env op a b 0
                needs = if left
                    then q2 < q || (q2 == q && not (assoc == AssocLeft && assoc2 == AssocLeft))
                    else q2 <= q && not (assoc == AssocRight && assoc2 == AssocRight)
             in if needs then "(" <> rendered <> ")" else rendered
    _ -> prettyWithConfig c (max 4 q) x
