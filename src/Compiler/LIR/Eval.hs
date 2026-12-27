{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}

-- author: Walter Linhares
-- created: 2026-12-07
-- modified: 2026-12-27

{- | a pure call-by-value reference evaluator for 'Compiler.LIR'. it is
independent of "Evaluation" and shares total primitive semantics. io primitives
are rejected because execution belongs to a later layer.
-}
module Compiler.LIR.Eval (
    LValue (..),
    EvalError (..),
    evalModule,
    evalExpression,
    applyPrimitive,
) where

import AST (Identifier (..), Literal (..), PrimOp (..))
import Compiler.LIR (
    LAlt (..),
    LConTag (..),
    LDecl (..),
    LExpr (..),
    LModule (..),
    LPrimOp (..),
    LVar (..),
 )
import qualified Data.Map.Lazy as Lazy
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)
import Data.Text (Text)
import qualified Data.Text as Text
import FloatLiteral (pattern Ieee)
import LiteralSemantics (characterFromCode, literalPatternMatches)

type Env = Lazy.Map LVar LValue

type Globals = Lazy.Map Identifier (Either EvalError LValue)

data LValue
    = LValLit !Literal
    | LValCon !LConTag ![LValue]
    | LValClosure !LVar !LExpr !Env
    | LValArray ![LValue]
    | LValErased

{- | closure environments may be cyclic, so closures are compared and shown
by parameter and body only.
-}
instance Eq LValue where
    LValLit a == LValLit b = a == b
    LValCon t as == LValCon u bs = t == u && as == bs
    LValClosure v b _ == LValClosure w c _ = v == w && b == c
    LValArray as == LValArray bs = as == bs
    LValErased == LValErased = True
    _ == _ = False

instance Show LValue where
    showsPrec precedence value = case value of
        LValLit literal -> showParen (precedence > 10) (showString "LValLit " . showsPrec 11 literal)
        LValCon tag fields -> showParen (precedence > 10) (showString "LValCon " . showsPrec 11 tag . showChar ' ' . showsPrec 11 fields)
        LValClosure v _ _ -> showParen (precedence > 10) (showString "LValClosure " . showsPrec 11 v . showString " <body> <env>")
        LValArray elements -> showParen (precedence > 10) (showString "LValArray " . showsPrec 11 elements)
        LValErased -> showString "LValErased"

data EvalError
    = UnboundLocal !LVar
    | UnboundGlobal !Identifier
    | NotAFunction !LValue
    | UnreachableReached
    | NoMatchingAlternative !LValue
    | MalformedConstructorAlternative !LConTag !Int
    | UnsupportedPrimitive !LPrimOp
    | InvalidPrimitive !LPrimOp
    | PrimitiveArityMismatch !LPrimOp !Int !Int
    | PrimitiveTypeMismatch !LPrimOp ![LValue]
    | MissingConstructor !Identifier
    | ArrayLengthOutOfRange !Integer
    | ArrayIndexOutOfBounds !Integer !Integer
    deriving (Eq, Show)

maxArrayLength :: Integer
maxArrayLength = 1000000

evalModule :: LModule -> Identifier -> Either EvalError LValue
evalModule lmodule name = case Lazy.lookup name (buildGlobals lmodule) of
    Nothing -> Left (UnboundGlobal name)
    Just result -> result

evalExpression :: LModule -> LExpr -> Either EvalError LValue
evalExpression lmodule = eval lmodule (buildGlobals lmodule) Lazy.empty

-- | declarations form a lazy recursive knot, so mutually recursive lambdas work.
buildGlobals :: LModule -> Globals
buildGlobals lmodule = globals
  where
    globals = Lazy.union declarations constructors
    declarations =
        Lazy.fromList
            [ (name, eval lmodule globals Lazy.empty (ldeclBody declaration))
            | (name, declaration) <- Map.toList (lmoduleDeclarations lmodule)
            ]
    constructors = Lazy.fromList [(name, Right (constructorValue tag)) | (name, tag) <- Map.toList (lmoduleConstructors lmodule)]

constructorValue :: LConTag -> LValue
constructorValue tag = case map LVar [0 .. conArity tag - 1] of
    [] -> LValCon tag []
    parameters@(first : rest) -> LValClosure first (foldr LLam (LCon tag (map LVarRef parameters)) rest) Lazy.empty

eval :: LModule -> Globals -> Env -> LExpr -> Either EvalError LValue
eval lmodule globals = go
  where
    go env expression = case expression of
        LVarRef v -> maybe (Left (UnboundLocal v)) Right (Lazy.lookup v env)
        LGlobal name -> maybe (Left (UnboundGlobal name)) id (Lazy.lookup name globals)
        LLit literal -> Right (LValLit literal)
        LUnitErased -> Right LValErased
        LUnreachable -> Left UnreachableReached
        LCon tag arguments -> LValCon tag <$> traverse (go env) arguments
        LLam v body -> Right (LValClosure v body env)
        LApp function argument -> do
            functionValue <- go env function
            argumentValue <- go env argument
            case functionValue of
                LValClosure v body closureEnv -> go (Lazy.insert v argumentValue closureEnv) body
                other -> Left (NotAFunction other)
        LPrim primitive arguments -> traverse (go env) arguments >>= applyPrimitive lmodule primitive
        LLet v value body -> do
            valueResult <- go env value
            go (Lazy.insert v valueResult env) body
        LLetRec bindings body -> do
            let results = [(v, go env' rhs) | (v, rhs) <- bindings]
                env' = foldr (\(v, result) acc -> Lazy.insert v (either (const LValErased) id result) acc) env results
            mapM_ snd results
            go env' body
        LCase scrutinee alternatives -> do
            value <- go env scrutinee
            select env value alternatives
    -- a string literal is a list of characters when matched by constructors.
    stringAsList value = case value of
        LValLit (LitString text) -> case (Map.lookup (Identifier "[]") (lmoduleConstructors lmodule), Map.lookup (Identifier ":") (lmoduleConstructors lmodule)) of
            (Just nilTag, Just consTag) -> case Text.uncons text of
                Nothing -> LValCon nilTag []
                Just (c, rest) -> LValCon consTag [LValLit (LitChar c), LValLit (LitString rest)]
            _ -> value
        _ -> value
    select env value alternatives = case alternatives of
        [] -> Left (NoMatchingAlternative value)
        LAltCon tag binders body : rest -> case stringAsList value of
            LValCon valueTag fields
                | valueTag == tag ->
                    if length binders == length fields
                        then go (foldr (\(v, field) acc -> Lazy.insert v field acc) env (zip binders fields)) body
                        else Left (MalformedConstructorAlternative tag (length binders))
            _ -> select env value rest
        LAltLit literal body : rest -> case value of
            LValLit actual | literalPatternMatches actual literal -> go env body
            _ -> select env value rest
        LAltDefault body : _ -> go env body

lookupConstructor :: LModule -> Identifier -> Either EvalError LConTag
lookupConstructor lmodule name = maybe (Left (MissingConstructor name)) Right (Map.lookup name (lmoduleConstructors lmodule))

{- | applies one LIR primitive to its evaluated arguments.
unsupported effects and malformed values return an error instead of fabricating a result.
-}
applyPrimitive :: LModule -> LPrimOp -> [LValue] -> Either EvalError LValue
applyPrimitive lmodule primitive values = case primitive of
    LPrimIO _ -> Left (UnsupportedPrimitive primitive)
    LPrimPure operation
        | operation `elem` [IntFold, IOPure, IOBind, IOPutStr, IOPutStrLn, IOGetLine, IOReadFile, IOWriteFile] ->
            Left (InvalidPrimitive primitive)
        | length values /= arity operation -> Left (PrimitiveArityMismatch primitive (arity operation) (length values))
        | otherwise -> pureOperation operation
  where
    mismatch = Left (PrimitiveTypeMismatch primitive values)
    arity operation
        | operation == ArraySet = 3
        | operation `elem` unaryOperations = 1
        | otherwise = 2
    unaryOperations =
        [ ArrayLength
        , NatToInt
        , IntNeg
        , FloatNeg
        , CharToInt
        , IntToChar
        , StringLength
        , IntToFloat
        , FloatToInt
        , FloatTruncate
        , IntToString
        , FloatToString
        , CharToString
        , StringToList
        , ListToString
        , FloatSqrt
        , FloatSin
        , FloatCos
        , FloatExp
        , FloatLog
        ]

    literal = Right . LValLit
    text = literal . LitString
    boolean flag = (\tag -> LValCon tag []) <$> lookupConstructor lmodule (Identifier (if flag then "True" else "False"))

    -- | computes one pure primitive when its lir arguments have matching forms.
    pureOperation operation = case (operation, values) of
        (NatToInt, [natural]) -> maybe mismatch (literal . LitInt) (naturalValue 0 natural)
        (IntNeg, [LValLit (LitInt a)]) -> literal (LitInt (negate a))
        (IntAdd, [LValLit (LitInt a), LValLit (LitInt b)]) -> literal (LitInt (a + b))
        (IntSub, [LValLit (LitInt a), LValLit (LitInt b)]) -> literal (LitInt (a - b))
        (IntMul, [LValLit (LitInt a), LValLit (LitInt b)]) -> literal (LitInt (a * b))
        (IntDiv, [LValLit (LitInt a), LValLit (LitInt b)]) -> literal (LitInt (if b == 0 then 0 else a `div` b))
        (IntMod, [LValLit (LitInt a), LValLit (LitInt b)]) -> literal (LitInt (if b == 0 then a else a `mod` b))
        (IntPow, [LValLit (LitInt a), LValLit (LitInt b)]) -> literal (LitInt (power a b))
        (IntEq, [LValLit (LitInt a), LValLit (LitInt b)]) -> boolean (a == b)
        (IntNeq, [LValLit (LitInt a), LValLit (LitInt b)]) -> boolean (a /= b)
        (IntLt, [LValLit (LitInt a), LValLit (LitInt b)]) -> boolean (a < b)
        (IntLe, [LValLit (LitInt a), LValLit (LitInt b)]) -> boolean (a <= b)
        (IntGt, [LValLit (LitInt a), LValLit (LitInt b)]) -> boolean (a > b)
        (IntGe, [LValLit (LitInt a), LValLit (LitInt b)]) -> boolean (a >= b)
        (BoolEq, [LValCon a [], LValCon b []])
            | all (`elem` [Identifier "True", Identifier "False"]) [conName a, conName b] -> boolean (conName a == conName b)
        (FloatNeg, [LValLit (LitFloat (Ieee a))]) -> literal (LitFloat (Ieee (negate a)))
        (FloatAdd, [LValLit (LitFloat (Ieee a)), LValLit (LitFloat (Ieee b))]) -> literal (LitFloat (Ieee (a + b)))
        (FloatSub, [LValLit (LitFloat (Ieee a)), LValLit (LitFloat (Ieee b))]) -> literal (LitFloat (Ieee (a - b)))
        (FloatMul, [LValLit (LitFloat (Ieee a)), LValLit (LitFloat (Ieee b))]) -> literal (LitFloat (Ieee (a * b)))
        (FloatDiv, [LValLit (LitFloat (Ieee a)), LValLit (LitFloat (Ieee b))]) -> literal (LitFloat (Ieee (a / b)))
        (FloatEq, [LValLit (LitFloat (Ieee a)), LValLit (LitFloat (Ieee b))]) -> boolean (a == b)
        (FloatLt, [LValLit (LitFloat (Ieee a)), LValLit (LitFloat (Ieee b))]) -> boolean (a < b)
        (FloatLe, [LValLit (LitFloat (Ieee a)), LValLit (LitFloat (Ieee b))]) -> boolean (a <= b)
        (FloatGt, [LValLit (LitFloat (Ieee a)), LValLit (LitFloat (Ieee b))]) -> boolean (a > b)
        (FloatGe, [LValLit (LitFloat (Ieee a)), LValLit (LitFloat (Ieee b))]) -> boolean (a >= b)
        (FloatSqrt, [LValLit (LitFloat (Ieee a))]) -> literal (LitFloat (Ieee (sqrt a)))
        (FloatSin, [LValLit (LitFloat (Ieee a))]) -> literal (LitFloat (Ieee (sin a)))
        (FloatCos, [LValLit (LitFloat (Ieee a))]) -> literal (LitFloat (Ieee (cos a)))
        (FloatExp, [LValLit (LitFloat (Ieee a))]) -> literal (LitFloat (Ieee (exp a)))
        (FloatLog, [LValLit (LitFloat (Ieee a))]) -> literal (LitFloat (Ieee (log a)))
        (IntToFloat, [LValLit (LitInt a)]) -> literal (LitFloat (Ieee (fromInteger a)))
        (FloatToInt, [LValLit (LitFloat (Ieee a))]) -> literal (LitInt (if finite a then round a else 0))
        (FloatTruncate, [LValLit (LitFloat (Ieee a))]) -> literal (LitInt (if finite a then truncate a else 0))
        (CharEq, [LValLit (LitChar a), LValLit (LitChar b)]) -> boolean (a == b)
        (CharToInt, [LValLit (LitChar c)]) -> literal (LitInt (fromIntegral (fromEnum c)))
        (IntToChar, [LValLit (LitInt n)]) -> literal (LitChar (fromMaybe '\0' (characterFromCode n)))
        (IntToString, [LValLit (LitInt n)]) -> text (Text.pack (show n))
        (FloatToString, [LValLit (LitFloat (Ieee n))]) -> text (Text.pack (show n))
        (CharToString, [LValLit (LitChar c)]) -> text (Text.singleton c)
        (StringLength, [str]) -> maybe mismatch (literal . LitInt . fromIntegral . Text.length) (stringText str)
        (StringAppend, [left, right]) -> case (stringText left, stringText right) of
            (Just a, Just b) -> text (a <> b)
            _ -> mismatch
        (StringEq, [left, right]) -> case (stringText left, stringText right) of
            (Just a, Just b) -> boolean (a == b)
            _ -> mismatch
        (StringIndex, [str, LValLit (LitInt index)]) -> case stringText str of
            Nothing -> mismatch
            Just s
                | index >= 0 && index < fromIntegral (Text.length s) -> do
                    justTag <- lookupConstructor lmodule (Identifier "Just")
                    pure (LValCon justTag [LValLit (LitChar (Text.index s (fromInteger index)))])
                | otherwise -> (\tag -> LValCon tag []) <$> lookupConstructor lmodule (Identifier "Nothing")
        (ArrayNew, [LValLit (LitInt count), initial])
            | count < 0 || count > maxArrayLength -> Left (ArrayLengthOutOfRange count)
            | otherwise -> Right (LValArray (replicate (fromInteger count) initial))
        (ArrayLength, [LValArray elements]) -> literal (LitInt (fromIntegral (length elements)))
        (ArrayGet, [LValArray elements, LValLit (LitInt position)])
            | position < 0 || position >= fromIntegral (length elements) -> Left (ArrayIndexOutOfBounds position (fromIntegral (length elements)))
            | otherwise -> Right (elements !! fromInteger position)
        (ArraySet, [LValArray elements, LValLit (LitInt position), replacement])
            | position < 0 || position >= fromIntegral (length elements) -> Left (ArrayIndexOutOfBounds position (fromIntegral (length elements)))
            | otherwise -> let (before, rest) = splitAt (fromInteger position) elements in Right (LValArray (before ++ replacement : drop 1 rest))
        (StringSlice, [str, LValLit (LitInt start)]) -> case stringText str of
            Nothing -> mismatch
            Just s -> text (Text.drop (fromInteger (min (max 0 start) (fromIntegral (Text.length s)))) s)
        (StringToList, [LValLit (LitString s)]) -> do
            nilTag <- lookupConstructor lmodule (Identifier "[]")
            consTag <- lookupConstructor lmodule (Identifier ":")
            pure (Text.foldr (\c rest -> LValCon consTag [LValLit (LitChar c), rest]) (LValCon nilTag []) s)
        (ListToString, [str]) -> maybe mismatch text (stringText str)
        _ -> mismatch

    finite a = not (isNaN a || isInfinite a)
    power a b
        | b < 0 = 0
        | a == 0 = if b == 0 then 1 else 0
        | a == 1 = 1
        | a == -1 = if even b then 1 else -1
        | otherwise = a ^ b

    naturalValue :: Integer -> LValue -> Maybe Integer
    naturalValue count natural = case natural of
        LValCon tag []
            | conName tag == Identifier "Zero" -> Just count
        LValCon tag [predecessor]
            | conName tag == Identifier "Succ" -> naturalValue (count + 1) predecessor
        _ -> Nothing

    stringText :: LValue -> Maybe Text
    stringText value = case value of
        LValLit (LitString s) -> Just s
        LValCon tag []
            | conName tag == Identifier "[]" -> Just Text.empty
        LValCon tag [LValLit (LitChar c), rest]
            | conName tag == Identifier ":" -> Text.cons c <$> stringText rest
        _ -> Nothing
