{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-07
-- modified: 2026-12-18

{- | pure reference evaluator for pre-closure-conversion lcnf. control flow,
joins, local recursion and closures are interpreted independently from lir;
primitive boundary semantics are shared with the lir evaluator.
-}
module Compiler.LCNF.Eval (
    CValue (..),
    LCNFEvalError (..),
    evalLCNF,
) where

import AST (Identifier (..), Literal (..), PrimOp (..))
import Compiler.LCNF
import Compiler.LIR (
    LConTag (..),
    LModule (..),
    LPrimOp (..),
 )
import qualified Compiler.LIR.Eval as LIR
import Control.Monad (foldM)
import qualified Data.Map.Lazy as Lazy
import qualified Data.Map.Strict as Map
import qualified Data.Text as Text
import LiteralSemantics (literalPatternMatches)

type Env = Lazy.Map VarId (Either LCNFEvalError CValue)

type Globals = Lazy.Map Identifier (Either LCNFEvalError CValue)

type Joins = Map.Map JoinId JoinClosure

-- the captured environment excludes the join itself. a jump reinstalls the
-- closure while evaluating its body, permitting recursion without a cyclic
-- map that retains every loop iteration.
data JoinClosure = JoinClosure !JoinId ![Param] !Code !Env !Joins

data CValue
    = CValLit !Literal
    | CValCon !CtorTag ![CValue]
    | CValClosure ![Param] !Code !Env
    | CValConstructor !CtorTag ![CValue]
    | CValArray ![CValue]
    | CValErased
    | CValToken

instance Eq CValue where
    CValLit left == CValLit right = left == right
    CValCon leftTag leftFields == CValCon rightTag rightFields =
        leftTag == rightTag && leftFields == rightFields
    CValClosure leftParams leftBody _ == CValClosure rightParams rightBody _ =
        leftParams == rightParams && leftBody == rightBody
    CValConstructor leftTag leftFields == CValConstructor rightTag rightFields =
        leftTag == rightTag && leftFields == rightFields
    CValArray left == CValArray right = left == right
    CValErased == CValErased = True
    CValToken == CValToken = True
    _ == _ = False

instance Show CValue where
    showsPrec precedence value = case value of
        CValLit literal ->
            showParen (precedence > 10) (showString "CValLit " . showsPrec 11 literal)
        CValCon tag fields ->
            showParen (precedence > 10) (showString "CValCon " . showsPrec 11 tag . showChar ' ' . showsPrec 11 fields)
        CValClosure params body _ ->
            showParen (precedence > 10) (showString "CValClosure " . showsPrec 11 params . showChar ' ' . showsPrec 11 body . showString " <env>")
        CValConstructor tag fields ->
            showParen (precedence > 10) (showString "CValConstructor " . showsPrec 11 tag . showChar ' ' . showsPrec 11 fields)
        CValArray elements -> showParen (precedence > 10) (showString "CValArray " . showsPrec 11 elements)
        CValErased -> showString "CValErased"
        CValToken -> showString "CValToken"

data LCNFEvalError
    = LCNFUnboundVariable !VarId
    | LCNFUnboundGlobal !Identifier
    | LCNFUnboundJoin !JoinId
    | LCNFNotAFunction !CValue
    | LCNFUnreachableReached
    | LCNFNoMatchingAlternative !CValue
    | LCNFMalformedAlternative !CtorTag !Int
    | LCNFJumpArgumentCount !JoinId !Int !Int
    | LCNFProjectionOutOfBounds !Int !CValue
    | LCNFPrimitiveValue !CValue
    | LCNFPrimitiveFailure !LIR.EvalError
    | LCNFPrematurePerceusEvaluation
    | LCNFBadReuseToken !CValue
    deriving (Eq, Show)

evalLCNF :: CModule -> Identifier -> [CValue] -> Either LCNFEvalError CValue
evalLCNF cmodule name arguments = do
    function <- lookupGlobal globals name
    applyMany cmodule globals function arguments
  where
    globals = buildGlobals cmodule

buildGlobals :: CModule -> Globals
buildGlobals cmodule = globals
  where
    globals = Lazy.union declarations constructors
    declarations =
        Lazy.fromList
            [ (name, declarationValue declaration)
            | (name, declaration) <- Map.toAscList (cmoduleDeclarations cmodule)
            ]
    declarationValue declaration = case funParams declaration of
        [] -> evalCode cmodule globals Lazy.empty Map.empty (funBody declaration)
        parameters -> Right (CValClosure parameters (funBody declaration) Lazy.empty)
    constructors =
        Lazy.fromList
            [ (name, Right (constructorValue tag))
            | (name, tag) <- Map.toAscList (cmoduleConstructors cmodule)
            ]

constructorValue :: CtorTag -> CValue
constructorValue tag
    | ctorArity tag == 0 = CValCon tag []
    | otherwise = CValConstructor tag []

lookupGlobal :: Globals -> Identifier -> Either LCNFEvalError CValue
lookupGlobal globals name =
    maybe (Left (LCNFUnboundGlobal name)) id (Lazy.lookup name globals)

evalCode :: CModule -> Globals -> Env -> Joins -> Code -> Either LCNFEvalError CValue
evalCode cmodule globals env joins code = case code of
    CLet parameter value body -> do
        result <- evalLetVal cmodule globals env value
        evalCode cmodule globals (Lazy.insert (paramId parameter) (Right result) env) joins body
    CLetRec bindings body -> do
        let results =
                [ (paramId parameter, evalLetVal cmodule globals recursiveEnv value)
                | (parameter, value) <- bindings
                ]
            recursiveEnv = foldr (uncurry Lazy.insert) env results
        mapM_ snd results
        evalCode cmodule globals recursiveEnv joins body
    CJoin join parameters rhs body ->
        let closure = JoinClosure join parameters rhs env joins
            innerJoins = Map.insert join closure joins
         in evalCode cmodule globals env innerJoins body
    CJump join arguments -> do
        closure@(JoinClosure closureId parameters rhs closureEnv closureJoins) <-
            maybe (Left (LCNFUnboundJoin join)) Right (Map.lookup join joins)
        if length parameters /= length arguments
            then Left (LCNFJumpArgumentCount join (length parameters) (length arguments))
            else do
                values <- traverse (evalArg globals env) arguments
                let rhsEnv =
                        foldr
                            (\(parameter, value) -> Lazy.insert (paramId parameter) (Right value))
                            closureEnv
                            (zip parameters values)
                evalCode cmodule globals rhsEnv (Map.insert closureId closure closureJoins) rhs
    CCase scrutinee alternatives -> do
        value <- lookupVariable env scrutinee
        selectAlternative cmodule globals env joins value alternatives
    CReturn argument -> evalArg globals env argument
    CTailCall target arguments -> do
        function <- lookupGlobal globals target
        values <- traverse (evalArg globals env) arguments
        applyMany cmodule globals function values
    CInc variable rest -> lookupVariable env variable >> evalCode cmodule globals env joins rest
    CDec variable rest -> lookupVariable env variable >> evalCode cmodule globals env joins rest
    CUnreachable -> Left LCNFUnreachableReached

evalLetVal :: CModule -> Globals -> Env -> LetVal -> Either LCNFEvalError CValue
evalLetVal cmodule globals env value = case value of
    LValArg argument -> evalArg globals env argument
    LValApp function arguments -> do
        functionValue <- lookupVariable env function
        argumentValues <- traverse (evalArg globals env) arguments
        applyMany cmodule globals functionValue argumentValues
    LValDirect target arguments -> do
        functionValue <- lookupGlobal globals target
        argumentValues <- traverse (evalArg globals env) arguments
        applyMany cmodule globals functionValue argumentValues
    LValPap target arguments -> do
        functionValue <- lookupGlobal globals target
        argumentValues <- traverse (evalArg globals env) arguments
        applyMany cmodule globals functionValue argumentValues
    LValClosure parameters body -> Right (CValClosure parameters body env)
    LValCtor tag arguments -> CValCon tag <$> traverse (evalArg globals env) arguments
    LValProj index source -> do
        sourceValue <- lookupVariable env source
        case sourceValue of
            CValCon _ fields
                | index >= 0, index < length fields -> Right (fields !! index)
            _ -> Left (LCNFProjectionOutOfBounds index sourceValue)
    LValPrim operation arguments -> do
        values <- traverse (evalArg globals env) arguments
        evalPrimitive cmodule operation values
    LValReset source _ -> lookupVariable env source >> Right CValToken
    LValReuse token tag arguments -> do
        tokenValue <- lookupVariable env token
        case tokenValue of
            CValToken -> CValCon tag <$> traverse (evalArg globals env) arguments
            other -> Left (LCNFBadReuseToken other)

evalArg :: Globals -> Env -> Arg -> Either LCNFEvalError CValue
evalArg globals env argument = case argument of
    AVar variable -> lookupVariable env variable
    AGlobal name -> lookupGlobal globals name
    ALit literal -> Right (CValLit literal)
    AErased -> Right CValErased

lookupVariable :: Env -> VarId -> Either LCNFEvalError CValue
lookupVariable env variable =
    maybe (Left (LCNFUnboundVariable variable)) id (Lazy.lookup variable env)

applyMany :: CModule -> Globals -> CValue -> [CValue] -> Either LCNFEvalError CValue
applyMany cmodule globals = foldM (applyOne cmodule globals)

applyOne :: CModule -> Globals -> CValue -> CValue -> Either LCNFEvalError CValue
applyOne cmodule globals function argument = case function of
    CValClosure (parameter : remaining) body closureEnv ->
        let env' = Lazy.insert (paramId parameter) (Right argument) closureEnv
         in case remaining of
                [] -> evalCode cmodule globals env' Map.empty body
                _ -> Right (CValClosure remaining body env')
    CValConstructor tag fields ->
        let fields' = fields ++ [argument]
         in if length fields' == ctorArity tag
                then Right (CValCon tag fields')
                else Right (CValConstructor tag fields')
    other -> Left (LCNFNotAFunction other)

selectAlternative :: CModule -> Globals -> Env -> Joins -> CValue -> [Alt] -> Either LCNFEvalError CValue
selectAlternative cmodule globals env joins value alternatives = case alternatives of
    [] -> Left (LCNFNoMatchingAlternative value)
    AltCtor tag binders body : rest -> case stringAsList cmodule value of
        CValCon actual fields
            | actual == tag ->
                if length binders == length fields
                    then
                        let branchEnv =
                                foldr
                                    (\(binder, field) -> Lazy.insert binder (Right field))
                                    env
                                    (zip binders fields)
                         in evalCode cmodule globals branchEnv joins body
                    else Left (LCNFMalformedAlternative tag (length binders))
        _ -> selectAlternative cmodule globals env joins value rest
    AltLit literal body : rest -> case value of
        CValLit actual | literalPatternMatches actual literal -> evalCode cmodule globals env joins body
        _ -> selectAlternative cmodule globals env joins value rest
    AltDefault body : _ -> evalCode cmodule globals env joins body

-- strings stay packed literals until constructor matching needs their list view.
stringAsList :: CModule -> CValue -> CValue
stringAsList cmodule value = case value of
    CValLit (LitString text) ->
        case (Map.lookup (Identifier "[]") constructors, Map.lookup (Identifier ":") constructors) of
            (Just nilTag, Just consTag) -> case Text.uncons text of
                Nothing -> CValCon nilTag []
                Just (character, rest) ->
                    CValCon consTag [CValLit (LitChar character), CValLit (LitString rest)]
            _ -> value
    _ -> value
  where
    constructors = cmoduleConstructors cmodule

evalPrimitive :: CModule -> LPrimOp -> [CValue] -> Either LCNFEvalError CValue
evalPrimitive cmodule operation values = case (operation, values) of
    -- arrays are polymorphic, so their elements may be any value, including callable ones.
    (LPrimPure ArrayNew, [CValLit (LitInt count), initial])
        | count < 0 || count > maxArrayLength -> Left (LCNFPrimitiveFailure (LIR.ArrayLengthOutOfRange count))
        | otherwise -> Right (CValArray (replicate (fromInteger count) initial))
    (LPrimPure ArrayLength, [CValArray elements]) -> Right (CValLit (LitInt (fromIntegral (length elements))))
    (LPrimPure ArrayGet, [CValArray elements, CValLit (LitInt position)])
        | outside position elements -> Left (outOfBounds position elements)
        | otherwise -> Right (elements !! fromInteger position)
    (LPrimPure ArraySet, [CValArray elements, CValLit (LitInt position), replacement])
        | outside position elements -> Left (outOfBounds position elements)
        | otherwise -> let (before, rest) = splitAt (fromInteger position) elements in Right (CValArray (before ++ replacement : drop 1 rest))
    _ -> evalConvertedPrimitive cmodule operation values
  where
    maxArrayLength = 1000000
    outside position elements = position < 0 || position >= fromIntegral (length elements)
    outOfBounds position elements = LCNFPrimitiveFailure (LIR.ArrayIndexOutOfBounds position (fromIntegral (length elements)))

evalConvertedPrimitive :: CModule -> LPrimOp -> [CValue] -> Either LCNFEvalError CValue
evalConvertedPrimitive cmodule operation values = do
    lirValues <- traverse toLValue values
    result <-
        either
            (Left . LCNFPrimitiveFailure)
            Right
            (LIR.applyPrimitive (primitiveModule cmodule) operation lirValues)
    fromLValue cmodule result

primitiveModule :: CModule -> LModule
primitiveModule cmodule =
    LModule
        (Map.map toLTag (cmoduleConstructors cmodule))
        Map.empty

toLTag :: CtorTag -> LConTag
toLTag tag = LConTag (ctorIndex tag) (ctorName tag) (ctorArity tag)

toLValue :: CValue -> Either LCNFEvalError LIR.LValue
toLValue value = case value of
    CValLit literal -> Right (LIR.LValLit literal)
    CValCon tag fields -> LIR.LValCon (toLTag tag) <$> traverse toLValue fields
    CValArray elements -> LIR.LValArray <$> traverse toLValue elements
    CValErased -> Right LIR.LValErased
    other -> Left (LCNFPrimitiveValue other)

fromLValue :: CModule -> LIR.LValue -> Either LCNFEvalError CValue
fromLValue cmodule value = case value of
    LIR.LValLit literal -> Right (CValLit literal)
    LIR.LValCon tag fields -> do
        ctag <-
            maybe
                (Left (LCNFUnboundGlobal (conName tag)))
                Right
                (Map.lookup (conName tag) (cmoduleConstructors cmodule))
        CValCon ctag <$> traverse (fromLValue cmodule) fields
    LIR.LValArray elements -> CValArray <$> traverse (fromLValue cmodule) elements
    LIR.LValErased -> Right CValErased
    LIR.LValClosure{} -> Left (LCNFPrimitiveFailure (LIR.NotAFunction value))
