{-# LANGUAGE OverloadedStrings #-}

-- | Erasure from elaborated expressions into 'Compiler.LIR': which types are
-- computationally irrelevant, the runtime shape of every constructor, and
-- lowering of case-free terms. Case, guards, @IOPure@/@IOBind@ and effectful
-- IO are explicit errors for now. This adapter is untrusted: it may call the
-- elaborator to recover types, and its output is meant to be linted.
module Compiler.LIR.Erase
    ( ErasureClass (..)
    , ConstructorTableError (..)
    , classifyType
    , buildConstructorTable
    , EraseError (..)
    , eraseExpression
    , eraseSelectedDefinitions
    ) where

import AST (Expression (..), Identifier, PrimOp, Visibility (..))
import Compiler.LIR (LConTag (..), LDecl (..), LExpr (..), LModule (..), LPrimOp (..), LVar (..))
import Compiler.LIR.Lint (primRuntimeArity)
import Control.Monad (foldM)
import Control.Monad.State.Strict (StateT, evalStateT, get, lift, put)
import Data.Either (lefts)
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import Substitution (substitute)
import TypeChecker (TypeDiagnostic, synthesize)
import TypeChecker.Primitives (primitiveOpType)
import TypeChecker.Types
    ( Context (..)
    , DataInfo (..)
    , extendContextDefinition
    , extendContextType
    , resolveAlias
    , weakHeadNormalType
    )

data ErasureClass
    = Computational
    | ErasedType
    | ErasedProof
    | ErasedEmpty
    deriving (Eq, Show)

data ConstructorTableError
    = MissingConstructorType !Identifier
    | ConflictingConstructorTag !Identifier !LConTag !LConTag
    deriving (Eq, Show)

unlocated :: Expression -> Expression
unlocated expression = case expression of
    Located _ inner -> unlocated inner
    _ -> expression

-- | Peel leading Pis, then classify the head of what remains. A neutral type
-- variable @a :: Type@ is computational: only its own type is a universe.
classifyType :: Context -> Expression -> ErasureClass
classifyType context expression = case unlocated (weakHeadNormalType context expression) of
    Pi _ binder domain codomain -> classifyType (extendContextType binder domain context) codomain
    other -> classifyHead other
  where
    classifyHead term = case applicationHead term [] of
        (Universe _, _) -> ErasedType
        (Identity, arguments) | length arguments == 3 -> ErasedProof
        (VoidType, _) -> ErasedEmpty
        (Variable name, _)
            | Just info <- Map.lookup (resolveAlias context name) (contextData context)
            , null (dataConstructors info) ->
                ErasedEmpty
        _ -> Computational
    applicationHead term arguments = case unlocated term of
        Application _ function argument -> applicationHead function (argument : arguments)
        other -> (other, arguments)

-- | Constructors in data-declaration order get their zero-based index; a field
-- is kept at runtime iff it is explicit and computational.
buildConstructorTable :: Context -> Either ConstructorTableError (Map Identifier LConTag)
buildConstructorTable context = foldM addData Map.empty (Map.toAscList (contextData context))
  where
    addData table (_, info) =
        foldM addConstructor table (zip [0 ..] (dataConstructors info))
    addConstructor table (index, (name, _)) = do
        fullType <- maybe (Left (MissingConstructorType name)) Right (Map.lookup name (contextTypes context))
        let tag = LConTag index name (retainedFields context fullType)
        case Map.lookup name table of
            Just existing
                | existing /= tag -> Left (ConflictingConstructorTag name existing tag)
                | otherwise -> Right table
            Nothing -> Right (Map.insert name tag table)

retainedFields :: Context -> Expression -> Int
retainedFields context expression = case unlocated (weakHeadNormalType context expression) of
    Pi visibility binder domain codomain ->
        let kept = visibility == Explicit && classifyType context domain == Computational
         in fromEnum kept + retainedFields (extendContextType binder domain context) codomain
    _ -> 0

data EraseError
    = EraseElaborationError !TypeDiagnostic
    | MissingDefinitionType !Identifier
    | MissingDefinitionValue !Identifier
    | ExpectedFunctionType !Expression
    | UnsupportedErasureExpression !Expression
    | UnsupportedErasurePrimitive !PrimOp
    | ConstructorTableFailure !ConstructorTableError
    deriving (Eq, Show)

type EraseM = StateT Int (Either EraseError)

data LocalBinding = RuntimeLocal !LVar | ErasedLocal

type Locals = Map Identifier LocalBinding

failWith :: EraseError -> EraseM a
failWith = lift . Left

fresh :: EraseM LVar
fresh = do
    next <- get
    put (next + 1)
    pure (LVar next)

synthesizeIn :: Context -> Expression -> EraseM (Expression, Expression)
synthesizeIn context expression =
    case synthesize context expression of
        Left diagnostic -> failWith (EraseElaborationError diagnostic)
        Right (elaborated, ty, _) -> pure (elaborated, ty)

-- | Types of checked terms are computed structurally, so residual metas in
-- erased arguments are never re-elaborated; synthesis is only a fallback.
typeOf :: Context -> Expression -> EraseM Expression
typeOf context expression = case unlocated expression of
    Variable name | Just ty <- Map.lookup name (contextTypes context) -> pure ty
    Annotation _ annotation -> pure annotation
    PrimOp operation -> pure (primitiveOpType operation)
    Application _ function argument -> do
        functionType <- typeOf context function
        case unlocated (weakHeadNormalType context functionType) of
            Pi _ binder _ codomain -> pure (substitute binder argument codomain)
            _ -> failWith (ExpectedFunctionType functionType)
    other -> snd <$> synthesizeIn context other

eraseExpression :: Context -> Expression -> Either EraseError LExpr
eraseExpression context expression = flip evalStateT 0 $ do
    (elaborated, ty) <- synthesizeIn context expression
    eraseAgainst context Map.empty elaborated ty

eraseSelectedDefinitions :: Context -> [Identifier] -> Either [EraseError] LModule
eraseSelectedDefinitions context names = do
    table <- either (Left . pure . ConstructorTableFailure) Right (buildConstructorTable context)
    let results = map eraseDefinition (dedupe names)
    case lefts results of
        [] -> Right (LModule table (Map.fromList [(ldeclName d, d) | Right (Just d) <- results]))
        errors -> Left errors
  where
    dedupe = foldr (\name rest -> name : filter (/= name) rest) []
    eraseDefinition name = case (Map.lookup name (contextTypes context), Map.lookup name (contextValues context)) of
        (Nothing, _) -> Left (MissingDefinitionType name)
        (_, Nothing) -> Left (MissingDefinitionValue name)
        (Just ty, Just value)
            | classifyType context ty /= Computational -> Right Nothing
            | otherwise -> Just . LDecl name <$> evalStateT (eraseAgainst context Map.empty value ty) 0

eraseAgainst :: Context -> Locals -> Expression -> Expression -> EraseM LExpr
eraseAgainst context locals expression expected
    | classifyType context expected /= Computational = pure LUnitErased
    | otherwise = case unlocated expression of
        Variable name -> case Map.lookup name locals of
            Just (RuntimeLocal v) -> pure (LVarRef v)
            Just ErasedLocal -> unsupported
            Nothing
                | Just (PrimOp operation) <- unlocated <$> Map.lookup name (contextValues context) ->
                    erasePrimitive context operation expected
                | otherwise -> pure (LGlobal name)
        Literal literal -> pure (LLit literal)
        Annotation term _ -> eraseAgainst context locals term expected
        PrimOp operation -> erasePrimitive context operation expected
        Lambda _ name _ body -> do
            (domain, codomain) <- case unlocated (weakHeadNormalType context expected) of
                Pi _ binder dom cod
                    | binder == name -> pure (dom, cod)
                    | otherwise -> pure (dom, substitute binder (Variable name) cod)
                _ -> failWith (ExpectedFunctionType expected)
            let context' = extendContextType name domain context
            if classifyType context domain /= Computational
                then eraseAgainst context' (Map.insert name ErasedLocal locals) body codomain
                else do
                    v <- fresh
                    LLam v <$> eraseAgainst context' (Map.insert name (RuntimeLocal v) locals) body codomain
        Let name (Just annotation) value body -> do
            let context' = extendContextDefinition name annotation value context
            if classifyType context annotation /= Computational
                then eraseAgainst context' (Map.insert name ErasedLocal locals) body expected
                else do
                    erasedValue <- eraseAgainst context locals value annotation
                    v <- fresh
                    LLet v erasedValue <$> eraseAgainst context' (Map.insert name (RuntimeLocal v) locals) body expected
        application@(Application _ function argument) -> case spine application [] of
            (Abort, [_, _]) -> pure LUnreachable
            (J, [_, _, _, base, _, _]) -> do
                baseType <- typeOf context base
                eraseAgainst context locals base baseType
            _ -> do
                functionType <- typeOf context function
                case unlocated (weakHeadNormalType context functionType) of
                    Pi _ _ domain _
                        | classifyType context domain /= Computational -> eraseAgainst context locals function functionType
                        | otherwise ->
                            LApp <$> eraseAgainst context locals function functionType <*> eraseAgainst context locals argument domain
                    _ -> failWith (ExpectedFunctionType functionType)
        _ -> unsupported
  where
    unsupported = failWith (UnsupportedErasureExpression expression)
    spine term arguments = case unlocated term of
        Application _ function argument -> spine function (argument : arguments)
        other -> (other, arguments)

-- | A first-class primitive becomes a runtime lambda over its computational
-- operands, ending in a saturated primitive call.
erasePrimitive :: Context -> PrimOp -> Expression -> EraseM LExpr
erasePrimitive context operation expectedType =
    case primRuntimeArity (LPrimPure operation) of
        Nothing -> failWith (UnsupportedErasurePrimitive operation)
        Just arity -> walk arity context expectedType []
  where
    walk arity ctx ty arguments = case unlocated (weakHeadNormalType ctx ty) of
        Pi _ binder domain codomain -> do
            let ctx' = extendContextType binder domain ctx
            if classifyType ctx domain /= Computational
                then walk arity ctx' codomain arguments
                else do
                    v <- fresh
                    LLam v <$> walk arity ctx' codomain (arguments ++ [LVarRef v])
        _
            | length arguments == arity -> pure (LPrim (LPrimPure operation) arguments)
            | otherwise -> failWith (UnsupportedErasurePrimitive operation)
