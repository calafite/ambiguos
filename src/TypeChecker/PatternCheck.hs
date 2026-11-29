{-# LANGUAGE OverloadedStrings #-}

module TypeChecker.PatternCheck
    ( peelConstructorArgs
    , isConNonAbsurd
    , extractConIndexArgs
    , unifyIndexArgs
    , checkCaseBranches
    , checkPrimitiveCaseBranches
    , checkDataCaseBranches
    , checkBranch
    , checkConstructorBranch
    ) where

import AST
    ( CaseBranch (..)
    , Expression (..)
    , Guard (..)
    , GuardedRhs (..)
    , Identifier (..)
    , Literal (..)
    , Pattern (..)
    , PrimType (..)
    , UniverseLevel (..)
    , Visibility (..)
    )
import Control.Monad (filterM, foldM)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import qualified Data.Text as Text
import Evaluation (evaluateWeakHeadNormalForm)
import Substitution (freshIdentifier, substitute)
import TypeChecker.Meta (freshMeta, unfoldApp, zonk)
import TypeChecker.Types
    ( Context (..)
    , DataInfo (..)
    , Elab
    , TypeError (..)
    , catchElab
    , extendContextDefinition
    , extendContextType
    , throwError
    , typeConstructorContext
    )
import TypeChecker.Unify (unify)

checkCaseBranches ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    (Context -> Expression -> Expression -> Elab Expression) ->
    Context ->
    Expression ->
    Expression ->
    Expression ->
    Maybe (Identifier, Expression) ->
    [CaseBranch] ->
    Elab [CaseBranch]
checkCaseBranches synthesizeElab' checkElab' context elabTarget whnfTargetType expType mMotive branches = do
    zonkedTargetType <- zonk whnfTargetType
    inferredTargetType <- inferMetaTargetType context zonkedTargetType branches
    let targetType = evaluateWeakHeadNormalForm (contextEnv (typeConstructorContext context)) inferredTargetType
    case targetType of
        PrimType pt -> checkPrimitiveCaseBranches synthesizeElab' checkElab' context pt expType branches
        _ -> checkDataCaseBranches synthesizeElab' checkElab' context elabTarget targetType expType mMotive branches

inferMetaTargetType :: Context -> Expression -> [CaseBranch] -> Elab Expression
inferMetaTargetType context targetType branches = case targetType of
    MetaVar i -> do
        case firstConstructor branches of
            Just constructor ->
                case findConstructorType constructor (Map.toList (contextData context)) of
                    Just (dataName, info) -> do
                        parameters <- mapM (\(_, _, parameterType) -> freshMeta context parameterType) (dataParams info)
                        let inferred = foldl (Application Explicit) (Variable dataName) parameters
                        unify context (MetaVar i) inferred
                        zonk inferred
                    Nothing -> pure targetType
            Nothing -> case firstLiteral branches of
                Just literal -> do
                    let inferred = literalType literal
                    unify context (MetaVar i) inferred
                    pure inferred
                Nothing -> pure targetType
    _ -> pure targetType
  where
    firstConstructor [] = Nothing
    firstConstructor (CaseBranch (PatCon constructor _) _ _ : _) = Just constructor
    firstConstructor (_ : rest) = firstConstructor rest

    firstLiteral [] = Nothing
    firstLiteral (CaseBranch (PatLit literal) _ _ : _) = Just literal
    firstLiteral (_ : rest) = firstLiteral rest

    findConstructorType _ [] = Nothing
    findConstructorType constructor ((dataName, info) : rest)
        | any ((== constructor) . fst) (dataConstructors info) = Just (dataName, info)
        | otherwise = findConstructorType constructor rest

    literalType (LitInt _) = PrimType PTInt
    literalType (LitFloat _) = PrimType PTFloat
    literalType (LitChar _) = PrimType PTChar
    literalType (LitString _) = Application Explicit (Variable (Identifier "List")) (PrimType PTChar)

checkPrimitiveCaseBranches ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    (Context -> Expression -> Expression -> Elab Expression) ->
    Context ->
    PrimType ->
    Expression ->
    [CaseBranch] ->
    Elab [CaseBranch]
checkPrimitiveCaseBranches synthesizeElab' checkElab' context pt expType branches = do
    let defaultSeen = any (\(CaseBranch pat _ _) -> case pat of { PatWild -> True; PatVar _ -> True; _ -> False }) branches
    if not defaultSeen
        then throwError (NonExhaustivePatternMatch (Identifier (Text.pack (show pt))) [Identifier "_"])
        else traverse checkOne branches
  where
    checkOne (CaseBranch pat rhss _) = do
        let (effectivePat, branchContext) = case pat of
                PatVar n -> (PatVar n, extendContextType n (PrimType pt) context)
                PatAs n _ -> (PatVar n, extendContextType n (PrimType pt) context)
                PatWild -> (PatWild, context)
                PatLit (LitInt n) | pt == PTInt -> (PatLit (LitInt n), context)
                PatLit (LitInt n) | pt == PTFloat -> (PatLit (LitFloat (fromIntegral n)), context)
                PatLit lit -> (PatLit lit, context)
                _ -> (pat, context)
        case effectivePat of
            PatLit lit | literalPrimType lit /= Just pt -> throwError (TypeMismatch (PrimType pt) (literalType lit))
            PatCon _ _ -> throwError (CannotMatchOnNonDataType (PrimType pt))
            _ -> pure ()
        elabRhss <- checkGuardedRhss synthesizeElab' checkElab' branchContext expType rhss
        pure (CaseBranch effectivePat elabRhss [])
    literalType (LitInt _) = PrimType PTInt
    literalType (LitFloat _) = PrimType PTFloat
    literalType (LitChar _) = PrimType PTChar
    literalType (LitString _) = Application Explicit (Variable (Identifier "List")) (PrimType PTChar)
    literalPrimType (LitInt _) = Just PTInt
    literalPrimType (LitFloat _) = Just PTFloat
    literalPrimType (LitChar _) = Just PTChar
    literalPrimType (LitString _) = Nothing

checkDataCaseBranches ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    (Context -> Expression -> Expression -> Elab Expression) ->
    Context ->
    Expression ->
    Expression ->
    Expression ->
    Maybe (Identifier, Expression) ->
    [CaseBranch] ->
    Elab [CaseBranch]
checkDataCaseBranches synthesizeElab' checkElab' context elabTarget whnfTargetType expType mMotive branches = do
    let (headExpr, typeArgs) = unfoldApp whnfTargetType
    dataTypeName <- case headExpr of
        Variable ident -> pure ident
        VoidType -> pure (Identifier "Void")
        other -> throwError (CannotMatchOnNonDataType other)
    dataInfo <- case Map.lookup dataTypeName (contextData context) of
        Just info -> pure info
        Nothing -> throwError (CannotMatchOnNonDataType headExpr)
    let numParams = length (dataParams dataInfo)
        (paramArgs, indexArgs) = splitAt numParams typeArgs
        paramArgsExprs = map snd paramArgs
        indexArgsExprs = map snd indexArgs
        expectedConstructors = map fst (dataConstructors dataInfo)
    expectedNonAbsurd <-
        filterM
            ( \cName ->
                isConNonAbsurd
                    context
                    dataInfo
                    paramArgsExprs
                    indexArgsExprs
                    dataTypeName
                    cName
            )
            expectedConstructors
    let branchConstructors = [c | CaseBranch (PatCon c _) _ _ <- branches]
        hasDefault = any (\(CaseBranch p _ _) -> case p of { PatWild -> True; PatVar _ -> True; _ -> False }) branches
        missingConstructors =
            filter (`notElem` branchConstructors) expectedNonAbsurd
    if not hasDefault && not (null missingConstructors) && dataTypeName /= Identifier "Void"
        then throwError (NonExhaustivePatternMatch dataTypeName missingConstructors)
        else traverse
            ( checkBranch
                synthesizeElab'
                checkElab'
                context
                elabTarget
                dataInfo
                paramArgsExprs
                indexArgsExprs
                dataTypeName
                whnfTargetType
                mMotive
                expType
            )
            branches

isConNonAbsurd ::
    Context ->
    DataInfo ->
    [Expression] ->
    [Expression] ->
    Identifier ->
    Identifier ->
    Elab Bool
isConNonAbsurd context dataInfo paramArgs indexArgs dataTypeName cName = do
    localConType <-
        case lookup cName (dataConstructors dataInfo) of
            Just ty -> pure ty
            Nothing -> throwError (UnknownConstructor dataTypeName cName)
    conIndexArgs <- extractConIndexArgs context localConType paramArgs dataTypeName
    case conIndexArgs of
        Just cargs -> do
            result <-
                catchElab
                    ( unifyIndexArgs context cargs indexArgs >> pure True
                    )
                    (const (pure False))
            pure result
        Nothing -> pure False

extractConIndexArgs ::
    Context -> Expression -> [Expression] -> Identifier -> Elab (Maybe [Expression])
extractConIndexArgs context expr paramArgs dataTypeName = do
    let env = contextEnv (typeConstructorContext context)
        w = evaluateWeakHeadNormalForm env expr
    case w of
        Pi _ _ _ codom -> extractConIndexArgs context codom paramArgs dataTypeName
        VoidType | dataTypeName == Identifier "Void" -> pure (Just [])
        other ->
            let (headExpr, allArgs) = unfoldApp other
             in case headExpr of
                    Variable dt
                        | dt == dataTypeName ->
                            let numParams = length paramArgs
                                (_, cargs) = splitAt numParams allArgs
                             in pure (Just (map snd cargs))
                    _ -> pure Nothing

unifyIndexArgs :: Context -> [Expression] -> [Expression] -> Elab ()
unifyIndexArgs _ [] [] = pure ()
unifyIndexArgs context (c : cs) (t : ts) = do
    unify context c t
    unifyIndexArgs context cs ts
unifyIndexArgs _ _ _ = pure ()

checkBranch ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    (Context -> Expression -> Expression -> Elab Expression) ->
    Context ->
    Expression ->
    DataInfo ->
    [Expression] ->
    [Expression] ->
    Identifier ->
    Expression ->
    Maybe (Identifier, Expression) ->
    Expression ->
    CaseBranch ->
    Elab CaseBranch
checkBranch synthesizeElab' checkElab' context elabTarget dataInfo paramArgs indexArgs dataTypeName whnfTargetType mMotive expType (CaseBranch pat rhss _) = do
    let (con, argPatterns, vars) = case pat of
            PatCon c ps -> (c, ps, [case p of { PatVar v -> v; _ -> Identifier ("_pat" <> Text.pack (show i)) } | (i, p) <- zip [(0 :: Int) ..] ps])
            PatVar c -> (c, [], [])
            PatAs _ _ -> (Identifier "_", [], [])
            _ -> (Identifier "_", [], [])
    if con == Identifier "_"
        then case pat of
            PatAs name inner -> do
                let context' = extendContextType name whnfTargetType context
                branch <- checkBranch synthesizeElab' checkElab' context' elabTarget dataInfo paramArgs indexArgs dataTypeName whnfTargetType mMotive expType (CaseBranch inner rhss [])
                pure branch { branchPattern = pat }
            _ -> do
                let extContext = case pat of
                        PatVar v -> extendContextType v whnfTargetType context
                        _ -> context
                elabRhss <- checkGuardedRhss synthesizeElab' checkElab' extContext expType rhss
                pure (CaseBranch pat elabRhss [])
        else do
            checked <- checkConstructorBranch synthesizeElab' checkElab' context elabTarget dataInfo paramArgs indexArgs dataTypeName whnfTargetType mMotive expType con argPatterns vars rhss
            pure checked { branchPattern = pat }

checkConstructorBranch ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    (Context -> Expression -> Expression -> Elab Expression) ->
    Context ->
    Expression ->
    DataInfo ->
    [Expression] ->
    [Expression] ->
    Identifier ->
    Expression ->
    Maybe (Identifier, Expression) ->
    Expression ->
    Identifier ->
    [Pattern] ->
    [Identifier] ->
    [GuardedRhs] ->
    Elab CaseBranch
checkConstructorBranch synthesizeElab' checkElab' context elabTarget dataInfo paramArgs _indexArgs dataTypeName whnfTargetType mMotive expType con argPatterns vars rhss = do
    localConType <-
        case lookup con (dataConstructors dataInfo) of
            Just ty -> pure ty
            Nothing -> throwError (UnknownConstructor dataTypeName con)
    let paramNames = map (\(_, p, _) -> p) (dataParams dataInfo)
        conSubst = foldr (\(p, a) acc -> substitute p a acc) localConType (zip paramNames paramArgs)
    (explicitArgTypes, _) <- peelConstructorArgs context vars conSubst
    fallbackArgTypes <- mapM (\_ -> freshMeta context (Universe (UFixed (-1)))) (drop (length explicitArgTypes) vars)
    let allArgTypes = explicitArgTypes ++ fallbackArgTypes
    let extContext =
            foldr (\(v, ty) ctx -> extendContextType v ty ctx) context (zip vars allArgTypes)
    nestedContext <- foldM (\ctx (pat, ty) -> bindNestedPattern ctx pat ty) extContext (zip argPatterns allArgTypes)
    let
        conApp =
            foldl
                (Application Explicit)
                (foldl
                    (Application Implicit)
                    (Variable con)
                    paramArgs
                )
                (map Variable vars)
        (refContext, branchExpected) =
            case (elabTarget, mMotive) of
                (Variable targetVar, Just (mv, mtype)) ->
                    ( extendContextDefinition targetVar whnfTargetType conApp nestedContext
                    , substitute targetVar conApp (substitute mv conApp mtype)
                    )
                (Variable targetVar, Nothing) ->
                    ( extendContextDefinition targetVar whnfTargetType conApp nestedContext
                    , substitute targetVar conApp expType
                    )
                (_, Just (mv, mtype)) ->
                    (nestedContext, substitute mv conApp mtype)
                _ -> (nestedContext, expType)
    elabRhss <- checkGuardedRhss synthesizeElab' checkElab' refContext branchExpected rhss
    pure (CaseBranch (PatCon con (map PatVar vars)) elabRhss [])

checkGuardedRhss ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    (Context -> Expression -> Expression -> Elab Expression) ->
    Context ->
    Expression ->
    [GuardedRhs] ->
    Elab [GuardedRhs]
checkGuardedRhss _ _ _ _ [] = pure [GuardedRhs [] (Hole Nothing)]
checkGuardedRhss synthesizeElab' checkElab' context expected rhss = mapM checkOne rhss
  where
    checkOne (GuardedRhs guards body) = do
        (elabGuards, bodyContext) <- foldM checkGuard ([], context) guards
        elabBody <- checkElab' bodyContext body expected
        pure (GuardedRhs elabGuards elabBody)

    checkGuard (guards, guardContext) (BoolGuard expression) = do
        elabGuard <- checkElab' guardContext expression (Variable (Identifier "Bool"))
        pure (guards ++ [BoolGuard elabGuard], guardContext)
    checkGuard (guards, guardContext) (PatGuard pattern expression) = do
        (elabExpression, expressionType) <- synthesizeElab' guardContext expression
        patternContext <- bindNestedPattern guardContext pattern expressionType
        pure (guards ++ [PatGuard pattern elabExpression], patternContext)

bindNestedPattern :: Context -> Pattern -> Expression -> Elab Context
bindNestedPattern context pattern ty = case pattern of
    PatVar name -> pure (extendContextType name ty context)
    PatAs name inner -> bindNestedPattern (extendContextType name ty context) inner ty
    PatCon con children -> do
        let (typeHead, typeArgs) = unfoldApp ty
        dataName <- case typeHead of
            Variable name -> pure name
            _ -> throwError (CannotMatchOnNonDataType ty)
        dataInfo <- maybe (throwError (CannotMatchOnNonDataType ty)) pure (Map.lookup dataName (contextData context))
        conType <- maybe (throwError (UnknownConstructor dataName con)) pure (lookup con (dataConstructors dataInfo))
        let paramNames = map (\(_, name, _) -> name) (dataParams dataInfo)
            paramArgs = map snd (take (length paramNames) typeArgs)
            instantiated = foldr (\(name, arg) result -> substitute name arg result) conType (zip paramNames paramArgs)
            names = allocateNestedNames context (length children)
        (childTypes, _) <- peelConstructorArgs context names instantiated
        if length children /= length childTypes
            then throwError (ArityMismatch con (length childTypes) (length children))
            else foldM
                (\ctx (child, name, childType) ->
                    bindNestedPattern (extendContextType name childType ctx) child childType)
                context
                (zip3 children names childTypes)
    PatWild -> pure context
    _ -> pure context
  where
    allocateNestedNames ctx count = go (Set.fromList (contextLocals ctx)) 0
      where
        go _ i | i >= count = []
        go used i =
            let name = freshIdentifier (Identifier ("_nested" <> Text.pack (show i))) used
             in name : go (Set.insert name used) (i + 1)

peelConstructorArgs :: Context -> [Identifier] -> Expression -> Elab ([Expression], Expression)
peelConstructorArgs _ [] ty = pure ([], ty)
peelConstructorArgs ctx (v : vs) ty = do
    let env = contextEnv (typeConstructorContext ctx)
        wTy = evaluateWeakHeadNormalForm env ty
    case wTy of
        Pi Explicit param dom codom -> do
            (rest, finalCodom) <- peelConstructorArgs ctx vs (substitute param (Variable v) codom)
            pure (dom : rest, finalCodom)
        Pi Implicit param _ codom -> do
            m <- freshMeta ctx (Universe (UFixed (-1)))
            peelConstructorArgs ctx (v : vs) (substitute param m codom)
        Pi Instance param _ codom -> do
            m <- freshMeta ctx (Universe (UFixed (-1)))
            peelConstructorArgs ctx (v : vs) (substitute param m codom)
        other ->
            throwError (ExpectedFunctionType other)
