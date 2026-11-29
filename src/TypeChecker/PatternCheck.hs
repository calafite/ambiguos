{-# LANGUAGE OverloadedStrings #-}

module TypeChecker.PatternCheck
    ( checkCaseBranches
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
    , Statement (..)
    , UniverseLevel (..)
    , Visibility (..)
    )
import Control.Monad (filterM, foldM)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import qualified Data.Text as Text
import Pretty (prettyPrimType)
import Substitution (freshIdentifier, substitute)
import TypeChecker.Meta (freshMeta, freshNamedMeta, unfoldApp, zonk)
import TypeChecker.Types
    ( Context (..)
    , DataInfo (..)
    , Elab
    , TypeError (..)
    , catchElab
    , extendContextDefinition
    , extendContextType
    , throwError
    , weakHeadNormalType
    )
import TypeChecker.Unify (unify)

checkCaseBranches ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    (Context -> Expression -> Expression -> Elab Expression) ->
    (Context -> [Statement] -> Elab (Context, [Statement])) ->
    Context ->
    Expression ->
    Expression ->
    Expression ->
    Maybe (Identifier, Expression) ->
    [CaseBranch] ->
    Elab [CaseBranch]
checkCaseBranches synthesizeElab' checkElab' checkWheres' context elabTarget whnfTargetType expType mMotive branches = do
    zonkedTargetType <- zonk whnfTargetType
    inferredTargetType <- inferMetaTargetType context zonkedTargetType branches
    let targetType = weakHeadNormalType context inferredTargetType
    case targetType of
        PrimType pt -> checkPrimitiveCaseBranches synthesizeElab' checkElab' checkWheres' context pt expType branches
        _ -> checkDataCaseBranches synthesizeElab' checkElab' checkWheres' context elabTarget targetType expType mMotive branches

inferMetaTargetType :: Context -> Expression -> [CaseBranch] -> Elab Expression
inferMetaTargetType context targetType branches = case targetType of
    MetaVar i -> do
        case firstBranchConstructor branches of
            Just constructor ->
                case findConstructorType constructor (Map.toList (contextData context)) of
                    Just (dataName, info) -> do
                        parameters <- mapM (\(_, paramName, parameterType) -> freshNamedMeta (Just paramName) context parameterType) (dataParams info)
                        let inferred = foldl (Application Explicit) (Variable dataName) parameters
                        unify context (MetaVar i) inferred
                        zonk inferred
                    Nothing -> pure targetType
            Nothing -> case firstBranchLiteral branches of
                Just literal -> do
                    let inferred = literalExpressionType literal
                    unify context (MetaVar i) inferred
                    pure inferred
                Nothing -> pure targetType
    _ -> pure targetType
firstBranchConstructor :: [CaseBranch] -> Maybe Identifier
firstBranchConstructor [] = Nothing
firstBranchConstructor (CaseBranch (PatCon constructor _) _ _ : _) = Just constructor
firstBranchConstructor (_ : rest) = firstBranchConstructor rest

firstBranchLiteral :: [CaseBranch] -> Maybe Literal
firstBranchLiteral [] = Nothing
firstBranchLiteral (CaseBranch (PatLit literal) _ _ : _) = Just literal
firstBranchLiteral (_ : rest) = firstBranchLiteral rest

findConstructorType :: Identifier -> [(Identifier, DataInfo)] -> Maybe (Identifier, DataInfo)
findConstructorType _ [] = Nothing
findConstructorType constructor ((dataName, info) : rest)
    | any ((== constructor) . fst) (dataConstructors info) = Just (dataName, info)
    | otherwise = findConstructorType constructor rest

literalExpressionType :: Literal -> Expression
literalExpressionType (LitInt _) = PrimType PTInt
literalExpressionType (LitFloat _) = PrimType PTFloat
literalExpressionType (LitChar _) = PrimType PTChar
literalExpressionType (LitString _) = Application Explicit (Variable (Identifier "List")) (PrimType PTChar)

literalPrimitiveType :: Literal -> Maybe PrimType
literalPrimitiveType (LitInt _) = Just PTInt
literalPrimitiveType (LitFloat _) = Just PTFloat
literalPrimitiveType (LitChar _) = Just PTChar
literalPrimitiveType (LitString _) = Nothing

hasDefaultPattern :: Context -> [CaseBranch] -> Bool
hasDefaultPattern context = any isDefault
  where
    isDefault (CaseBranch pattern rhss _) =
        isIrrefutableInContext context pattern && hasUnconditionalRhs context rhss

isIrrefutableInContext :: Context -> Pattern -> Bool
isIrrefutableInContext _ PatWild = True
isIrrefutableInContext _ (PatVar _) = True
isIrrefutableInContext context (PatAs _ inner) = isIrrefutableInContext context inner
isIrrefutableInContext context (PatCon constructor subPatterns) =
    case findConstructorType constructor (Map.toList (contextData context)) of
        Just (_, dataInfo) ->
            length (dataConstructors dataInfo) == 1
                && all (isIrrefutableInContext context) subPatterns
        Nothing -> False
isIrrefutableInContext _ _ = False

hasUnconditionalRhs :: Context -> [GuardedRhs] -> Bool
hasUnconditionalRhs context = any isUnconditional
  where
    isUnconditional (GuardedRhs guards _) = all isAlwaysTrueGuardExpr guards
    isAlwaysTrueGuardExpr (BoolGuard expr) = isAlwaysTrueGuard expr
    isAlwaysTrueGuardExpr (PatGuard pat _) = isIrrefutableInContext context pat

isAlwaysTrueGuard :: Expression -> Bool
isAlwaysTrueGuard (Located _ inner) = isAlwaysTrueGuard inner
isAlwaysTrueGuard (Variable (Identifier name)) = name == "otherwise" || name == "True"
isAlwaysTrueGuard _ = False

checkPrimitiveCaseBranches ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    (Context -> Expression -> Expression -> Elab Expression) ->
    (Context -> [Statement] -> Elab (Context, [Statement])) ->
    Context ->
    PrimType ->
    Expression ->
    [CaseBranch] ->
    Elab [CaseBranch]
checkPrimitiveCaseBranches synthesizeElab' checkElab' checkWheres' context pt expType branches = do
    let defaultSeen = hasDefaultPattern context branches
    if not defaultSeen
        then throwError (NonExhaustivePatternMatch (Identifier (prettyPrimType pt)) [Identifier "_"])
        else traverse (checkPrimitiveBranch synthesizeElab' checkElab' checkWheres' context pt expType) branches

checkPrimitiveBranch ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    (Context -> Expression -> Expression -> Elab Expression) ->
    (Context -> [Statement] -> Elab (Context, [Statement])) ->
    Context ->
    PrimType ->
    Expression ->
    CaseBranch ->
    Elab CaseBranch
checkPrimitiveBranch synthesizeElab' checkElab' checkWheres' context primitiveType expected (CaseBranch pattern rhss wheres) = do
    let (effectivePattern, branchContext) = case pattern of
            PatVar name -> (PatVar name, extendContextType name (PrimType primitiveType) context)
            PatAs name _ -> (PatVar name, extendContextType name (PrimType primitiveType) context)
            PatWild -> (PatWild, context)
            PatLit (LitInt number) | primitiveType == PTInt -> (PatLit (LitInt number), context)
            PatLit (LitInt number) | primitiveType == PTFloat -> (PatLit (LitFloat (fromIntegral number)), context)
            PatLit literal -> (PatLit literal, context)
            _ -> (pattern, context)
    case effectivePattern of
        PatLit literal | literalPrimitiveType literal /= Just primitiveType ->
            throwError (TypeMismatch (PrimType primitiveType) (literalExpressionType literal))
        PatCon _ _ -> throwError (CannotMatchOnNonDataType (PrimType primitiveType))
        _ -> pure ()
    checkAndRebuildBranch synthesizeElab' checkElab' checkWheres' branchContext expected effectivePattern rhss wheres

checkAndRebuildBranch ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    (Context -> Expression -> Expression -> Elab Expression) ->
    (Context -> [Statement] -> Elab (Context, [Statement])) ->
    Context ->
    Expression ->
    Pattern ->
    [GuardedRhs] ->
    [Statement] ->
    Elab CaseBranch
checkAndRebuildBranch synthesizeElab' checkElab' checkWheres' context expected pattern rhss wheres = do
    (whereContext, elaboratedWheres) <-
        if null wheres
            then pure (context, [])
            else checkWheres' context wheres
    elaboratedRhss <- checkGuardedRhss synthesizeElab' checkElab' whereContext expected rhss
    pure (CaseBranch pattern elaboratedRhss elaboratedWheres)

checkDataCaseBranches ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    (Context -> Expression -> Expression -> Elab Expression) ->
    (Context -> [Statement] -> Elab (Context, [Statement])) ->
    Context ->
    Expression ->
    Expression ->
    Expression ->
    Maybe (Identifier, Expression) ->
    [CaseBranch] ->
    Elab [CaseBranch]
checkDataCaseBranches synthesizeElab' checkElab' checkWheres' context elabTarget whnfTargetType expType mMotive branches = do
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
    let branchConstructors =
            [ c
            | CaseBranch (PatCon c subPatterns) rhss _ <- branches
            , all (isIrrefutableInContext context) subPatterns
            , hasUnconditionalRhs context rhss
            ]
        hasDefault = hasDefaultPattern context branches
        missingConstructors =
            filter (`notElem` branchConstructors) expectedNonAbsurd
        effectiveBranches =
            if hasDefault && null missingConstructors && not (null branchConstructors) && dataTypeName /= Identifier "Void"
                then filter (not . isWildBranch) branches
                else branches
    if not hasDefault && not (null missingConstructors) && dataTypeName /= Identifier "Void"
        then throwError (NonExhaustivePatternMatch dataTypeName missingConstructors)
        else traverse
            ( checkBranch
                synthesizeElab'
                checkElab'
                checkWheres'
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
            effectiveBranches
  where
    isWildBranch (CaseBranch PatWild _ _) = True
    isWildBranch _ = False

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
    let w = weakHeadNormalType context expr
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
    (Context -> [Statement] -> Elab (Context, [Statement])) ->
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
checkBranch synthesizeElab' checkElab' checkWheres' context elabTarget dataInfo paramArgs indexArgs dataTypeName whnfTargetType mMotive expType (CaseBranch pat rhss wheres) = do
    let (con, argPatterns, vars) = branchPatternInfo pat
    if con == Identifier "_"
        then case pat of
            PatAs name inner -> do
                let context' = extendContextType name whnfTargetType context
                branch <- checkBranch synthesizeElab' checkElab' checkWheres' context' elabTarget dataInfo paramArgs indexArgs dataTypeName whnfTargetType mMotive expType (CaseBranch inner rhss wheres)
                pure branch { branchPattern = pat }
            _ -> do
                let extContext = case pat of
                        PatVar v -> extendContextType v whnfTargetType context
                        _ -> context
                checkAndRebuildBranch synthesizeElab' checkElab' checkWheres' extContext expType pat rhss wheres
        else do
            checked <- checkConstructorBranch synthesizeElab' checkElab' checkWheres' context elabTarget dataInfo paramArgs indexArgs dataTypeName whnfTargetType mMotive expType con argPatterns vars rhss wheres
            pure checked { branchPattern = pat }

branchPatternInfo :: Pattern -> (Identifier, [Pattern], [Identifier])
branchPatternInfo pattern = case pattern of
    PatCon constructor patterns ->
        ( constructor
        , patterns
        , [case child of
            PatVar name -> name
            _ -> Identifier ("_pat" <> Text.pack (show index))
         | (index, child) <- zip [(0 :: Int) ..] patterns]
        )
    PatVar name -> (name, [], [])
    PatAs _ _ -> (Identifier "_", [], [])
    _ -> (Identifier "_", [], [])

checkConstructorBranch ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    (Context -> Expression -> Expression -> Elab Expression) ->
    (Context -> [Statement] -> Elab (Context, [Statement])) ->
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
    [Statement] ->
    Elab CaseBranch
checkConstructorBranch synthesizeElab' checkElab' checkWheres' context elabTarget dataInfo paramArgs _indexArgs dataTypeName whnfTargetType mMotive expType con argPatterns vars rhss wheres = do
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
    checkAndRebuildBranch synthesizeElab' checkElab' checkWheres' refContext branchExpected (PatCon con (map PatVar vars)) rhss wheres

checkGuardedRhss ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    (Context -> Expression -> Expression -> Elab Expression) ->
    Context ->
    Expression ->
    [GuardedRhs] ->
    Elab [GuardedRhs]
checkGuardedRhss _ _ _ _ [] = pure [GuardedRhs [] (Hole Nothing)]
checkGuardedRhss synthesizeElab' checkElab' context expected rhss =
    mapM (checkOneGuardedRhs synthesizeElab' checkElab' context expected) rhss

checkOneGuardedRhs ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    (Context -> Expression -> Expression -> Elab Expression) ->
    Context ->
    Expression ->
    GuardedRhs ->
    Elab GuardedRhs
checkOneGuardedRhs synthesizeElab' checkElab' context expected (GuardedRhs guards body) = do
    (elaboratedGuards, bodyContext) <-
        foldM (checkGuard synthesizeElab' checkElab') ([], context) guards
    elaboratedBody <- checkElab' bodyContext body expected
    pure (GuardedRhs elaboratedGuards elaboratedBody)

checkGuard ::
    (Context -> Expression -> Elab (Expression, Expression)) ->
    (Context -> Expression -> Expression -> Elab Expression) ->
    ([Guard], Context) ->
    Guard ->
    Elab ([Guard], Context)
checkGuard _ checkElab' (guards, guardContext) (BoolGuard expression) = do
    elaboratedGuard <- checkElab' guardContext expression (Variable (Identifier "Bool"))
    pure (guards ++ [BoolGuard elaboratedGuard], guardContext)
checkGuard synthesizeElab' _ (guards, guardContext) (PatGuard pattern expression) = do
    (elaboratedExpression, expressionType) <- synthesizeElab' guardContext expression
    patternContext <- bindNestedPattern guardContext pattern expressionType
    pure (guards ++ [PatGuard pattern elaboratedExpression], patternContext)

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

allocateNestedNames :: Context -> Int -> [Identifier]
allocateNestedNames context count = go (Set.fromList (contextLocals context)) 0
  where
    go _ index | index >= count = []
    go used index =
        let name = freshIdentifier (Identifier ("_nested" <> Text.pack (show index))) used
         in name : go (Set.insert name used) (index + 1)

peelConstructorArgs :: Context -> [Identifier] -> Expression -> Elab ([Expression], Expression)
peelConstructorArgs _ [] ty = pure ([], ty)
peelConstructorArgs ctx (v : vs) ty = do
    let wTy = weakHeadNormalType ctx ty
    case wTy of
        Pi Explicit param dom codom -> do
            (rest, finalCodom) <- peelConstructorArgs ctx vs (substitute param (Variable v) codom)
            pure (dom : rest, finalCodom)
        Pi Implicit param _ codom -> do
            m <- freshNamedMeta (Just param) ctx (Universe (UFixed (-1)))
            peelConstructorArgs ctx (v : vs) (substitute param m codom)
        Pi Instance param _ codom -> do
            m <- freshNamedMeta (Just param) ctx (Universe (UFixed (-1)))
            peelConstructorArgs ctx (v : vs) (substitute param m codom)
        other ->
            throwError (ExpectedFunctionType other)
