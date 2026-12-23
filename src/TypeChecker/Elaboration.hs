{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-11-16
-- modified: 2026-12-23

module TypeChecker.Elaboration (
    tupleValue,
    checkIsType,
    synthesizeElab,
    checkElab,
    builtinTypeSignature,
) where

import AST (
    CaseBranch (..),
    Clause (..),
    Expression (..),
    Guard (..),
    GuardedRhs (..),
    Identifier (..),
    Literal (..),
    Pattern (..),
    PrimOp (..),
    PrimType (..),
    QuotientConstant (..),
    RecordField (..),
    RecordInfo (..),
    Statement (..),
    UniverseLevel (..),
    Visibility (..),
    fieldFunctionName,
    recordUpdateBinder,
 )
import Control.Applicative ((<|>))
import Control.Monad (when)
import Control.Monad.State.Strict (gets, modify)
import Data.Char (isAlpha)
import Data.List (nub)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import qualified Data.Text as Text
import Diagnostics (SourceSpan)
import Evaluation.Primitive (isIOPrimOp)
import Evaluation.Strict (
    StrictEvalError (..),
    StrictValue (..),
    defaultByRunStepLimit,
    evalStrictClosedErased,
    renderStrictError,
    renderStrictValue,
 )
import Substitution (freeVariables, freshLocalIdentifier, substitute)
import TypeChecker.Meta (
    freshMeta,
    freshMetaId,
    orderedMetaIds,
    recordMeta,
    solvePattern,
    stripLocated,
    unfoldApp,
    zonk,
 )
import TypeChecker.Mutual (ElabOps (..), checkWhereBlockElab)
import TypeChecker.Operators (numericBinary, numericNegation)
import TypeChecker.PatternCheck (checkCaseBranches)
import TypeChecker.PropGuard (guardPropElimination, inspectsConstructors, verifyPropCase)
import TypeChecker.ProofErasure (strictErasure)
import TypeChecker.Primitives (
    isPathConstant,
    isQuotientConstant,
    lowestTypeSort,
    numericOperator,
    pathSignature,
    primitiveOpType,
    primitiveTypeArity,
    propositionSort,
 )
import TypeChecker.Types (
    Context (..),
    DataInfo (..),
    Elab,
    ElabState (..),
    MetaInfo (..),
    TypeDiagnostic (..),
    TypeError (..),
    UnivConstraint (..),
    catchElab,
    extendContextLet,
    extendContextType,
    localSpan,
    lookupVisible,
    recordRunFact,
    resolveAlias,
    throwError,
    typeConstructorContext,
    weakHeadNormalType,
 )

import TypeChecker.Unify (instantiateLeadingImplicits, solvePendingInstances, unify, unifySubtype)
import TypeChecker.Universe (
    addUnivConstraint,
    extractSort,
    extractUniverse,
    extractUniverseLevel,
    freshUnivVar,
    isPropLevel,
    simplifyUMax,
 )

listCharType :: Expression
listCharType = Application Explicit (Variable (Identifier "List")) (PrimType PTChar)

{- | the type of a partly applied path eliminator whose motive may be a proposition.

the eliminator takes its motive after the type and the left end, and a motive
that returns a proposition is as valid as one that returns a type or a value of
a higher universe, because an identity proof is a proof and can move a proof.
the lift out of a quotient takes its target after the carrier and the relation
and may likewise return a proposition. given such a constant applied to those
two arguments and its type, this returns the same type with the motive or the
target allowed to be the proposition sort, and nothing for any other
expression. the caller tries the ordinary type first.
-}
propositionMotiveType :: Expression -> Expression -> Maybe Expression
propositionMotiveType function functionType = case (unfoldApp function, functionType) of
    ((J, [_, _]), Pi visibility parameter motiveType rest) -> do
        proposition <- motiveIntoProposition motiveType
        pure (Pi visibility parameter proposition rest)
    ((Quotient QuotientLift, [_, _]), Pi visibility parameter targetType rest) -> do
        proposition <- motiveIntoProposition targetType
        pure (Pi visibility parameter proposition rest)
    _ -> Nothing

-- | replace the sort a motive type ends in by the proposition sort, when it ends in a type universe.
motiveIntoProposition :: Expression -> Maybe Expression
motiveIntoProposition motiveType = case motiveType of
    Pi visibility parameter domain codomain -> Pi visibility parameter domain <$> motiveIntoProposition codomain
    Universe level | not (isPropLevel level) -> Just (Universe propositionSort)
    _ -> Nothing

{- | returns the resolved signature for a core type-level builtin.
compiler consumers share the binder identities established for elaboration.
-}
builtinTypeSignature :: Expression -> Maybe Expression
builtinTypeSignature expression = case expression of
    PrimType PTIO -> Just primitiveTypeArity
    PrimType PTArray -> Just primitiveTypeArity
    _ -> pathSignature expression lowestTypeSort lowestTypeSort

tupleValue :: [Expression] -> Expression
tupleValue [] = Variable (Identifier "unit")
tupleValue [x] = x
tupleValue (x : xs) = Application Explicit (Application Explicit (Variable (Identifier "Pair")) x) (tupleValue xs)

checkIsType :: Context -> Expression -> Elab (Expression, Expression)
checkIsType context expression =
    let typeCtx = typeConstructorContext context
     in case expression of
            Located sp inner -> localSpan sp (checkIsType context inner)
            Tuple [] -> synthesizeElab typeCtx (Variable (Identifier "Unit"))
            Tuple [x] -> checkIsType context x
            _ | Just listType <- listTypeSugar expression -> checkIsType context listType
            Tuple (x : xs) -> do
                (left, leftUniverse) <- checkIsType context x
                (right, rightUniverse) <- checkIsType context (Tuple xs)
                levelL <- extractUniverse context leftUniverse
                levelR <- extractUniverse context rightUniverse
                pure (Application Explicit (Application Explicit (Variable (Identifier "Pair")) left) right, Universe (simplifyUMax levelL levelR))
            _ -> do
                -- only a type head shared with a constructor needs an explicit
                -- type interpretation. elsewhere, each argument's expected
                -- type determines whether a shared name denotes a type or term.
                (elab, universe) <-
                    if headsConstructorNamedType context expression
                        then synthesizeConstructorNamedType context expression
                        else synthesizeElab context expression
                _ <- extractSort typeCtx universe
                pure (elab, universe)

synthesizeElab :: Context -> Expression -> Elab (Expression, Expression)
synthesizeElab context expression = case expression of
    Located sp inner -> localSpan sp (synthesizeElab context inner)
    Variable identifier -> synthesizeVariable context identifier
    Universe lvl -> synthesizeUniverse lvl
    Identity -> synthesizeUnappliedConstant expression
    Reflexivity -> synthesizeUnappliedConstant expression
    J -> synthesizeUnappliedConstant expression
    Quotient _ -> synthesizeUnappliedConstant expression
    Abort -> synthesizeUnappliedConstant expression
    VoidType -> pure (VoidType, Universe (UFixed (-1)))
    ByRun rawBool -> synthesizeByRun context rawBool
    Literal (LitInt n) -> pure (Literal (LitInt n), PrimType PTInt)
    Literal (LitFloat _) -> pure (expression, PrimType PTFloat)
    Literal (LitChar _) -> pure (expression, PrimType PTChar)
    Literal (LitString _) -> pure (expression, listCharType)
    Tuple [] -> synthesizeElab context (Variable (Identifier "unit"))
    Tuple elements -> synthesizeTuple context elements
    PrimType PTIO -> pure (PrimType PTIO, primitiveTypeArity)
    PrimType PTArray -> pure (PrimType PTArray, primitiveTypeArity)
    PrimType primitiveType -> pure (PrimType primitiveType, Universe (UFixed (-1)))
    PrimOp operation -> pure (expression, primitiveOpType operation)
    MetaVar i -> synthesizeMetaVariable context i
    Hole mName -> synthesizeHole context mName
    Annotation term annotationType -> synthesizeAnnotation context term annotationType
    Let param maybeDeclaredType defExpr body -> synthesizeLet context param maybeDeclaredType defExpr body
    Case target mMotive branches -> synthesizeCase context target mMotive branches
    Projection expr field -> synthesizeProjection context expr field
    RecordLiteral recName fieldValues -> synthesizeRecordLiteral context recName fieldValues
    Application Explicit (Application Explicit (Variable op) left) right
        | numericOperator op -> numericBinary synthesizeElab context op left right
    Application Explicit (PrimOp negation) operand
        | negation `elem` [IntNeg, FloatNeg] -> numericNegation synthesizeElab context operand
    Pi vis parameter domain codomain -> synthesizePi context vis parameter domain codomain
    Application Explicit function argument -> synthesizeApplication context function argument
    Application Implicit function argument -> synthesizeImplicitApplication context function argument
    Application Instance function argument -> synthesizeInstanceApplication context function argument
    Lambda vis parameter (Just parameterType) body -> synthesizeLambda context vis parameter (Just parameterType) body
    Lambda vis parameter Nothing body -> synthesizeLambda context vis parameter Nothing body

synthesizeVariable :: Context -> Identifier -> Elab (Expression, Expression)
synthesizeVariable context identifier =
    case lookupVisible identifier context of
        Right rawType -> instantiateLeadingImplicits context (Variable identifier) rawType
        Left err -> case qualifiedProjection context identifier of
            Just (record, field) -> synthesizeProjection context (Variable record) field
            Nothing -> throwError err

{- | resolves a qualified name as a record projection when no matching import
exists and its head names a record value.
-}
qualifiedProjection :: Context -> Identifier -> Maybe (Identifier, Identifier)
qualifiedProjection context (Identifier name) =
    let (qualifier, field) = Text.breakOnEnd "." name
        record = Identifier (Text.dropEnd 1 qualifier)
     in if Text.null qualifier || Text.null field || Text.null (unIdentifier record)
            then Nothing
            else case lookupVisible record context of
                Right _ -> Just (record, Identifier field)
                Left _ -> Nothing

{- | synthesizes an implicit or instance application head without inserting
leading parameter metas, preserving named-argument alignment and making
repeated elaboration idempotent.
-}
synthesizeApplicationHead :: Context -> Expression -> Elab (Expression, Expression)
synthesizeApplicationHead context expression = case expression of
    Located sp inner -> localSpan sp (synthesizeApplicationHead context inner)
    Variable identifier
        | Right rawType <- lookupVisible identifier context ->
            pure (Variable identifier, rawType)
    _ -> synthesizeElab context expression

synthesizeUniverse :: UniverseLevel -> Elab (Expression, Expression)
synthesizeUniverse lvl = do
    case lvl of
        UFixed n -> pure (Universe (UFixed n), Universe (UFixed (n + 1)))
        UVar u -> do
            u' <- freshUnivVar
            addUnivConstraint (ULt (UVar u) (UVar u'))
            pure (Universe (UVar u), Universe (UVar u'))
        UMax l1 l2 -> do
            u' <- freshUnivVar
            addUnivConstraint (ULt l1 (UVar u'))
            addUnivConstraint (ULt l2 (UVar u'))
            pure (Universe (UMax l1 l2), Universe (UVar u'))
        USucc l -> do
            u' <- freshUnivVar
            addUnivConstraint (ULt l (UVar u'))
            pure (Universe (USucc l), Universe (UVar u'))
synthesizeTuple :: Context -> [Expression] -> Elab (Expression, Expression)
synthesizeTuple context elements = synthesizeElab context (tupleValue elements)
synthesizeMetaVariable :: Context -> Int -> Elab (Expression, Expression)
synthesizeMetaVariable context i = do
    substMap <- gets metaSubst
    case Map.lookup i substMap of
        Just term -> synthesizeElab context term
        Nothing -> do
            reg <- gets metaRegistry
            case Map.lookup i reg of
                Just info -> pure (MetaVar i, metaInfoExpected info)
                Nothing -> do
                    tMeta <- freshMeta context (Universe (UFixed (-1)))
                    pure (MetaVar i, tMeta)
synthesizeHole :: Context -> Maybe Identifier -> Elab (Expression, Expression)
synthesizeHole context mName = do
    tMeta <- freshMeta context (Universe (UFixed (-1)))
    mId <- freshMetaId
    recordMeta True mId mName context tMeta
    pure (MetaVar mId, tMeta)
synthesizeAnnotation :: Context -> Expression -> Expression -> Elab (Expression, Expression)
synthesizeAnnotation context term annotationType = do
    (elabAnnType, annTypeUniverse) <- checkIsType context annotationType
    _ <- extractUniverseLevel context annTypeUniverse
    elabTerm <- checkElab context term elabAnnType
    pure (elabTerm, elabAnnType)

synthesizeByRun :: Context -> Expression -> Elab (Expression, Expression)
synthesizeByRun context rawBool = do
    elabBool <- checkElab context rawBool (Variable (Identifier "Bool"))
    solvePendingInstances
    zonkedBool <- zonk elabBool
    let active = contextActiveDefinitions context
        localSet = Set.fromList (contextLocals context)
        visitedGlobals = reachableGlobals context zonkedBool
        localOffenders =
            nub
                [ v
                | v <- Set.toList (freeVariables zonkedBool) ++ visitedGlobals
                , Set.member v localSet
                , Set.notMember v active
                ]
    if not (null (orderedMetaIds zonkedBool)) || containsHole zonkedBool || not (null localOffenders)
        then throwError (ByRunNotClosed zonkedBool localOffenders)
        else pure ()
    let activeOffenders = nub [name | name <- visitedGlobals, Set.member name active]
    if not (null activeOffenders)
        then throwError (ByRunUnstratified zonkedBool activeOffenders)
        else pure ()
    let reachableExprs =
            zonkedBool
                : [ defExpr
                  | name <- visitedGlobals
                  , Just defExpr <- [Map.lookup name (contextValues context)]
                  ]
    case foldr (\expr acc -> acc <|> findImpureInExpr expr) Nothing reachableExprs of
        Just impureOp -> throwError (ByRunImpure zonkedBool impureOp)
        Nothing -> pure ()
    let ctorNames =
            Set.fromList
                [ con
                | info <- Map.elems (contextData context)
                , (con, _) <- dataConstructors info
                ]
    existingFacts <- gets elabRunFacts
    case evalStrictClosedErased (strictErasure context) defaultByRunStepLimit (contextValues context) ctorNames zonkedBool of
        Right (SValCon (Identifier "True") [], stepsUsed) -> do
            let usedFactNames = Set.fromList [n | (n, _, _) <- contextRunFacts context ++ existingFacts]
                baseIdx = length (contextRunFacts context) + length existingFacts
                factName = freshLocalIdentifier (Identifier ("_byRun_" <> Text.pack (show baseIdx))) usedFactNames
                idBoolType =
                    Application
                        Explicit
                        ( Application
                            Explicit
                            (Application Explicit Identity (Variable (Identifier "Bool")))
                            zonkedBool
                        )
                        (Variable (Identifier "True"))
            recordRunFact factName zonkedBool stepsUsed
            pure (ByRun zonkedBool, idBoolType)
        Right (val, _) -> throwError (ByRunDidNotReturnTrue zonkedBool (renderStrictValue val))
        Left (StrictStepLimitExceeded limit) -> throwError (ByRunStepLimitExceeded zonkedBool limit)
        Left (StrictImpureIO op) -> throwError (ByRunImpure zonkedBool op)
        Left err -> throwError (ByRunEvaluationFailed zonkedBool (renderStrictError err))

reachableGlobals :: Context -> Expression -> [Identifier]
reachableGlobals context root = go Set.empty (Set.toList (freeVariables root)) []
  where
    go _ [] acc = reverse acc
    go seen (ident : rest) acc
        | Set.member ident seen = go seen rest acc
        | otherwise =
            let canon = resolveAlias context ident
                seen' = Set.insert ident (Set.insert canon seen)
                acc' = if canon == ident then ident : acc else canon : ident : acc
                deps = case Map.lookup canon (contextValues context) of
                    Just defExpr -> Set.toList (freeVariables defExpr)
                    Nothing -> case Map.lookup ident (contextValues context) of
                        Just defExpr -> Set.toList (freeVariables defExpr)
                        Nothing -> []
             in go seen' (deps ++ rest) acc'

containsHole :: Expression -> Bool
containsHole expr = case expr of
    Hole _ -> True
    Application _ f a -> containsHole f || containsHole a
    Lambda _ _ mTy body -> maybe False containsHole mTy || containsHole body
    Pi _ _ d c -> containsHole d || containsHole c
    Let _ mTy d b -> maybe False containsHole mTy || containsHole d || containsHole b
    Case target mMotive branches ->
        containsHole target
            || maybe False (containsHole . snd) mMotive
            || any branchHole branches
      where
        branchHole (CaseBranch _ rhss wheres) = any rhsHole rhss || any stmtHole wheres
        rhsHole (GuardedRhs guards body) = any guardHole guards || containsHole body
        guardHole (BoolGuard g) = containsHole g
        guardHole (PatGuard _ g) = containsHole g
        stmtHole (Definition _ _ mTy e) = maybe False containsHole mTy || containsHole e
        stmtHole (FunctionDefinition _ _ mTy cs) = maybe False containsHole mTy || any clauseHole cs
        stmtHole (FunctionClause c) = clauseHole c
        stmtHole (TypeSignature _ ty) = containsHole ty
        stmtHole _ = False
        clauseHole (Clause _ _ rhss ws) = any rhsHole rhss || any stmtHole ws
    Annotation t ty -> containsHole t || containsHole ty
    ByRun inner -> containsHole inner
    Located _ inner -> containsHole inner
    Projection term _ -> containsHole term
    RecordLiteral _ fields -> any (containsHole . snd) fields
    Tuple elems -> any containsHole elems
    _ -> False

findImpureInExpr :: Expression -> Maybe PrimOp
findImpureInExpr expr = case expr of
    PrimOp op | isIOPrimOp op -> Just op
    PrimType PTIO -> Just IOPure
    Application _ f a -> findImpureInExpr f <|> findImpureInExpr a
    Lambda _ _ mTy body -> (mTy >>= findImpureInExpr) <|> findImpureInExpr body
    Pi _ _ d c -> findImpureInExpr d <|> findImpureInExpr c
    Let _ mTy d b -> (mTy >>= findImpureInExpr) <|> findImpureInExpr d <|> findImpureInExpr b
    Case target mMotive branches ->
        findImpureInExpr target
            <|> (mMotive >>= findImpureInExpr . snd)
            <|> foldr (<|>) Nothing (map branchImpure branches)
      where
        branchImpure (CaseBranch _ rhss wheres) =
            foldr (<|>) Nothing (map rhsImpure rhss)
                <|> foldr (<|>) Nothing (map stmtImpure wheres)
        rhsImpure (GuardedRhs guards body) =
            foldr (<|>) Nothing (map guardImpure guards) <|> findImpureInExpr body
        guardImpure (BoolGuard g) = findImpureInExpr g
        guardImpure (PatGuard _ g) = findImpureInExpr g
        stmtImpure (Definition _ _ mTy e) = (mTy >>= findImpureInExpr) <|> findImpureInExpr e
        stmtImpure (FunctionDefinition _ _ mTy cs) = (mTy >>= findImpureInExpr) <|> foldr (<|>) Nothing (map clauseImpure cs)
        stmtImpure (FunctionClause c) = clauseImpure c
        stmtImpure (TypeSignature _ ty) = findImpureInExpr ty
        stmtImpure _ = Nothing
        clauseImpure (Clause _ _ rhss ws) =
            foldr (<|>) Nothing (map rhsImpure rhss) <|> foldr (<|>) Nothing (map stmtImpure ws)
    Annotation t ty -> findImpureInExpr t <|> findImpureInExpr ty
    ByRun inner -> findImpureInExpr inner
    Located _ inner -> findImpureInExpr inner
    Projection term _ -> findImpureInExpr term
    RecordLiteral _ fields -> foldr (<|>) Nothing (map (findImpureInExpr . snd) fields)
    Tuple elems -> foldr (<|>) Nothing (map findImpureInExpr elems)
    _ -> Nothing
synthesizeLet :: Context -> Identifier -> Maybe Expression -> Expression -> Expression -> Elab (Expression, Expression)
synthesizeLet context param maybeDeclaredType defExpr body = do
    (elabDef, defType) <- case maybeDeclaredType of
        Just declaredType -> do
            (elabDeclType, typeUniverse) <- checkIsType context declaredType
            _ <- extractUniverseLevel context typeUniverse
            zonkedDeclType <- zonk elabDeclType
            elabVal <- checkElab context defExpr zonkedDeclType
            pure (elabVal, zonkedDeclType)
        Nothing -> do
            (elabVal, rawType) <- synthesizeElab context defExpr
            zonkedType <- zonk rawType
            pure (elabVal, zonkedType)
    zonkedDef <- zonk elabDef
    zonkedDefType <- zonk defType
    let extContext = extendContextLet param zonkedDefType zonkedDef context
        extContextWithLocal = extContext{contextLocals = param : contextLocals context}
    (elabBody, bodyType) <- synthesizeElab extContextWithLocal body
    zonkedBody <- zonk elabBody
    zonkedBodyType <- zonk bodyType
    let finalType = substitute param zonkedDef zonkedBodyType
    pure (Let param (Just zonkedDefType) zonkedDef zonkedBody, finalType)
synthesizeCase :: Context -> Expression -> Maybe (Identifier, Expression) -> [CaseBranch] -> Elab (Expression, Expression)
synthesizeCase context target mMotive branches = do
    retMeta <- freshMeta context (Universe (UFixed (-1)))
    elabCase <- checkElab context (Case target mMotive branches) retMeta
    zonkedRet <- zonk retMeta
    pure (elabCase, zonkedRet)
synthesizeProjection :: Context -> Expression -> Identifier -> Elab (Expression, Expression)
synthesizeProjection context expr field = do
    case expr of
        Variable (Identifier moduleName)
            | let qualifiedName = Identifier (moduleName <> "." <> unIdentifier field)
            , Map.member qualifiedName (contextTypes context) ->
                synthesizeElab context (Variable qualifiedName)
        _ -> do
            (elabExpr, rawType) <- synthesizeElab context expr
            exprType <- zonk rawType
            recordInfo <- projectedRecord context field exprType
            let fieldFunction = fieldFunctionName (recordName recordInfo) field
            fieldFunctionType <- case Map.lookup fieldFunction (contextTypes context) of
                Just ty -> pure ty
                Nothing -> throwError (UnboundVariable fieldFunction)
            (instantiated, instantiatedType) <- instantiateLeadingImplicits context (Variable fieldFunction) fieldFunctionType
            zonkedType <- zonk instantiatedType
            case weakHeadNormalType context zonkedType of
                Pi visibility parameter domain codomain -> do
                    elabRecord <- checkElab context elabExpr domain >>= zonk
                    pure (Application visibility instantiated elabRecord, substitute parameter elabRecord codomain)
                other -> throwError (ExpectedFunctionType other)

{- | finds the record type for a projection from the receiver type, or from a
unique declaring record when the receiver type is not yet known.
-}
projectedRecord :: Context -> Identifier -> Expression -> Elab RecordInfo
projectedRecord context field exprType =
    case unfoldApp (weakHeadNormalType context exprType) of
        (Variable typeName, _) -> case Map.lookup (resolveAlias context typeName) (contextRecords context) of
            Just recordInfo
                | hasField recordInfo -> pure recordInfo
                | otherwise -> throwError (UnknownField field typeName)
            Nothing -> throwError (ExpectedDataType exprType)
        (MetaVar meta, [])
            | [recordInfo] <- filter hasField (Map.elems (contextRecords context)) -> do
                parameters <- mapM (\(_, _, parameterType) -> freshMeta context parameterType) (recordParams recordInfo)
                let recordType = foldl (Application Explicit) (Variable (recordName recordInfo)) parameters
                solvePattern context meta [] recordType
                pure recordInfo
        _ -> throwError (ExpectedDataType exprType)
  where
    hasField recordInfo = any ((== field) . recordFieldName) (recordFields recordInfo)

{- | builds a record constructor application for a record type head, or updates
the record value named by another head.
-}
synthesizeRecordLiteral :: Context -> Identifier -> [(Identifier, Expression)] -> Elab (Expression, Expression)
synthesizeRecordLiteral context recName fieldValues =
    case Map.lookup (resolveAlias context recName) (contextRecords context) of
        Just recInfo -> synthesizeRecordConstruction context recName recInfo fieldValues
        Nothing -> synthesizeRecordUpdate context recName fieldValues

synthesizeRecordConstruction :: Context -> Identifier -> RecordInfo -> [(Identifier, Expression)] -> Elab (Expression, Expression)
synthesizeRecordConstruction context recName recInfo fieldValues = do
    let declaredFields = map recordFieldName (recordFields recInfo)
        givenFields = map fst fieldValues
    case [field | field <- givenFields, length (fieldPath field) > 1] of
        field : _ -> throwError (NestedFieldInLiteral field recName)
        [] -> pure ()
    case filter (`notElem` declaredFields) givenFields of
        field : _ -> throwError (UnknownField field recName)
        [] -> pure ()
    case duplicates givenFields of
        field : _ -> throwError (DuplicateField field recName)
        [] -> pure ()
    let valueMap = Map.fromList fieldValues
    ordered <-
        traverse
            ( \field ->
                case Map.lookup field valueMap of
                    Just value -> pure value
                    Nothing -> throwError (MissingField field recName)
            )
            declaredFields
    let constructor = Variable (recordConName recInfo)
        applied = foldl (Application Explicit) constructor ordered
    synthesizeElab context applied

{- | rebuilds a record after updating one or more field paths, retaining
unchanged fields and rejecting updates that leave dependent fields ill-typed.
-}
synthesizeRecordUpdate :: Context -> Identifier -> [(Identifier, Expression)] -> Elab (Expression, Expression)
synthesizeRecordUpdate context subject updates = do
    (_, rawSubjectType) <- synthesizeElab context (Variable subject)
    subjectType <- zonk rawSubjectType
    recInfo <- case unfoldApp (weakHeadNormalType context subjectType) of
        (Variable typeName, _)
            | Just info <- Map.lookup (resolveAlias context typeName) (contextRecords context) -> pure info
        _ -> throwError (NotARecordValue subject subjectType)
    let recName = recordName recInfo
        fields = recordFields recInfo
        declaredFields = map recordFieldName fields
        paths = [(fieldPath field, value) | (field, value) <- updates]
        groups = Map.fromListWith (flip (++)) [(first, [(rest, value)]) | (first : rest, value) <- paths]
        updatedFields = [field | field <- declaredFields, Map.member field groups]
    case [first | (first : _, _) <- paths, first `notElem` declaredFields] of
        field : _ -> throwError (UnknownField field recName)
        [] -> pure ()
    case duplicates (map fst updates) ++ [field | (field, group) <- Map.toList groups, length group > 1, any (null . fst) group] of
        field : _ -> throwError (DuplicateField field recName)
        [] -> pure ()
    case [ (updated, recordFieldName field)
         | field <- fields
         , not (Map.member (recordFieldName field) groups)
         , updated <- updatedFields
         , Set.member updated (freeVariables (recordFieldType field))
         ] of
        (updated, dependent) : _ -> throwError (RecordUpdateDependency recName updated dependent)
        [] -> pure ()
    let copyName field = Identifier (unIdentifier field <> "#")
        newValue field = case Map.lookup field groups of
            Nothing -> Variable (copyName field)
            Just [([], value)] -> value
            Just nested ->
                Let
                    recordUpdateBinder
                    Nothing
                    (Variable (copyName field))
                    (RecordLiteral recordUpdateBinder [(joinFieldPath rest, value) | (rest, value) <- nested])
        rebuilt = foldl (Application Explicit) (Variable (recordConName recInfo)) (map newValue declaredFields)
        branch = CaseBranch (PatCon (recordConName recInfo) (map (PatVar . copyName) declaredFields)) [GuardedRhs [] rebuilt] []
    elaborated <- checkElab context (Case (Variable subject) Nothing [branch]) subjectType
    pure (elaborated, subjectType)

-- | extracts nested field names while excluding operator fields.
fieldPath :: Identifier -> [Identifier]
fieldPath (Identifier path) = case Text.uncons path of
    Just (first, _)
        | isAlpha first || first == '_' -> map Identifier (Text.splitOn "." path)
    _ -> [Identifier path]

joinFieldPath :: [Identifier] -> Identifier
joinFieldPath = Identifier . Text.intercalate "." . map unIdentifier

-- | returns duplicated names once each in their original order.
duplicates :: [Identifier] -> [Identifier]
duplicates names = nub [name | (index, name) <- zip [0 :: Int ..] names, name `elem` take index names]

-- | synthesize a dependent product, keeping proposition-valued codomains impredicative.
synthesizePi :: Context -> Visibility -> Identifier -> Expression -> Expression -> Elab (Expression, Expression)
synthesizePi context vis parameter domain codomain = do
    (elabDomain, domainUniverse) <- checkIsType context domain
    levelI <- extractUniverse context domainUniverse
    let extendedContext = extendContextType parameter elabDomain context
    (elabCodomain, codomainUniverse) <- checkIsType extendedContext codomain
    levelJ <- extractUniverse extendedContext codomainUniverse
    let productLevel = if levelJ == UFixed (-2) then UFixed (-2) else simplifyUMax levelI levelJ
    pure (Pi vis parameter elabDomain elabCodomain, Universe productLevel)
synthesizeApplication :: Context -> Expression -> Expression -> Elab (Expression, Expression)
synthesizeApplication context function argument
    | constant <- stripLocated function
    , isPathConstant constant =
        synthesizePathFamily context constant argument
synthesizeApplication context function argument = do
    elaboratedFunction@(functionExpression, functionType) <- synthesizeElab context function
    case propositionMotiveType functionExpression functionType of
        Nothing -> applyExplicitArgument context elaboratedFunction argument
        Just propositionType ->
            catchElab
                (applyExplicitArgument context elaboratedFunction argument)
                ( \typeFailure ->
                    catchElab
                        (applyExplicitArgument context (functionExpression, propositionType) argument)
                        (const (throwError (diagError typeFailure)))
                )

{- | the type of a path constant that is not applied yet, which ranges over the
lowest type universe. an application reads the sort of its first argument
instead, and any other expression has no such signature.
-}
synthesizeUnappliedConstant :: Expression -> Elab (Expression, Expression)
synthesizeUnappliedConstant constant = case pathSignature constant lowestTypeSort lowestTypeSort of
    Just signature -> pure (constant, signature)
    Nothing -> throwError (ExpectedFunctionType constant)

{- | applies the identity type, reflexivity, the path eliminator or the empty
eliminator to the type it ranges over.

that type may be a proposition or live in any type universe, and the sort it
lives in decides the sort of the rest of the signature, so the argument is read
first and the signature is built over its sort. the path eliminator also gets a
fresh sort for its motive result; a motive that returns a proposition is tried
by the caller of the next argument.
-}
synthesizePathFamily :: Context -> Expression -> Expression -> Elab (Expression, Expression)
synthesizePathFamily context constant argument = do
    (elaboratedDomain, domainLevel) <- elaboratePathDomain context argument
    when (isQuotientConstant constant && isPropLevel domainLevel) (throwError (QuotientOfProposition elaboratedDomain))
    resultLevel <- UVar <$> freshUnivVar
    case pathSignature constant domainLevel resultLevel of
        Just (Pi _ parameter _ codomain) ->
            pure (Application Explicit constant elaboratedDomain, substitute parameter elaboratedDomain codomain)
        _ -> throwError (ExpectedFunctionType constant)

{- | elaborates the type a path constant ranges over and reads its sort.

a hole has no type to read the sort from, and inventing a level variable for it
leaves a constraint that no solution satisfies once the hole is solved by a
type of the lowest universe. a hole is therefore checked against that universe,
as a type written without a level always was, and any other type is read for the
sort it lives in.
-}
elaboratePathDomain :: Context -> Expression -> Elab (Expression, UniverseLevel)
elaboratePathDomain context argument
    | isHoleExpression argument = do
        elaboratedHole <- checkElab context argument (Universe lowestTypeSort)
        pure (elaboratedHole, lowestTypeSort)
    | otherwise = do
        (elaboratedDomain, domainUniverse) <- checkIsType context argument
        domainLevel <- extractSort (typeConstructorContext context) domainUniverse
        pure (elaboratedDomain, domainLevel)

-- | tells whether an expression is a hole, looking through source locations.
isHoleExpression :: Expression -> Bool
isHoleExpression expression = case stripLocated expression of
    Hole _ -> True
    _ -> False

{- | applies an elaborated function to an explicit argument checked against its
domain.
-}
applyExplicitArgument :: Context -> (Expression, Expression) -> Expression -> Elab (Expression, Expression)
applyExplicitArgument context (fnExpr, functionType) argument = do
    (instantiatedFn, fnType) <- instantiateLeadingImplicits context fnExpr functionType
    zonkedType <- zonk fnType
    case weakHeadNormalType context zonkedType of
        Pi Explicit parameter domain codomain -> do
            elabArg <- checkElab context argument domain
            -- the argument can determine a deferred instance type, allowing
            -- later arguments and the result type to be elaborated correctly.
            resolveReadyInstances
            zonkedArg <- zonk elabArg
            pure (Application Explicit instantiatedFn zonkedArg, substitute parameter zonkedArg codomain)
        MetaVar i -> do
            paramDomain <- freshMeta context (Universe (UFixed (-1)))
            codomainMeta <- freshMeta context (Universe (UFixed (-1)))
            let placeholder =
                    freshLocalIdentifier
                        (Identifier "_")
                        (Set.unions [Set.fromList (contextLocals context), freeVariables paramDomain, freeVariables codomainMeta])
                assumedPi = Pi Explicit placeholder paramDomain codomainMeta
            solvePattern context i [] assumedPi
            elabArg <- checkElab context argument paramDomain
            zonkedArg <- zonk elabArg
            pure (Application Explicit instantiatedFn zonkedArg, substitute placeholder zonkedArg codomainMeta)
        nonFunctionType ->
            throwError (ExpectedFunctionType nonFunctionType)

-- | resolves deferred instance arguments whose types are now known.
resolveReadyInstances :: Elab ()
resolveReadyInstances = do
    pending <- gets pendingInstances
    if null pending then pure () else solvePendingInstances

synthesizeImplicitApplication :: Context -> Expression -> Expression -> Elab (Expression, Expression)
synthesizeImplicitApplication context = synthesizeNonExplicitApplication context Implicit
synthesizeInstanceApplication :: Context -> Expression -> Expression -> Elab (Expression, Expression)
synthesizeInstanceApplication context = synthesizeNonExplicitApplication context Instance
synthesizeNonExplicitApplication :: Context -> Visibility -> Expression -> Expression -> Elab (Expression, Expression)
synthesizeNonExplicitApplication context visibility function argument = do
    elaboratedFunction <- synthesizeApplicationHead context function
    applyNonExplicitArgument context visibility elaboratedFunction argument

{- | applies an elaborated function to an implicit or instance argument checked
against its domain.
-}
applyNonExplicitArgument :: Context -> Visibility -> (Expression, Expression) -> Expression -> Elab (Expression, Expression)
applyNonExplicitArgument context visibility (fnExpr, functionType) argument = do
    zonkedType <- zonk functionType
    case weakHeadNormalType context zonkedType of
        Pi piVisibility parameter domain codomain
            | piVisibility == visibility -> do
                elabArg <- checkElab context argument domain
                zonkedArg <- zonk elabArg
                pure (Application visibility fnExpr zonkedArg, substitute parameter zonkedArg codomain)
        otherType ->
            throwError (UnexpectedNonExplicitArgument visibility otherType)

synthesizeLambda :: Context -> Visibility -> Identifier -> Maybe Expression -> Expression -> Elab (Expression, Expression)
synthesizeLambda context vis parameter (Just parameterType) body = do
    (elabParamType, _) <- checkIsType context parameterType
    let avoid =
            Set.unions
                [ Map.keysSet (contextTypes context)
                , Set.fromList (contextLocals context)
                , Set.delete parameter (freeVariables body)
                ]
        targetParameter =
            if parameter == Identifier "_" || Set.member parameter avoid
                then freshLocalIdentifier (if parameter == Identifier "_" then Identifier "_x" else parameter) avoid
                else parameter
        body' =
            if targetParameter == parameter
                then body
                else substitute parameter (Variable targetParameter) body
        extendedContext = extendContextType targetParameter elabParamType context
    (bodyExpr, bodyType) <- synthesizeElab extendedContext body'
    (bodyTypeExpr, _) <- checkIsType extendedContext bodyType
    pure (Lambda vis targetParameter (Just elabParamType) bodyExpr, Pi vis targetParameter elabParamType bodyTypeExpr)
synthesizeLambda context vis parameter Nothing body = do
    -- the binder type may itself be a universe, as with polymorphic type input.
    parameterUniverse <- freshUnivVar
    parameterType <- freshMeta context (Universe (UVar parameterUniverse))
    let avoid =
            Set.unions
                [ Map.keysSet (contextTypes context)
                , Set.fromList (contextLocals context)
                , Set.delete parameter (freeVariables body)
                ]
        targetParameter =
            if parameter == Identifier "_" || Set.member parameter avoid
                then freshLocalIdentifier (if parameter == Identifier "_" then Identifier "_x" else parameter) avoid
                else parameter
        body' =
            if targetParameter == parameter
                then body
                else substitute parameter (Variable targetParameter) body
        extendedContext = extendContextType targetParameter parameterType context
    (bodyExpr, bodyType) <- synthesizeElab extendedContext body'
    zonkedParameterType <- zonk parameterType
    zonkedBodyType <- zonk bodyType
    pure
        ( Lambda vis targetParameter (Just zonkedParameterType) bodyExpr
        , Pi vis targetParameter zonkedParameterType zonkedBodyType
        )

checkElab :: Context -> Expression -> Expression -> Elab Expression
checkElab context (Located spanInfo expression) expected =
    checkLocated context spanInfo expression expected
checkElab context expression expected = do
    zonkedExpected <- zonk expected
    checkExpression context expression zonkedExpected (weakHeadNormalType context zonkedExpected)

checkLocated :: Context -> SourceSpan -> Expression -> Expression -> Elab Expression
checkLocated context spanInfo expression expected = do
    -- retain the term span through the final consistency check so diagnostics
    -- point to the expression that triggered the failure.
    previous <- gets activeSpan
    modify (\state -> state{activeSpan = Just spanInfo})
    result <- checkElab context expression expected
    modify (\state -> state{activeSpan = previous})
    pure result

checkExpression :: Context -> Expression -> Expression -> Expression -> Elab Expression
checkExpression context expression zonkedExpected whnfExpected = case (expression, whnfExpected) of
    (Tuple elements, _) -> checkTuple context elements whnfExpected
    (Literal (LitInt number), PrimType PTInt) -> pure (Literal (LitInt number))
    (Literal (LitInt number), PrimType PTFloat) -> pure (Literal (LitFloat (fromIntegral number)))
    (Literal (LitFloat number), PrimType PTFloat) -> pure (Literal (LitFloat number))
    (Literal (LitChar character), PrimType PTChar) -> pure (Literal (LitChar character))
    (Literal (LitString stringValue), ty) | ty == listCharType -> pure (Literal (LitString stringValue))
    (Hole name, _) -> checkHole context name zonkedExpected
    (Lambda Explicit parameter maybeType body, Pi Explicit binder domain codomain) ->
        checkLambda context Explicit parameter maybeType body binder domain codomain
    (Lambda Implicit parameter maybeType body, Pi Implicit binder domain codomain) ->
        checkLambda context Implicit parameter maybeType body binder domain codomain
    (Lambda Instance parameter maybeType body, Pi Instance binder domain codomain) ->
        checkLambda context Instance parameter maybeType body binder domain codomain
    (Lambda Explicit parameter maybeType body, MetaVar metaId) ->
        checkLambdaAgainstMeta context Explicit parameter maybeType body metaId
    (Lambda Implicit parameter maybeType body, MetaVar metaId) ->
        checkLambdaAgainstMeta context Implicit parameter maybeType body metaId
    (Lambda Instance parameter maybeType body, MetaVar metaId) ->
        checkLambdaAgainstMeta context Instance parameter maybeType body metaId
    (otherExpression, Pi Implicit binder domain codomain) ->
        checkInsertedLambda context Implicit binder domain codomain otherExpression
    (otherExpression, Pi Instance binder domain codomain) ->
        checkInsertedLambda context Instance binder domain codomain otherExpression
    (Case target motive branches, _) -> checkCase context target motive branches whnfExpected
    (Let parameter maybeType definition body, _) -> checkLet context parameter maybeType definition body whnfExpected
    (Lambda _ _ _ _, notPiType) -> throwError (ExpectedFunctionType notPiType)
    (Reflexivity, _)
        | (Identity, [(_, typeA), (_, lhs), (_, rhs)]) <- unfoldApp whnfExpected -> do
            unify context lhs rhs
            zonkedA <- zonk typeA
            zonkedLhs <- zonk lhs
            pure (Application Explicit (Application Explicit Reflexivity zonkedA) zonkedLhs)
    -- in a type position, a name shared by a data type and constructor denotes
    -- the data type, matching signature interpretation.
    (otherExpression, Universe _)
        | Just listType <- listTypeSugar otherExpression -> checkElab context listType zonkedExpected
    (otherExpression, Universe _)
        | headsConstructorNamedType context otherExpression -> do
            (elaborated, synthesizedType) <- synthesizeConstructorNamedType context otherExpression
            unifySubtype context synthesizedType zonkedExpected
            pure elaborated
    (otherExpression, _) -> checkFallback context otherExpression zonkedExpected

{- | interprets a singleton list as a list type when checking a type, and as a
list literal in term position.
-}
listTypeSugar :: Expression -> Maybe Expression
listTypeSugar expression = case stripLocated expression of
    Application Explicit function rest
        | Variable (Identifier "[]") <- stripLocated rest
        , Application Explicit cons element <- stripLocated function
        , Variable (Identifier ":") <- stripLocated cons ->
            Just (Application Explicit (Variable (Identifier "List")) element)
    _ -> Nothing

{- | synthesizes applications headed by a name shared by a data type and
constructor, using each parameter type to disambiguate its arguments.
-}
synthesizeConstructorNamedType :: Context -> Expression -> Elab (Expression, Expression)
synthesizeConstructorNamedType context expression = case expression of
    Located sp inner -> localSpan sp (synthesizeConstructorNamedType context inner)
    Application Explicit function argument -> do
        elaboratedFunction <- synthesizeConstructorNamedType context function
        applyExplicitArgument context elaboratedFunction argument
    Application visibility function argument -> do
        elaboratedFunction <-
            if isApplication function
                then synthesizeConstructorNamedType context function
                else synthesizeApplicationHead (typeConstructorContext context) function
        applyNonExplicitArgument context visibility elaboratedFunction argument
    _ -> synthesizeElab (typeConstructorContext context) expression
  where
    isApplication candidate = case candidate of
        Located _ inner -> isApplication inner
        Application{} -> True
        _ -> False

headsConstructorNamedType :: Context -> Expression -> Bool
headsConstructorNamedType context expression = case unfoldApp (stripLocatedExpression expression) of
    (Variable name, _) ->
        let resolvedName = resolveAlias context name
         in Map.member resolvedName (contextData context)
                && any (elem resolvedName . map fst . dataConstructors) (Map.elems (contextData context))
    _ -> False
  where
    stripLocatedExpression (Located _ inner) = stripLocatedExpression inner
    stripLocatedExpression other = other

checkTuple :: Context -> [Expression] -> Expression -> Elab Expression
checkTuple context elements expected = case elements of
    [] -> checkElab context (Variable (Identifier "unit")) expected
    _ -> case expected of
        Universe _ -> fst <$> checkIsType context (Tuple elements)
        _ -> checkElab context (tupleValue elements) expected

checkHole :: Context -> Maybe Identifier -> Expression -> Elab Expression
checkHole context name expected = do
    metaId <- freshMetaId
    recordMeta True metaId name context expected
    pure (MetaVar metaId)

{- | elaborate a case expression: synthesize the scrutinee, check the optional
motive and every branch, then check elimination from propositions once the
branches have solved the scrutinee type. fails with the first branch or
elimination diagnostic.
-}
checkCase :: Context -> Expression -> Maybe (Identifier, Expression) -> [CaseBranch] -> Expression -> Elab Expression
checkCase context target motive branches expected = do
    (elaboratedTarget, rawTargetType) <- synthesizeElab context target
    zonkedTargetType <- zonk rawTargetType
    let whnfTargetType = weakHeadNormalType context zonkedTargetType
        ops = ElabOps synthesizeElab checkElab checkIsType
    (elabMotive, expectedAfterMotive) <- case motive of
        Nothing -> pure (Nothing, expected)
        Just (mv, mtype) -> do
            let avoid = Set.union (Map.keysSet (contextTypes context)) (Set.fromList (contextLocals context))
                mv' =
                    if mv /= Identifier "_" && Set.member mv avoid
                        then freshLocalIdentifier mv avoid
                        else mv
                mtype' =
                    if mv' == mv
                        then mtype
                        else substitute mv (Variable mv') mtype
                motiveCtx = extendContextType mv' whnfTargetType context
            (elabMtype0, _) <- checkIsType motiveCtx mtype'
            elabMtype <- zonk elabMtype0
            unifySubtype context (substitute mv' elaboratedTarget elabMtype) expected
            zonkedExpected <- zonk expected
            pure (Just (mv', elabMtype), weakHeadNormalType context zonkedExpected)
    elaboratedBranches <- checkCaseBranches synthesizeElab checkElab (checkWhereBlockElab ops) context elaboratedTarget whnfTargetType expectedAfterMotive elabMotive branches
    let elaboratedCase = Case elaboratedTarget elabMotive elaboratedBranches
    settledTargetType <- settleType context rawTargetType
    settledExpected <- settleType context expectedAfterMotive
    checkPropCase context settledTargetType settledExpected elaboratedCase
    pure elaboratedCase

{- | normalize a type after solving, so later checks see what the branches learned.
the scrutinee type of a local function without a signature is only known once
its patterns have been elaborated.
-}
settleType :: Context -> Expression -> Elab Expression
settleType context unsettled = weakHeadNormalType context <$> zonk unsettled

{- | find the proposition a type names, if its datatype is declared in Prop.
returns nothing for every other type, including unsolved metavariables.
-}
propositionName :: Context -> Expression -> Elab (Maybe Identifier)
propositionName context targetType = case unfoldApp targetType of
    (Variable typeName, _) -> case Map.lookup (resolveAlias context typeName) (contextData context) of
        Just info -> do
            universe <- extractUniverse context (dataUniverse info)
            pure (if universe == UFixed (-2) then Just (resolveAlias context typeName) else Nothing)
        Nothing -> pure Nothing
    _ -> pure Nothing

{- | ask the trusted kernel to check elimination from proposition-valued data.
a result that is not a proof must satisfy the large elimination rule. the whole
case is also verified once it is fully solved; the core gate that covers every
definition and repl expression has the final word.
-}
checkPropCase :: Context -> Expression -> Expression -> Expression -> Elab ()
checkPropCase context targetType expected caseExpression = do
    proposition <- propositionName context targetType
    case proposition of
        Nothing -> pure ()
        Just dataName -> do
            (_, resultSort) <- checkIsType context expected
            resultUniverse <- extractUniverse context resultSort
            when (resultUniverse /= UFixed (-2) && inspectsConstructors context caseExpression) (guardPropElimination context dataName)
            verifyPropCase context expected caseExpression

checkLet :: Context -> Identifier -> Maybe Expression -> Expression -> Expression -> Expression -> Elab Expression
checkLet context parameter maybeDeclaredType definition body expected = do
    (elaboratedDefinition, definitionType) <- case maybeDeclaredType of
        Just declaredType -> do
            (elaboratedType, typeUniverse) <- checkIsType context declaredType
            _ <- extractUniverseLevel context typeUniverse
            zonkedType <- zonk elaboratedType
            elaboratedValue <- checkElab context definition zonkedType
            pure (elaboratedValue, zonkedType)
        Nothing -> do
            (elaboratedValue, rawType) <- synthesizeElab context definition
            zonkedType <- zonk rawType
            pure (elaboratedValue, zonkedType)
    zonkedDefinition <- zonk elaboratedDefinition
    zonkedDefinitionType <- zonk definitionType
    let extendedContext = extendContextLet parameter zonkedDefinitionType zonkedDefinition context
        extendedContextWithLocal = extendedContext{contextLocals = parameter : contextLocals context}
    elaboratedBody <- checkElab extendedContextWithLocal body expected
    zonkedBody <- zonk elaboratedBody
    pure (Let parameter (Just zonkedDefinitionType) zonkedDefinition zonkedBody)

checkLambda :: Context -> Visibility -> Identifier -> Maybe Expression -> Expression -> Identifier -> Expression -> Expression -> Elab Expression
checkLambda context visibility parameter maybeDeclaredType body binder domain codomain = do
    case maybeDeclaredType of
        Just declaredType -> do
            (elaboratedType, typeUniverse) <- checkIsType context declaredType
            _ <- extractUniverseLevel context typeUniverse
            unify context elaboratedType domain
        Nothing -> pure ()
    let avoid =
            Set.unions
                [ Map.keysSet (contextTypes context)
                , Set.fromList (contextLocals context)
                , Set.delete binder (freeVariables codomain)
                , Set.delete parameter (freeVariables body)
                ]
        targetParameter =
            if parameter == Identifier "_" || Set.member parameter avoid
                then freshLocalIdentifier (if parameter == Identifier "_" then Identifier "_x" else parameter) avoid
                else parameter
        body' =
            if targetParameter == parameter
                then body
                else substitute parameter (Variable targetParameter) body
        substitutedCodomain = substitute binder (Variable targetParameter) codomain
        extendedContext = extendContextType targetParameter domain context
    elaboratedBody <- checkElab extendedContext body' substitutedCodomain
    pure (Lambda visibility targetParameter (Just domain) elaboratedBody)

checkLambdaAgainstMeta :: Context -> Visibility -> Identifier -> Maybe Expression -> Expression -> Int -> Elab Expression
checkLambdaAgainstMeta context visibility parameter maybeDeclaredType body metaId = do
    domain <- case maybeDeclaredType of
        Just declaredType -> do
            (elaboratedType, _) <- checkIsType context declaredType
            zonk elaboratedType
        Nothing -> freshMeta context (Universe (UFixed (-1)))
    let avoid =
            Set.unions
                [ Map.keysSet (contextTypes context)
                , Set.fromList (contextLocals context)
                , Set.delete parameter (freeVariables body)
                ]
        targetParameter =
            if parameter == Identifier "_" || Set.member parameter avoid
                then freshLocalIdentifier (if parameter == Identifier "_" then Identifier "_x" else parameter) avoid
                else parameter
        body' =
            if targetParameter == parameter
                then body
                else substitute parameter (Variable targetParameter) body
    codomain <- freshMeta (extendContextType targetParameter domain context) (Universe (UFixed (-1)))
    solvePattern context metaId [] (Pi visibility targetParameter domain codomain)
    checkElab context (Lambda visibility targetParameter maybeDeclaredType body') (Pi visibility targetParameter domain codomain)

checkInsertedLambda :: Context -> Visibility -> Identifier -> Expression -> Expression -> Expression -> Elab Expression
checkInsertedLambda context visibility binder domain codomain expression = do
    let avoid =
            Set.unions
                [ Map.keysSet (contextTypes context)
                , Set.fromList (contextLocals context)
                , Set.delete binder (freeVariables codomain)
                ]
        freshBinder =
            if binder == Identifier "_" || Set.member binder avoid
                then freshLocalIdentifier (if binder == Identifier "_" then Identifier "_x" else binder) avoid
                else binder
        substitutedCodomain =
            if freshBinder == binder
                then codomain
                else substitute binder (Variable freshBinder) codomain
        extendedContext = extendContextType freshBinder domain context
    elaboratedBody <- checkElab extendedContext expression substitutedCodomain
    pure (Lambda visibility freshBinder (Just domain) elaboratedBody)

checkFallback :: Context -> Expression -> Expression -> Elab Expression
checkFallback context expression zonkedExpected = do
    (elaboratedExpression, synthesizedType) <- synthesizeElab context expression
    let actual = weakHeadNormalType context synthesizedType
        expected = weakHeadNormalType context zonkedExpected
        coerced = case (actual, expected) of
            (PrimType PTInt, PrimType PTFloat) -> Just (Application Explicit (PrimOp IntToFloat) elaboratedExpression)
            _ -> Nothing
    case coerced of
        Just term -> pure term
        Nothing -> unifySubtype context synthesizedType zonkedExpected >> pure elaboratedExpression
