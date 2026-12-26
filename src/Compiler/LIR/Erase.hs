{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-07
-- modified: 2026-12-26

{- | erasure from checked expressions into the low-level intermediate form.
this module decides runtime relevance and lowers supported terms; unsupported
cases fail explicitly.
-}
module Compiler.LIR.Erase (
    ErasureClass (..),
    ConstructorTableError (..),
    classifyType,
    buildConstructorTable,
    EraseError (..),
    GhostOrigin (..),
    describeProgramLimit,
    eraseExpression,
    eraseCheckedExpression,
    eraseSelectedDefinitions,
    eraseContext,
    reachableDefinitions,
) where

import AST (AccessConstant (..), CaseBranch (..), Expression (..), GuardedRhs (..), Identifier (..), Literal (..), Pattern (..), PrimOp (..), PrimType (..), QuotientConstant (..), Statement (..), UniverseLevel (..), Visibility (..), explicitPatterns, hiddenPatternNames)
import Compiler.LIR (LAlt (..), LConTag (..), LDecl (..), LExpr (..), LModule (..), LPrimOp (..), LVar (..))
import Compiler.LIR.DesugarCase (caseNeedsDesugaring, desugarCaseBranches)
import Compiler.LIR.Lint (primRuntimeArity)
import Control.Monad (foldM, join)
import Control.Monad.Reader (ReaderT, ask, runReaderT)
import Control.Monad.State.Strict (StateT, evalStateT, get, lift, put, runStateT)
import Data.Either (lefts)
import Data.Graph (SCC (..), stronglyConnComp)
import Data.List (sortOn, (\\))
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Maybe (catMaybes, fromMaybe, listToMaybe)
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import PatternMatch (throughDefault)
import Substitution (freeVariables, freshLocalIdentifier, substitute, substituteAll)
import TypeChecker (TypeDiagnostic, synthesize)
import TypeChecker.Elaboration (builtinTypeSignature)
import TypeChecker.Irrelevance (isProposition)
import TypeChecker.Primitives (primitiveOpType)
import TypeChecker.Types (
    Context (..),
    DataInfo (..),
    definedAsTrue,
    extendContextDefinition,
    extendContextLet,
    extendContextMutualDefinitions,
    extendContextType,
    resolveAlias,
    weakHeadNormalType,
 )
import TypeChecker.Universe (simplifyUMax)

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

{- | peel leading function types before classifying their final result.
a type is a proof when its checked sort is the proposition sort: a datatype
declared in that sort, a family of them, a variable whose declared kind ends in
that sort, or a function into one. the sort is read from the context and never
from the shape of a term. neutral type variables of a data sort remain
computational because only the universe itself is erased, and a proposition
with no constructor is empty. an identity type is still a proof by its shape
until it is declared in the proposition sort.
-}
classifyType :: Context -> Expression -> ErasureClass
classifyType context expression = case unlocated (weakHeadNormalType context expression) of
    Pi _ binder domain codomain -> classifyType (extendContextType binder domain context) codomain
    other -> classifyHead context other

{- | classify a type that is not a function type.
the order matters: an empty datatype is empty whatever its sort, and only then
is a type that lives in the proposition sort an erased proof.
-}
classifyHead :: Context -> Expression -> ErasureClass
classifyHead context term = case applicationHead term [] of
    (Universe _, _) -> ErasedType
    (Identity, arguments) | length arguments == 3 -> ErasedProof
    (Quotient QuotientType, [carrier, _]) -> classifyType context carrier
    (VoidType, _) -> ErasedEmpty
    (Variable name, _)
        | Just info <- Map.lookup (resolveAlias context name) (contextData context)
        , null (dataConstructors info) ->
            ErasedEmpty
    (Variable _, _)
        | isProposition context term -> ErasedProof
    _ -> Computational
  where
    applicationHead candidate arguments = case unlocated candidate of
        Application _ function argument -> applicationHead function (argument : arguments)
        other -> (other, arguments)

{- | keep a function slot for computational inputs and explicit erased values.
type arguments are omitted, while proof and empty inputs use the unit value.
constructor payload storage follows a separate relevance rule.
-}
hasRuntimeFunctionSlot :: Visibility -> ErasureClass -> Bool
hasRuntimeFunctionSlot visibility relevance =
    relevance == Computational || (visibility == Explicit && relevance /= ErasedType)

{- | constructors in data-declaration order get their zero-based index; a field
is kept at runtime iff it is explicit and computational.
-}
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

data ConstructorArgument = ConstructorArgument
    { constructorArgumentHasSlot :: !Bool
    , constructorArgumentStoresPayload :: !Bool
    }
    deriving (Eq, Show)

{- | describe constructor call slots separately from stored fields. callable
slots follow the function erasure policy; only explicit computational binders
become constructor payloads.
-}
constructorArgumentLayout :: Context -> Expression -> [ConstructorArgument]
constructorArgumentLayout context expression = case unlocated (weakHeadNormalType context expression) of
    Pi visibility binder domain codomain ->
        let relevance = classifyType context domain
            argument =
                ConstructorArgument
                    { constructorArgumentHasSlot = hasRuntimeFunctionSlot visibility relevance
                    , constructorArgumentStoresPayload = visibility == Explicit && relevance == Computational
                    }
         in argument : constructorArgumentLayout (extendContextType binder domain context) codomain
    _ -> []

{- | prepare one callable layout per registered constructor so repeated
constructor references share the same telescope analysis.
-}
buildConstructorLayouts :: Context -> Map Identifier LConTag -> Either ConstructorTableError (Map Identifier [ConstructorArgument])
buildConstructorLayouts context tags = Map.traverseWithKey layoutFor tags
  where
    layoutFor name _ = case Map.lookup name (contextTypes context) of
        Just ty -> Right (constructorArgumentLayout context ty)
        Nothing -> Left (MissingConstructorType name)

type ConstructorMetadata = (Map Identifier LConTag, Map Identifier [ConstructorArgument])

{- | builds constructor tags and callable layouts once for a context. the
returned pair is shared by consumers, and table or layout failures are kept.
-}
buildConstructorMetadata :: Context -> Either ConstructorTableError ConstructorMetadata
buildConstructorMetadata context = do
    tags <- buildConstructorTable context
    layouts <- buildConstructorLayouts context tags
    pure (tags, layouts)

{- | erase a constructor value using its callable telescope while keeping the
runtime payload representation controlled by the constructor layout.
-}
eraseConstructorValue :: Identifier -> LConTag -> EraseM LExpr
eraseConstructorValue name tag = do
    (_, layouts) <- requireConstructorMetadata
    arguments <- maybe (failWith (ConstructorTableFailure (MissingConstructorType name))) pure (Map.lookup name layouts)
    if any constructorArgumentHasSlot arguments
        then buildConstructorValue tag arguments []
        else pure (LGlobal name)

{- | build the constructor function in telescope order. runtime binders become
lambdas, and only payload binders contribute fields to the final constructor.
-}
buildConstructorValue :: LConTag -> [ConstructorArgument] -> [LExpr] -> EraseM LExpr
buildConstructorValue tag arguments storedFields = case arguments of
    []
        | length storedFields == conArity tag -> pure (LCon tag (reverse storedFields))
        | otherwise -> failWith (InconsistentConstructorArity tag (length storedFields))
    argument : remaining
        | constructorArgumentStoresPayload argument && not (constructorArgumentHasSlot argument) ->
            failWith (InconsistentConstructorArity tag (length storedFields + 1))
        | constructorArgumentHasSlot argument -> do
            variable <- fresh
            let storedFields' =
                    if constructorArgumentStoresPayload argument
                        then LVarRef variable : storedFields
                        else storedFields
            body <- buildConstructorValue tag remaining storedFields'
            pure (LLam variable body)
        | otherwise -> buildConstructorValue tag remaining storedFields

data EraseError
    = EraseElaborationError !TypeDiagnostic
    | MissingDefinitionType !Identifier
    | MissingDefinitionValue !Identifier
    | ExpectedFunctionType !Expression
    | UnsupportedErasureExpression !Expression
    | UnsupportedErasurePrimitive !PrimOp
    | UnsupportedErasurePattern !Pattern
    | UnsupportedErasureBranch !CaseBranch
    | InconsistentConstructorArity !LConTag !Int
    | InconsistentPrimitiveArity !PrimOp !Int !Int
    | UnsupportedErasureStatement !Statement
    | ConstructorTableFailure !ConstructorTableError
    | UnavailableRuntimeArgument !Identifier !GhostOrigin
    | UnavailableRuntimeMeta !Identifier !Int
    | GhostParameterRead !Identifier !Int
    | UnsupportedDependentCaseDesugaring !Expression
    | UnsupportedDependentBranchType !Expression
    deriving (Eq, Show)

{- | where a value that does not exist at runtime comes from: an implicit
function parameter judged irrelevant, an implicit constructor binder, or a data
field of a proof constructor (the constructor, then the name its pattern gave).
-}
data GhostOrigin
    = GhostParameter !Identifier !Int
    | GhostConstructor !Identifier
    | GhostFunctionInput !Identifier
    | GhostProofField !Identifier !Identifier
    deriving (Eq, Show)

{- | one entry per function-type binder in a definition's type. the boolean
records whether the parameter is read at runtime.
-}
type RelevanceTable = Map Identifier [Bool]

data EraseEnvironment = EraseEnvironment
    { environmentRelevance :: !RelevanceTable
    , environmentConstructorMetadata :: Either ConstructorTableError ConstructorMetadata
    }

type EraseM = ReaderT EraseEnvironment (StateT Int (Either EraseError))

data LocalBinding
    = RuntimeLocal !LVar
    | ErasedLocal
    | GhostLocal !GhostOrigin

{- | forces the shared metadata result on first use and returns it to later
consumers. construction failures become the eraser's explicit failure type.
-}
requireConstructorMetadata :: EraseM ConstructorMetadata
requireConstructorMetadata = do
    environment <- ask
    either (failWith . ConstructorTableFailure) pure (environmentConstructorMetadata environment)

{- | runs an erasure action with shared constructor metadata and fresh local
numbering. the action's first erasure failure is returned unchanged.
-}
runEraseM :: EraseEnvironment -> EraseM a -> Either EraseError a
runEraseM environment action = evalStateT (runReaderT action environment) 0

{- | run an action, keeping its failure as a value; the state is rolled back on
failure.
-}
tryErase :: EraseM a -> EraseM (Either EraseError a)
tryErase action = do
    environment <- ask
    counter <- get
    case runStateT (runReaderT action environment) counter of
        Left failure -> pure (Left failure)
        Right (result, counter') -> put counter' >> pure (Right result)

type Locals = Map Identifier LocalBinding

failWith :: EraseError -> EraseM a
failWith = lift . lift . Left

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

{- | types of checked terms are computed structurally, so residual metas in
erased arguments are never re-elaborated; synthesis is only a fallback.
-}
typeOf :: Context -> Expression -> EraseM Expression
typeOf context expression = case builtinTypeSignature (unlocated expression) of
    Just signature -> pure signature
    Nothing -> typeOfStructural context expression

typeOfStructural :: Context -> Expression -> EraseM Expression
typeOfStructural context expression = case unlocated expression of
    Variable name
        | Just ty <- Map.lookup name (contextTypes context) -> pure ty
        | Just ty <- Map.lookup (resolveAlias context name) (contextTypes context) -> pure ty
    Literal literal -> pure $ case literal of
        LitInt _ -> PrimType PTInt
        LitFloat _ -> PrimType PTFloat
        LitChar _ -> PrimType PTChar
        LitString _ -> Application Explicit (Variable (Identifier "List")) (PrimType PTChar)
    PrimType primitiveType -> pure $ case primitiveType of
        PTIO -> Pi Explicit (Identifier "_") (Universe TypeLevel) (Universe TypeLevel)
        PTArray -> Pi Explicit (Identifier "_") (Universe TypeLevel) (Universe TypeLevel)
        _ -> Universe TypeLevel
    Universe level -> pure $ case level of
        UFixed n -> Universe (UFixed (n + 1))
        _ -> Universe (USucc level)
    VoidType -> pure (Universe TypeLevel)
    Identity ->
        pure $
            Pi
                Explicit
                (Identifier "A")
                (Universe TypeLevel)
                ( Pi
                    Explicit
                    (Identifier "_")
                    (Variable (Identifier "A"))
                    (Pi Explicit (Identifier "_") (Variable (Identifier "A")) (Universe TypeLevel))
                )
    Reflexivity ->
        pure $
            Pi
                Explicit
                (Identifier "A")
                (Universe TypeLevel)
                ( Pi
                    Explicit
                    (Identifier "x")
                    (Variable (Identifier "A"))
                    (Application Explicit (Application Explicit (Application Explicit Identity (Variable (Identifier "A"))) (Variable (Identifier "x"))) (Variable (Identifier "x")))
                )
    J ->
        pure
            $ Pi Explicit (Identifier "A") (Universe TypeLevel)
            $ Pi Explicit (Identifier "x") (Variable (Identifier "A"))
            $ Pi
                Explicit
                (Identifier "P")
                ( Pi
                    Explicit
                    (Identifier "y")
                    (Variable (Identifier "A"))
                    (Pi Explicit (Identifier "_") (Application Explicit (Application Explicit (Application Explicit Identity (Variable (Identifier "A"))) (Variable (Identifier "x"))) (Variable (Identifier "y"))) (Universe TypeLevel))
                )
            $ Pi
                Explicit
                (Identifier "d")
                ( Application
                    Explicit
                    (Application Explicit (Variable (Identifier "P")) (Variable (Identifier "x")))
                    (Application Explicit (Application Explicit Reflexivity (Variable (Identifier "A"))) (Variable (Identifier "x")))
                )
            $ Pi Explicit (Identifier "y") (Variable (Identifier "A"))
            $ Pi
                Explicit
                (Identifier "p")
                (Application Explicit (Application Explicit (Application Explicit Identity (Variable (Identifier "A"))) (Variable (Identifier "x"))) (Variable (Identifier "y")))
                (Application Explicit (Application Explicit (Variable (Identifier "P")) (Variable (Identifier "y"))) (Variable (Identifier "p")))
    Abort ->
        pure $
            Pi
                Explicit
                (Identifier "A")
                (Universe TypeLevel)
                (Pi Explicit (Identifier "_") VoidType (Variable (Identifier "A")))
    Annotation _ annotation -> pure annotation
    Lambda visibility name (Just domain) body -> do
        bodyType <- typeOf (extendContextType name domain context) body
        pure (Pi visibility name domain bodyType)
    Pi _ binder domain codomain -> do
        domainType <- typeOf context domain
        codomainType <- typeOf (extendContextType binder domain context) codomain
        pure $ case (unlocated (weakHeadNormalType context domainType), unlocated (weakHeadNormalType context codomainType)) of
            (Universe l1, Universe l2) -> Universe (simplifyUMax l1 l2)
            _ -> Universe TypeLevel
    Let name maybeAnnotation val body -> do
        valType <- maybe (typeOf context val) pure maybeAnnotation
        substitute name val <$> typeOf (extendContextLet name valType val context) body
    ByRun boolExpr ->
        pure (Application Explicit (Application Explicit (Application Explicit Identity (Variable (Identifier "Bool"))) boolExpr) (Variable (Identifier "True")))
    Case target (Just (mv, mt)) _ -> pure (substitute mv target mt)
    Case target Nothing (CaseBranch pat [GuardedRhs [] body] [] : _) -> case pat of
        PatWild -> typeOf context body
        PatLit _ -> typeOf context body
        PatVar name -> do
            targetType <- typeOf context target
            substitute name target <$> typeOf (extendContextType name targetType context) body
        PatCon constructor children
            | all isSimpleChild children -> do
                let canonical = resolveAlias context constructor
                case Map.lookup canonical (contextTypes context) of
                    Just fullType -> do
                        attempted <- tryErase $ do
                            targetType <- typeOf context target
                            (_, branchContext, _, _, _) <- bindFields pat targetType context Map.empty fullType children
                            ty <- typeOf branchContext body
                            let addedLocals = Set.fromList (contextLocals branchContext \\ contextLocals context)
                            pure (ty, Set.disjoint (freeVariables ty) addedLocals)
                        case attempted of
                            Right (ty, True) -> pure ty
                            _ -> snd <$> synthesizeIn context expression
                    Nothing -> snd <$> synthesizeIn context expression
        _ -> snd <$> synthesizeIn context expression
      where
        isSimpleChild child = case child of
            PatVar _ -> True
            PatHidden _ -> True
            PatWild -> True
            _ -> False
    PrimOp operation -> pure (primitiveOpType operation)
    Application _ function argument -> do
        functionType <- typeOf context function
        case unlocated (weakHeadNormalType context functionType) of
            Pi _ binder _ codomain -> pure (substitute binder argument codomain)
            _ -> failWith (ExpectedFunctionType functionType)
    other -> snd <$> synthesizeIn context other

eraseExpression :: Context -> Expression -> Either EraseError LExpr
eraseExpression context expression = do
    (elaborated, ty) <- either (Left . EraseElaborationError) (\(e, t, _) -> Right (e, t)) (synthesize context expression)
    eraseCheckedExpression context elaborated ty

{- | erase an expression already checked against the supplied type. this avoids
re-elaborating quoted normal forms, which may retain solved type metas.
-}
eraseCheckedExpression :: Context -> Expression -> Expression -> Either EraseError LExpr
eraseCheckedExpression context elaborated ty =
    let initialEnvironment = EraseEnvironment Map.empty (buildConstructorMetadata context)
        relevance = inferRelevance context (reachableDefinitions context (Set.toList (freeVariables elaborated))) initialEnvironment
        environment = initialEnvironment{environmentRelevance = relevance}
     in runEraseM environment (eraseAgainst context Map.empty elaborated ty)

{- | erases the requested checked definitions after computing one shared
constructor layout table and the relevance fixpoint. missing types and body
failures are collected in the returned error list.
-}
eraseSelectedDefinitions :: Context -> [Identifier] -> Either [EraseError] LModule
eraseSelectedDefinitions context names = do
    metadata <- either (Left . pure . ConstructorTableFailure) Right (buildConstructorMetadata context)
    let (constructorTable, _) = metadata
        initialEnvironment = EraseEnvironment Map.empty (Right metadata)
        relevance = inferRelevance context (reachableDefinitions context names) initialEnvironment
        environment = initialEnvironment{environmentRelevance = relevance}
        results = map (eraseDefinition environment constructorTable) (dedupe names)
    case lefts results of
        [] -> Right (LModule constructorTable (Map.fromList [(ldeclName d, d) | Right (Just d) <- results]))
        errors -> Left errors
  where
    dedupe = foldr (\name rest -> name : filter (/= name) rest) []
    eraseDefinition environment constructorTable name =
        let canonical = resolveAlias context name
         in case (Map.lookup canonical (contextTypes context), Map.lookup canonical (contextValues context)) of
                _ | Map.member name constructorTable || Map.member canonical constructorTable -> Right Nothing
                (Nothing, _) -> Left (MissingDefinitionType canonical)
                (_, Nothing) -> Left (MissingDefinitionValue canonical)
                (Just ty, Just value)
                    | classifyType context ty /= Computational -> Right Nothing
                    | otherwise -> case runEraseM environment (eraseDefinitionBody context (Map.findWithDefault [] canonical (environmentRelevance environment)) canonical ty value) of
                        Left (GhostParameterRead global index) -> Left (UnavailableRuntimeArgument global (GhostParameter global index))
                        Left failure -> Left failure
                        Right body -> Right (Just (LDecl canonical (dictionaryArity context (Map.findWithDefault [] canonical (environmentRelevance environment)) ty) body))

{- | which parameters of each reachable definition are read at runtime.
implicit and instance parameters start irrelevant and become relevant when a
definition reads them; a definition whose value does not expose one lambda
per function-type binder keeps every computational parameter relevant. the fixpoint only
ever adds relevance, so it terminates within the number of binders.
-}
inferRelevance :: Context -> [Identifier] -> EraseEnvironment -> RelevanceTable
inferRelevance context names initialEnvironment = loop initial (sum (map length (Map.elems initial)) + 1)
  where
    initial =
        Map.fromList
            [ (name, initialPolicy context ty value)
            | name <- names
            , Just ty <- [Map.lookup name (contextTypes context)]
            , Just value <- [Map.lookup name (contextValues context)]
            , classifyType context ty == Computational
            ]
    loop table budget
        | budget <= 0 || table' == table = table
        | otherwise = loop table' (budget - 1)
      where
        table' = foldl mark table [ghostRead | name <- Map.keys table, Left ghostRead <- [attempt table name]]
    mark table failure = case failure of
        GhostParameterRead global index -> Map.adjust (\flags -> [flag || position == index | (position, flag) <- zip [0 ..] flags]) global table
        _ -> table
    attempt table name = case (Map.lookup name (contextTypes context), Map.lookup name (contextValues context)) of
        (Just ty, Just value) ->
            let environment = initialEnvironment{environmentRelevance = table}
             in runEraseM environment (eraseDefinitionBody context (Map.findWithDefault [] name table) name ty value)
        _ -> Left (MissingDefinitionValue name)

{- | the leading runtime instance parameters of a definition. binders that are
erased or not read at runtime take no slot and do not end the count; the first
runtime binder that is not an instance does.
-}
dictionaryArity :: Context -> [Bool] -> Expression -> Int
dictionaryArity context0 policy0 ty0 = go context0 policy0 ty0 0
  where
    go context policy ty count = case unlocated (weakHeadNormalType context ty) of
        Pi visibility binder domain codomain ->
            let (relevant, policy') = case policy of
                    flag : rest -> (flag, rest)
                    [] -> (True, [])
                context' = extendContextType binder domain context
                runtime = classifyType context domain == Computational && relevant
             in if not runtime
                    then go context' policy' codomain count
                    else if visibility == Instance then go context' policy' codomain (count + 1) else count
        _ -> count

initialPolicy :: Context -> Expression -> Expression -> [Bool]
initialPolicy context ty value =
    [ computational && (visibility == Explicit || not exposesLambdas)
    | (visibility, computational) <- binderMask context ty
    ]
  where
    exposesLambdas = leadingLambdas value >= length (binderMask context ty)
    leadingLambdas term = case unlocated term of
        Lambda _ _ _ body -> 1 + leadingLambdas body
        _ -> 0 :: Int

binderMask :: Context -> Expression -> [(Visibility, Bool)]
binderMask context ty = case unlocated (weakHeadNormalType context ty) of
    Pi visibility binder domain codomain ->
        (visibility, classifyType context domain == Computational) : binderMask (extendContextType binder domain context) codomain
    _ -> []

{- | walk the leading lambdas of a definition against its function-type telescope. every
computational binder keeps its runtime slot; an irrelevant one is bound as a
ghost so any computational read is detected.
-}
eraseDefinitionBody :: Context -> [Bool] -> Identifier -> Expression -> Expression -> EraseM LExpr
eraseDefinitionBody context0 policy0 name ty0 value0 = go context0 Map.empty (0 :: Int) policy0 ty0 value0
  where
    go context locals index policy ty value = case (unlocated value, unlocated (weakHeadNormalType context ty)) of
        (Lambda _ lambdaName _ body, Pi visibility binder domain codomain) -> do
            let codomain' = if binder == lambdaName then codomain else substitute binder (Variable lambdaName) codomain
                context' = extendContextType lambdaName domain context
                (relevant, policy') = case policy of
                    flag : rest -> (flag, rest)
                    [] -> (True, [])
                relevance = classifyType context domain
            if not (hasRuntimeFunctionSlot visibility relevance)
                then go context' (Map.insert lambdaName ErasedLocal locals) (index + 1) policy' codomain' body
                else do
                    v <- fresh
                    let binding =
                            if relevance == Computational && relevant
                                then RuntimeLocal v
                                else GhostLocal (GhostParameter name index)
                    LLam v <$> go context' (Map.insert lambdaName binding locals) (index + 1) policy' codomain' body
        _ -> eraseAgainst context locals value ty

-- | erase every definition of a checked context, except constructors.
eraseContext :: Context -> Either [EraseError] LModule
eraseContext context = eraseSelectedDefinitions context (Map.keys (contextValues context))

{- | the runtime definitions reachable from the roots through free variables,
in ascending order. constructors and definitions with erased types are left
out; roots unknown to the context stay so selection reports them.
-}
reachableDefinitions :: Context -> [Identifier] -> [Identifier]
reachableDefinitions context roots = Set.toAscList (visit (Set.fromList unknownRoots) roots)
  where
    constructors = either (const Map.empty) id (buildConstructorTable context)
    isConstructor name = Map.member name constructors || Map.member (resolveAlias context name) constructors
    unknownRoots = [root | root <- roots, Map.notMember root (contextValues context), Map.notMember (resolveAlias context root) (contextValues context), not (isConstructor root)]
    visit seen [] = seen
    visit seen (name : rest)
        | Set.member canonical seen || isConstructor canonical = visit seen rest
        | otherwise = case (Map.lookup canonical (contextValues context), Map.lookup canonical (contextTypes context)) of
            (Just body, Just ty)
                | classifyType context ty == Computational -> visit (Set.insert canonical seen) (Set.toList (freeVariables body) ++ rest)
            _ -> visit seen rest
      where
        canonical = resolveAlias context name

{- | compare closure layouts recursively while treating erased payloads as unit.
inputs that retain one slot have the same arity across type instantiations.
-}
sameErasureShape :: Context -> Expression -> Expression -> Bool
sameErasureShape context ty1 ty2
    | comp1 /= comp2 = False
    | not comp1 = True
    | otherwise = case (unlocated (weakHeadNormalType context ty1), unlocated (weakHeadNormalType context ty2)) of
        (Pi visibility1 b1 dom1 cod1, Pi visibility2 b2 dom2 cod2) ->
            let relevance1 = classifyType context dom1
                relevance2 = classifyType context dom2
                slot1 = hasRuntimeFunctionSlot visibility1 relevance1
                slot2 = hasRuntimeFunctionSlot visibility2 relevance2
                used = Set.unions [Set.fromList (contextLocals context), freeVariables cod1, freeVariables cod2]
                n = freshLocalIdentifier (Identifier "_shape") used
                ctx' = extendContextType n dom2 context
                cod1' = substitute b1 (Variable n) cod1
                cod2' = substitute b2 (Variable n) cod2
                domainCompatible =
                    relevance1 /= Computational
                        || relevance2 /= Computational
                        || sameErasureShape context dom1 dom2
             in slot1 == slot2 && domainCompatible && sameErasureShape ctx' cod1' cod2'
        _ -> True
  where
    comp1 = classifyType context ty1 == Computational
    comp2 = classifyType context ty2 == Computational

{- | adapt between erased values and their runtime representations. explicit
function slots stay unchanged when the source and target have the same shape;
wrappers are only needed for intentionally omitted type arguments or other
actual ABI layout differences, including primitive IO boundaries.
-}
coerceErased :: Context -> Expression -> Expression -> LExpr -> EraseM LExpr
coerceErased context fromType toType expr
    | not fromComp && not toComp = pure LUnitErased
    | not fromComp && toComp = case unlocated (weakHeadNormalType context toType) of
        Pi _ binder domTo codTo -> do
            let ctxTo' = extendContextType binder domTo context
            if classifyType context domTo /= Computational
                then coerceErased ctxTo' fromType codTo LUnitErased
                else do
                    v <- fresh
                    LLam v <$> coerceErased ctxTo' fromType codTo LUnitErased
        _ -> pure expr
    | fromComp && not toComp = case expr of
        LUnitErased -> pure LUnitErased
        LVarRef _ -> pure LUnitErased
        LLit _ -> pure LUnitErased
        LLam _ _ -> pure LUnitErased
        _ -> do
            v <- fresh
            pure (LLet v expr LUnitErased)
    | otherwise = case (unlocated (weakHeadNormalType context fromType), unlocated (weakHeadNormalType context toType)) of
        (Pi visibility1 b1 dom1 cod1, Pi visibility2 b2 dom2 cod2) -> do
            let relevance1 = classifyType context dom1
                relevance2 = classifyType context dom2
                slot1 = hasRuntimeFunctionSlot visibility1 relevance1
                slot2 = hasRuntimeFunctionSlot visibility2 relevance2
            n <- freshName
            let cod1' = substitute b1 (Variable n) cod1
                cod2' = substitute b2 (Variable n) cod2
            case (slot1, slot2) of
                (False, False) ->
                    coerceErased (extendContextType n dom2 context) cod1' cod2' expr
                (True, True)
                    | sameErasureShape context fromType toType -> pure expr
                    | otherwise -> do
                        x <- fresh
                        arg <- coerceErased context dom2 dom1 (LVarRef x)
                        LLam x <$> coerceErased (extendContextType n dom2 context) cod1' cod2' (LApp expr arg)
                (False, True) -> do
                    x <- fresh
                    LLam x <$> coerceErased (extendContextType n dom2 context) cod1' cod2' expr
                (True, False) -> do
                    arg <- coerceErased context dom2 dom1 LUnitErased
                    coerceErased (extendContextType n dom1 context) cod1' cod2' (LApp expr arg)
        _ -> pure expr
  where
    fromComp = classifyType context fromType == Computational
    toComp = classifyType context toType == Computational

{- | lower a checked expression at its expected type using the shared slot rule.
erased inputs remain unavailable as values, and unsupported terms fail.
-}
eraseAgainst :: Context -> Locals -> Expression -> Expression -> EraseM LExpr
eraseAgainst context locals expression expected
    | classifyType context expected /= Computational = pure LUnitErased
    | otherwise = case unlocated expression of
        Variable name -> case Map.lookup name locals of
            Just (RuntimeLocal v) -> pure (LVarRef v)
            Just ErasedLocal -> unsupported
            Just (GhostLocal (GhostParameter global index)) -> failWith (GhostParameterRead global index)
            Just (GhostLocal origin) -> failWith (UnavailableRuntimeArgument (Identifier "<value>") origin)
            Nothing ->
                let canonical = resolveAlias context name
                 in case unlocated <$> Map.lookup canonical (contextValues context) of
                        Just (PrimOp operation) -> erasePrimitive context operation expected
                        _ -> do
                            (constructors, _) <- requireConstructorMetadata
                            case Map.lookup canonical constructors of
                                Just tag -> eraseConstructorValue canonical tag
                                Nothing -> pure (LGlobal canonical)
        Literal literal -> pure (LLit literal)
        Annotation term _ -> eraseAgainst context locals term expected
        PrimOp operation -> erasePrimitive context operation expected
        Lambda visibility name _ body -> do
            (domain, codomain) <- case unlocated (weakHeadNormalType context expected) of
                Pi _ binder dom cod
                    | binder == name -> pure (dom, cod)
                    | otherwise -> pure (dom, substitute binder (Variable name) cod)
                _ -> failWith (ExpectedFunctionType expected)
            let relevance = classifyType context domain
                context' = extendContextType name domain context
            if not (hasRuntimeFunctionSlot visibility relevance)
                then eraseAgainst context' (Map.insert name ErasedLocal locals) body codomain
                else do
                    v <- fresh
                    let binding =
                            if relevance == Computational
                                then RuntimeLocal v
                                else GhostLocal (GhostFunctionInput name)
                    LLam v <$> eraseAgainst context' (Map.insert name binding locals) body codomain
        Let name (Just annotation) value body -> do
            let context' = extendContextDefinition name annotation value context
            if classifyType context annotation /= Computational
                then eraseAgainst context' (Map.insert name ErasedLocal locals) body expected
                else do
                    erasedValue <- eraseAgainst context locals value annotation
                    v <- fresh
                    LLet v erasedValue <$> eraseAgainst context' (Map.insert name (RuntimeLocal v) locals) body expected
        Case target motive branches -> eraseCase context locals expression expected target motive branches
        Quotient constant -> eraseQuotientConstant constant
        Access AccessFix -> eraseAccessFix
        Access AccessFixEq -> pure LUnitErased
        ByRun _ -> pure LUnitErased
        MetaVar metaId -> failWith (UnavailableRuntimeMeta (Identifier "<value>") metaId)
        application@(Application{}) ->
            let generic = eraseApplicationSpine context locals expression headExpression arguments expected
                (headExpression, arguments) = spine application []
                overApplied count =
                    let (prefix, rest) = splitAt count arguments
                        prefixExpression = foldl (\function (visibility, argument) -> Application visibility function argument) headExpression prefix
                     in eraseApplicationSpine context locals expression prefixExpression rest expected
             in case (headExpression, arguments) of
                    (Abort, [_, _]) -> pure LUnreachable
                    (Quotient QuotientMake, [(_, carrier), _, (_, element)]) -> eraseAgainst context locals element carrier
                    (J, [_, _, _, (_, base), _, _]) -> do
                        baseType <- typeOf context base
                        erasedBase <- eraseAgainst context locals base baseType
                        coerceErased context baseType expected erasedBase
                    (Abort, _ : _ : _ : _) -> overApplied 2
                    (J, _ : _ : _ : _ : _ : _ : _ : _) -> overApplied 6
                    (Variable name, _)
                        | Map.notMember name locals -> do
                            saturated <- eraseSaturatedConstructor context locals expression name arguments
                            maybe generic pure saturated
                    _ -> generic
        _ -> unsupported
  where
    unsupported = failWith (UnsupportedErasureExpression expression)
    spine term arguments = case unlocated term of
        Application visibility function argument -> spine function ((visibility, argument) : arguments)
        other -> (other, arguments)

{- | the runtime function a quotient constant stands for.

a class is stored as the element it was made of, so the constructor of classes
is the identity function. a lift applies its function to the class: it takes the
function, a unit in place of the respect proof and the class, in the order of its
signature, whose type arguments take no slot. the type former and the two
eliminators into propositions are erased before this point, so any other
constant reaching it is refused with an explicit error.
-}
eraseQuotientConstant :: QuotientConstant -> EraseM LExpr
eraseQuotientConstant constant = case constant of
    QuotientMake -> do
        element <- fresh
        pure (LLam element (LVarRef element))
    QuotientLift -> do
        function <- fresh
        respect <- fresh
        quotient <- fresh
        pure (LLam function (LLam respect (LLam quotient (LApp (LVarRef function) (LVarRef quotient)))))
    _ -> failWith (UnsupportedErasureExpression (Quotient constant))

{- | the runtime function for accessibility recursion.

the type carrier, relation and motive are erased before application, so the
compiled recursor takes the functional, starting point and erased accessibility
proof, and invokes the functional with a recursive callback that ignores its
relation proof.
-}
eraseAccessFix :: EraseM LExpr
eraseAccessFix = do
    loop <- fresh
    functional <- fresh
    point <- fresh
    proof <- fresh
    smaller <- fresh
    relationProof <- fresh
    let recurse =
            LLam smaller
                $ LLam relationProof
                $ LApp (LApp (LApp (LVarRef loop) (LVarRef functional)) (LVarRef smaller)) LUnitErased
        body = LApp (LApp (LVarRef functional) (LVarRef point)) recurse
    pure (LLetRec [(loop, LLam functional (LLam point (LLam proof body)))] (LVarRef loop))

{- | a first-class primitive becomes a runtime lambda over its computational
operands; the body is built from those operands per operation.
-}
erasePrimitive :: Context -> PrimOp -> Expression -> EraseM LExpr
erasePrimitive context operation expectedType = walk context expectedType []
  where
    walk ctx ty arguments = case unlocated (weakHeadNormalType ctx ty) of
        Pi visibility binder domain codomain -> do
            let relevance = classifyType ctx domain
                ctx' = extendContextType binder domain ctx
            if hasRuntimeFunctionSlot visibility relevance
                then do
                    v <- fresh
                    let operands = if relevance == Computational then arguments ++ [LVarRef v] else arguments
                    LLam v <$> walk ctx' codomain operands
                else walk ctx' codomain arguments
        _ -> primitiveBody operation arguments

{- | lowers a primitive after collecting its runtime operands. the supplied
operand count must match the operation's runtime arity.
-}
primitiveBody :: PrimOp -> [LExpr] -> EraseM LExpr
primitiveBody operation arguments = case operation of
    IntFold -> case arguments of
        [limit, start, step] -> do
            (trueTag, falseTag) <- booleanTags
            loop <- fresh
            index <- fresh
            accumulator <- fresh
            let next = LPrim (LPrimPure IntAdd) [LVarRef index, LLit (LitInt 1)]
                stepped = LApp (LApp step (LVarRef index)) (LVarRef accumulator)
                body =
                    LCase
                        (LPrim (LPrimPure IntGe) [LVarRef index, limit])
                        [ LAltCon trueTag [] (LVarRef accumulator)
                        , LAltCon falseTag [] (LApp (LApp (LVarRef loop) next) stepped)
                        , LAltDefault LUnreachable
                        ]
            pure (LLetRec [(loop, LLam index (LLam accumulator body))] (LApp (LApp (LVarRef loop) (LLit (LitInt 0))) start))
        _ -> arityError 3
    IOPure -> case arguments of
        [value] -> withWorld (const (pure value))
        _ -> arityError 1
    IOBind -> case arguments of
        [action, continuation] ->
            withWorld $ \world -> do
                temporary <- fresh
                pure (LLet temporary (LApp action (LVarRef world)) (LApp (LApp continuation (LVarRef temporary)) (LVarRef world)))
        _ -> arityError 2
    IOPutStr -> effect 1
    IOPutStrLn -> effect 1
    IOGetLine -> effect 0
    IOReadFile -> effect 1
    IOWriteFile -> effect 2
    _ -> case primRuntimeArity (LPrimPure operation) of
        Just arity
            | length arguments == arity -> pure (LPrim (LPrimPure operation) arguments)
            | otherwise -> arityError arity
        Nothing -> failWith (UnsupportedErasurePrimitive operation)
  where
    arityError expected = failWith (InconsistentPrimitiveArity operation expected (length arguments))
    -- every io value is a closure over a bound world token.
    withWorld build = do
        world <- fresh
        LLam world <$> build world
    effect expected
        | length arguments == expected = withWorld (\world -> pure (LPrim (LPrimIO operation) (arguments ++ [LVarRef world])))
        | otherwise = arityError expected

{- | looks up the cached boolean constructor tags required by primitive loops.
missing built-in tags fail with a constructor-table error.
-}
booleanTags :: EraseM (LConTag, LConTag)
booleanTags = do
    (table, _) <- requireConstructorMetadata
    let tagNamed name = maybe (failWith (ConstructorTableFailure (MissingConstructorType name))) pure (Map.lookup name table)
    (,) <$> tagNamed (Identifier "True") <*> tagNamed (Identifier "False")

freshName :: EraseM Identifier
freshName = do
    LVar index <- fresh
    pure (Identifier (Text.pack ("erase#" ++ show index)))

{- | the branch shape accepted for now: no where block and one unguarded
right-hand side.
-}
simpleBranch :: CaseBranch -> EraseM (Pattern, [Statement], Expression)
simpleBranch branch = case branch of
    CaseBranch pattern [GuardedRhs [] body] wheres -> pure (pattern, wheres, body)
    _ -> failWith (UnsupportedErasureBranch branch)

eraseCase :: Context -> Locals -> Expression -> Expression -> Expression -> Maybe (Identifier, Expression) -> [CaseBranch] -> EraseM LExpr
eraseCase context locals expression expected target motive branches = do
    targetType <- typeOf context target
    case classifyType context targetType of
        ErasedEmpty -> pure LUnreachable
        _ | Just _ <- motive, caseNeedsDesugaring branches -> failWith (UnsupportedDependentCaseDesugaring expression)
        ErasedProof
            | Just _ <- motive -> failWith (UnsupportedDependentBranchType expected)
            | isIdentityType context targetType -> eraseIdentityCase context locals expected targetType branches
            | otherwise -> eraseProofCase context locals expected targetType branches
        ErasedType -> failWith (UnsupportedErasureExpression expression)
        Computational -> eraseFlatCase context locals expected target targetType motive branches

eraseFlatCase :: Context -> Locals -> Expression -> Expression -> Expression -> Maybe (Identifier, Expression) -> [CaseBranch] -> EraseM LExpr
eraseFlatCase context locals expected target targetType motive branches
    | caseNeedsDesugaring branches = do
        erasedTarget <- eraseAgainst context locals target targetType
        runtimeVar <- fresh
        name <- freshName
        LLet runtimeVar erasedTarget
            <$> eraseAgainst
                (extendContextType name targetType context)
                (Map.insert name (RuntimeLocal runtimeVar) locals)
                (desugarCaseBranches (definedAsTrue context) name branches)
                expected
    | otherwise = eraseSimpleCase context locals expected target targetType motive (throughDefault branches)

{- | lowers a flat constructor case after checking branch shape and ordering.
unsupported patterns and missing constructor tags remain explicit failures.
-}
eraseSimpleCase :: Context -> Locals -> Expression -> Expression -> Expression -> Maybe (Identifier, Expression) -> [CaseBranch] -> EraseM LExpr
eraseSimpleCase context locals outerExpected target targetType motive branches = do
    (table, _) <- requireConstructorMetadata
    simple <- mapM (\branch -> (,) branch <$> simpleBranch branch) branches
    mapM_ (checkShape . snd) simple
    checkDefaultLast simple
    erasedTarget <- eraseAgainst context locals target targetType
    scrutinee <- fresh
    alternatives <- mapM (lowerAlternative table scrutinee) (map snd simple)
    let withDefault
            | any isDefault alternatives = alternatives
            | otherwise = alternatives ++ [LAltDefault LUnreachable]
    pure (LLet scrutinee erasedTarget (LCase (LVarRef scrutinee) withDefault))
  where
    checkShape (pattern, _, _) = case pattern of
        PatCon _ children -> mapM_ (checkChild pattern) children
        PatLit _ -> pure ()
        PatWild -> pure ()
        PatVar _ -> pure ()
        _ -> failWith (UnsupportedErasurePattern pattern)
    checkChild _ child = case child of
        PatVar _ -> pure ()
        PatHidden _ -> pure ()
        PatWild -> pure ()
        _ -> failWith (UnsupportedErasurePattern child)
    checkDefaultLast simple =
        let flagged = [(branch, isDefaultPattern pattern) | (branch, (pattern, _, _)) <- simple]
         in case break snd (reverse flagged) of
                (_, []) -> pure ()
                (after, (defaultBranch, _) : earlier)
                    | not (null after) || any snd earlier -> failWith (UnsupportedErasureBranch defaultBranch)
                    | otherwise -> pure ()
    isDefaultPattern pattern = case pattern of
        PatWild -> True
        PatVar _ -> True
        _ -> False
    isDefault alternative = case alternative of
        LAltDefault _ -> True
        _ -> False

    lowerAlternative table scrutinee (pattern, wheres, body) = case pattern of
        PatLit literal -> do
            expected <- branchExpected [] (Literal literal)
            erasedBody <- eraseWhereBlock context locals wheres body expected
            LAltLit literal <$> coerceErased context expected outerExpected erasedBody
        PatWild -> do
            expected <- branchExpected [] target
            erasedBody <- eraseWhereBlock context locals wheres body expected
            LAltDefault <$> coerceErased context expected outerExpected erasedBody
        PatVar name -> do
            expected <- branchExpected [] target
            let context' = extendContextType name targetType context
            erasedBody <- eraseWhereBlock context' (Map.insert name (RuntimeLocal scrutinee) locals) wheres body expected
            LAltDefault <$> coerceErased context' expected outerExpected erasedBody
        PatCon constructor children -> do
            let canonical = resolveAlias context constructor
            tag <- maybe (failWith (UnsupportedErasurePattern pattern)) pure (Map.lookup canonical table)
            fullType <- maybe (failWith (ConstructorTableFailure (MissingConstructorType canonical))) pure (Map.lookup canonical (contextTypes context))
            (binders, branchContext, branchLocals, applied, refinements) <- bindFields pattern targetType context locals fullType children
            if length binders /= conArity tag
                then failWith (InconsistentConstructorArity tag (length binders))
                else do
                    let matched = foldl (\function (visibility, argument) -> Application visibility function argument) (Variable canonical) applied
                    expected <- branchExpected refinements matched
                    erasedBody <- eraseWhereBlock branchContext branchLocals wheres body expected
                    LAltCon tag binders <$> coerceErased branchContext expected outerExpected erasedBody
        _ -> failWith (UnsupportedErasurePattern pattern)

    -- the checker's motive for a branch: the index refinements, then the
    -- matched value for both the `as` binder and a variable scrutinee.
    branchExpected refinements matched = case motive of
        Nothing ->
            let refined = foldl (\ty (variable, replacement) -> substitute variable replacement ty) outerExpected refinements
                instantiated = case unlocated target of
                    Variable targetVar -> substitute targetVar matched refined
                    _ -> refined
             in if not (stuckTypeFunction outerExpected) && stuckTypeFunction instantiated
                    then failWith (UnsupportedDependentBranchType instantiated)
                    else pure instantiated
        Just (motiveVar, motiveType) -> do
            let refined = foldl (\ty (variable, replacement) -> substitute variable replacement ty) motiveType refinements
                atMotive = substitute motiveVar matched refined
                instantiated = case unlocated target of
                    Variable targetVar -> substitute targetVar matched atMotive
                    _ -> atMotive
            if stuckTypeFunction instantiated
                then failWith (UnsupportedDependentBranchType instantiated)
                else pure instantiated

    -- a type-level function that did not reduce hides whether the branch is a
    -- value or a proof, so it cannot be classified.
    stuckTypeFunction ty = case applicationHead (unlocated (weakHeadNormalType context ty)) of
        Variable name -> Map.member name (contextValues context) && Map.notMember name (contextData context)
        _ -> False
    applicationHead term = case unlocated term of
        Application _ function _ -> applicationHead function
        other -> other

{- | walk a constructor's function-type telescope against the source children. binders
not named by the source get fresh names so they cannot capture or shadow
anything in the branch body.
-}
bindFields :: Pattern -> Expression -> Context -> Locals -> Expression -> [Pattern] -> EraseM ([LVar], Context, Locals, [(Visibility, Expression)], [(Identifier, Expression)])
bindFields pattern targetType context0 locals0 ty0 children0 = do
    (binders, recorded, resultType, locals', neutralContext, applied) <- go [] [] [] initialUsed hiddenNames context0 locals0 ty0 (explicitPatterns children0)
    let names = map fst recorded
        resultArguments = snd (applicationSpine (unlocated (weakHeadNormalType neutralContext resultType)))
        targetArguments = snd (applicationSpine (unlocated (weakHeadNormalType context0 targetType)))
        paired = if length resultArguments == length targetArguments then zip (map unlocated resultArguments) targetArguments else []
        unifyIndexPatterns :: [(Expression, Expression)] -> [(Identifier, Expression)]
        unifyIndexPatterns [] = []
        unifyIndexPatterns ((pat, actual) : rest) = case unlocated pat of
            Variable n | n `elem` names -> (n, actual) : unifyIndexPatterns rest
            _ ->
                let (patHead, patArgs) = applicationSpine pat
                    (actualHead, actualArgs) = applicationSpine actual
                 in case (unlocated patHead, unlocated actualHead) of
                        (Variable n, _)
                            | n `elem` names && length patArgs == length actualArgs ->
                                (n, actualHead) : unifyIndexPatterns (zip patArgs actualArgs ++ rest)
                        (Variable c1, Variable c2)
                            | resolveAlias context0 c1 == resolveAlias context0 c2 && length patArgs == length actualArgs ->
                                unifyIndexPatterns (zip patArgs actualArgs ++ rest)
                        _
                            | unlocated patHead == unlocated actualHead && length patArgs == length actualArgs ->
                                unifyIndexPatterns (zip patArgs actualArgs ++ rest)
                            | otherwise -> unifyIndexPatterns rest
        instantiation = unifyIndexPatterns paired
        instantiate = substituteAll (Map.fromListWith (\_ first -> first) instantiation)
        constructorNames = Set.fromList [c | info <- Map.elems (contextData context0), (c, _) <- dataConstructors info]
        {- | only the constructors of data are injective; a type former never gives
        the equality of its arguments, as in the checker. -}
        isInjectiveHead name = Set.member (resolveAlias context0 name) constructorNames
        unifyTargetRefinements :: [(Expression, Expression)] -> [(Identifier, Expression)]
        unifyTargetRefinements [] = []
        unifyTargetRefinements ((resultArgument, targetArgument) : rest) = case unlocated targetArgument of
            Variable v
                | v `notElem` names
                , unlocated resultArgument /= Variable v
                , notBinder (unlocated resultArgument) names ->
                    (v, resultArgument) : unifyTargetRefinements rest
            _ ->
                let (resHead, resArgs) = applicationSpine resultArgument
                    (tgtHead, tgtArgs) = applicationSpine targetArgument
                 in case (unlocated resHead, unlocated tgtHead) of
                        (Variable c1, Variable c2)
                            | resolveAlias context0 c1 == resolveAlias context0 c2
                            , isInjectiveHead c1
                            , length resArgs == length tgtArgs ->
                                unifyTargetRefinements (zip resArgs tgtArgs ++ rest)
                        _ -> unifyTargetRefinements rest
        -- indices of the scrutinee's type that are variables are refined to
        -- the constructor's index expressions, as the checker does.
        refinements = unifyTargetRefinements [(instantiate resultArgument, targetArgument) | (resultArgument, targetArgument) <- paired]
        notBinder resultArgument binderNames = case resultArgument of
            Variable n -> n `notElem` binderNames
            _ -> True
        instantiated = foldl (\ctx (n, domain) -> extendContextType n (instantiate domain) ctx) context0 recorded
    pure (binders, instantiated, locals', [(visibility, instantiate argument) | (visibility, argument) <- applied], refinements)
  where
    explicitNames = [case child of PatVar n -> n; _ -> Identifier (Text.pack ("_pat" ++ show index)) | (index, child) <- zip [0 :: Int ..] (explicitPatterns children0)]
    -- a local definition is among the runtime locals and not among the parameters of the context.
    initialUsed = Set.fromList (contextLocals context0 ++ Map.keys locals0 ++ hiddenPatternNames children0 ++ explicitNames)
    -- the checker names the hidden fields in the pattern. the parameters of the datatype come before
    -- them and have no name there.
    hiddenNames = replicate (countHidden context0 ty0 - length (hiddenPatternNames children0)) Nothing ++ map Just (hiddenPatternNames children0)
    countHidden ctx ty = case unlocated (weakHeadNormalType ctx ty) of
        Pi visibility binder domain codomain -> (if visibility /= Explicit then 1 else 0) + countHidden (extendContextType binder domain ctx) codomain
        _ -> 0 :: Int
    applicationSpine term = collect term []
      where
        collect expression arguments = case unlocated expression of
            Application _ function argument -> collect function (argument : arguments)
            other -> (other, arguments)
    -- the neutral context decides runtime retention; the recorded neutral
    -- domains are re-typed against the scrutinee's actual type arguments for
    -- the branch body.
    go binders recorded applied used hidden ctx locals ty children = case unlocated (weakHeadNormalType ctx ty) of
        Pi visibility binder domain codomain
            | visibility /= Explicit -> do
                let impVar = fromMaybe (freshLocalIdentifier binder used) (join (listToMaybe hidden))
                    binding = if classifyType ctx domain == Computational then GhostLocal (GhostConstructor impVar) else ErasedLocal
                go binders (recorded ++ [(impVar, domain)]) (applied ++ [(visibility, Variable impVar)]) (Set.insert impVar used) (drop 1 hidden) (extendContextType impVar domain ctx) (Map.insert impVar binding locals) (substitute binder (Variable impVar) codomain) children
            | otherwise -> case children of
                [] -> failWith (UnsupportedErasurePattern pattern)
                child : rest -> do
                    let computational = classifyType ctx domain == Computational
                    case child of
                        PatVar name -> do
                            let ctx' = extendContextType name domain ctx
                                codomain' = substitute binder (Variable name) codomain
                                recorded' = recorded ++ [(name, domain)]
                                applied' = applied ++ [(Explicit, Variable name)]
                            if computational
                                then do
                                    v <- fresh
                                    go (binders ++ [v]) recorded' applied' used hidden ctx' (Map.insert name (RuntimeLocal v) locals) codomain' rest
                                else go binders recorded' applied' used hidden ctx' (Map.insert name ErasedLocal locals) codomain' rest
                        PatWild -> do
                            let name = Identifier (Text.pack ("_pat" ++ show (length explicitNames - length children)))
                                ctx' = extendContextType name domain ctx
                                codomain' = substitute binder (Variable name) codomain
                                recorded' = recorded ++ [(name, domain)]
                                applied' = applied ++ [(Explicit, Variable name)]
                            if computational
                                then do
                                    v <- fresh
                                    go (binders ++ [v]) recorded' applied' used hidden ctx' locals codomain' rest
                                else go binders recorded' applied' used hidden ctx' locals codomain' rest
                        _ -> failWith (UnsupportedErasurePattern child)
        _
            | null children -> pure (binders, recorded, ty, locals, ctx, applied)
            | otherwise -> failWith (UnsupportedErasurePattern pattern)

{- | tells whether a proof type is an identity type, which has its own case rule.
every other proof type is a proposition declared in the proposition sort.
-}
isIdentityType :: Context -> Expression -> Bool
isIdentityType context targetType = case identityHead (unlocated (weakHeadNormalType context targetType)) of
    Identity -> True
    _ -> False
  where
    identityHead term = case term of
        Application _ function _ -> identityHead (unlocated function)
        other -> other

{- | lower a case on a proof of a proposition declared in the proposition sort.
the kernel lets such a case produce data only when the proposition has a single
constructor whose data fields are all fixed by its indices, and the branch is
chosen by the type, never by the proof. so there is nothing to test at run time:
the one branch runs, and its pattern variables are erased proofs. a data field
is fixed by an index and is not stored, so a wildcard or a name the branch never
reads is accepted, while reading the name fails when the branch is lowered and
says which field was read. a second branch, a guard or a nested pattern is
refused with an explicit error instead of guessing.
-}
eraseProofCase :: Context -> Locals -> Expression -> Expression -> [CaseBranch] -> EraseM LExpr
eraseProofCase context locals expected targetType branches = case branches of
    [] -> pure LUnreachable
    [branch] -> do
        (pattern, wheres, body) <- simpleBranch branch
        case pattern of
            PatWild -> eraseWhereBlock context locals wheres body expected
            PatVar name -> eraseWhereBlock (extendContextType name targetType context) (Map.insert name ErasedLocal locals) wheres body expected
            PatCon constructor children -> do
                let canonical = resolveAlias context constructor
                fullType <- maybe (failWith (UnsupportedErasurePattern pattern)) pure (Map.lookup canonical (contextTypes context))
                (_, branchContext, branchLocals, _, _) <- bindFields pattern targetType context locals fullType children
                eraseWhereBlock branchContext (hideProofFields canonical children branchLocals) wheres body expected
            _ -> failWith (UnsupportedErasurePattern pattern)
    _ : extra : _ -> failWith (UnsupportedErasureBranch extra)

{- | marks the data fields a proof constructor pattern names as unavailable.
a proof stores nothing, so such a name must not become a runtime value: reading
it later reports the constructor and the field instead of producing a value.
fields that are proofs or types stay erased, and wildcards bind no name.
-}
hideProofFields :: Identifier -> [Pattern] -> Locals -> Locals
hideProofFields constructor children locals = foldl hide locals children
  where
    hide current child = case child of
        PatVar name | Just (RuntimeLocal _) <- Map.lookup name current -> Map.insert name (GhostLocal (GhostProofField constructor name)) current
        _ -> current

{- | explains a refusal that comes from the program rather than from a compiler
fault, in plain words. returns nothing for failures that signal a broken
invariant, which keep their internal report.
-}
describeProgramLimit :: EraseError -> Maybe Text
describeProgramLimit failure = case failure of
    UnavailableRuntimeArgument _ (GhostProofField constructor field) ->
        Just
            ( "a branch reads the field '"
                <> unIdentifier field
                <> "' of the proof constructor '"
                <> unIdentifier constructor
                <> "', but a proof is erased at run time and its data is fixed by the type; match the field with an underscore or a name the branch never uses, or get the value from the index instead"
            )
    _ -> Nothing

eraseIdentityCase :: Context -> Locals -> Expression -> Expression -> [CaseBranch] -> EraseM LExpr
eraseIdentityCase context locals expected targetType branches = case branches of
    [] -> pure LUnreachable
    [branch] -> do
        (pattern, wheres, body) <- simpleBranch branch
        case pattern of
            PatWild -> eraseWhereBlock context locals wheres body expected
            PatCon (Identifier "Refl") children
                | all (== PatWild) children -> eraseWhereBlock context locals wheres body expected
                | [typeChild, valueChild] <- children -> reflWithFields wheres typeChild valueChild body
            _ -> failWith (UnsupportedErasurePattern pattern)
    _ : extra : _ -> failWith (UnsupportedErasureBranch extra)
  where
    reflWithFields wheres typeChild valueChild body = do
        (typeArgument, lhs) <- case identityArguments (unlocated (weakHeadNormalType context targetType)) [] of
            Just (a, l, _) -> pure (a, l)
            Nothing -> failWith (UnsupportedErasurePattern (PatCon (Identifier "Refl") [typeChild, valueChild]))
        (context1, locals1) <- case typeChild of
            PatVar name -> pure (extendContextDefinition name (Universe TypeLevel) typeArgument context, Map.insert name ErasedLocal locals)
            PatWild -> pure (context, locals)
            other -> failWith (UnsupportedErasurePattern other)
        case valueChild of
            PatWild -> eraseWhereBlock context1 locals1 wheres body expected
            PatVar name
                | classifyType context typeArgument == Computational -> do
                    erasedValue <- eraseAgainst context locals lhs typeArgument
                    v <- fresh
                    LLet v erasedValue
                        <$> eraseWhereBlock (extendContextDefinition name typeArgument lhs context1) (Map.insert name (RuntimeLocal v) locals1) wheres body expected
                | otherwise ->
                    eraseWhereBlock (extendContextDefinition name typeArgument lhs context1) (Map.insert name ErasedLocal locals1) wheres body expected
            other -> failWith (UnsupportedErasurePattern other)
    identityArguments term arguments = case term of
        Application _ function argument -> identityArguments (unlocated function) (argument : arguments)
        Identity | [a, l, r] <- arguments -> Just (a, l, r)
        _ -> Nothing

{- | a fully applied constructor keeps the runtime layout fixed by its neutral
type: a field is stored iff it is explicit and computational for a neutral
instantiation, even when this application instantiates it with an erased
type or proof. partial applications use generic lowering.
-}
eraseSaturatedConstructor :: Context -> Locals -> Expression -> Identifier -> [(Visibility, Expression)] -> EraseM (Maybe LExpr)
eraseSaturatedConstructor context locals expression name arguments = do
    (table, _) <- requireConstructorMetadata
    let canonical = resolveAlias context name
    case (Map.lookup canonical table, Map.lookup canonical (contextTypes context)) of
        (Just tag, Just fullType) -> do
            mask <- neutralMask context fullType
            instantiated <- instantiate context fullType arguments
            case instantiated of
                Nothing -> pure Nothing
                Just fields
                    | length fields /= length mask -> pure Nothing
                    | otherwise -> do
                        runtime <- sequence [eraseAgainst context locals argument domain | (True, (domain, argument)) <- zip mask fields]
                        if length runtime == conArity tag
                            then pure (Just (LCon tag runtime))
                            else failWith (InconsistentConstructorArity tag (length runtime))
        _ -> pure Nothing
  where
    neutralMask ctx ty = case unlocated (weakHeadNormalType ctx ty) of
        Pi visibility binder domain codomain -> do
            fresh' <- freshName
            let retained = visibility == Explicit && classifyType ctx domain == Computational
            (retained :) <$> neutralMask (extendContextType fresh' domain ctx) (substitute binder (Variable fresh') codomain)
        _ -> pure []
    instantiate ctx ty remaining = case unlocated (weakHeadNormalType ctx ty) of
        Pi visibility binder domain codomain -> case remaining of
            [] -> pure Nothing
            (given, argument) : rest
                | given /= visibility -> failWith (UnsupportedErasureExpression expression)
                | otherwise -> fmap ((domain, argument) :) <$> instantiate ctx (substitute binder argument codomain) rest
        _ -> pure (if null remaining then Just [] else Nothing)

{- | runtime arguments follow the head's neutral telescope, so a polymorphic
parameter stays a runtime argument even when this call instantiates it with
an erased type or proof; the instantiated domain only decides whether that
argument is a value or the erased token. if the neutral telescope stops
being a function type while the instantiated one continues, the instantiated domain
decides the remaining arguments.
-}
eraseApplicationSpine :: Context -> Locals -> Expression -> Expression -> [(Visibility, Expression)] -> Expression -> EraseM LExpr
eraseApplicationSpine context locals expression headExpression arguments expected = do
    headType <- typeOf context headExpression
    erasedHead <- eraseAgainst context locals headExpression headType
    go erasedHead (0 :: Int) (Just (context, headType)) headType arguments
  where
    calleeName = case unlocated headExpression of
        Variable name | Map.notMember name locals -> resolveAlias context name
        _ -> Identifier "<local>"
    calleePolicy :: Int -> EraseM (Maybe Bool)
    calleePolicy index = do
        environment <- ask
        pure $ case unlocated headExpression of
            Variable name
                | Map.notMember name locals ->
                    Map.lookup (resolveAlias context name) (environmentRelevance environment) >>= \flags -> if index < length flags then Just (flags !! index) else Nothing
            _ -> Nothing
    -- an unavailable index may only reach a parameter proven irrelevant.
    retainedArgument index argument domain = do
        attempted <- tryErase (eraseAgainst context locals argument domain)
        case attempted of
            Right erased -> pure erased
            Left failure | Just rethrown <- attribute failure -> do
                policy <- calleePolicy index
                if policy == Just False then pure LUnitErased else failWith rethrown
            Left failure -> failWith failure
    attribute failure = case failure of
        UnavailableRuntimeArgument _ origin -> Just (UnavailableRuntimeArgument calleeName origin)
        UnavailableRuntimeMeta _ metaId -> Just (UnavailableRuntimeMeta calleeName metaId)
        GhostParameterRead{} -> Just failure
        _ -> Nothing
    go accumulator _ neutral instantiatedType [] = case neutral of
        Just (neutralContext, neutralType) -> coerceErased neutralContext neutralType expected accumulator
        Nothing -> coerceErased context instantiatedType expected accumulator
    go accumulator index neutral instantiatedType ((visibility, argument) : rest) =
        case unlocated (weakHeadNormalType context instantiatedType) of
            Pi instantiatedVisibility binder domain codomain
                | instantiatedVisibility /= visibility -> failWith (UnsupportedErasureExpression expression)
                | otherwise -> do
                    (retained, coercion, neutral') <- case neutral of
                        Just (neutralContext, neutralType) -> case unlocated (weakHeadNormalType neutralContext neutralType) of
                            Pi neutralVisibility neutralBinder neutralDomain neutralCodomain
                                | neutralVisibility /= visibility -> failWith (UnsupportedErasureExpression expression)
                                | otherwise -> do
                                    name <- freshName
                                    pure
                                        ( hasRuntimeFunctionSlot neutralVisibility (classifyType neutralContext neutralDomain)
                                        , Just (neutralContext, neutralDomain)
                                        , Just (extendContextType name neutralDomain neutralContext, substitute neutralBinder (Variable name) neutralCodomain)
                                        )
                            _ -> pure (hasRuntimeFunctionSlot visibility (classifyType context domain), Nothing, Nothing)
                        Nothing -> pure (hasRuntimeFunctionSlot visibility (classifyType context domain), Nothing, Nothing)
                    accumulator' <-
                        if retained
                            then do
                                erasedArg <- retainedArgument index argument domain
                                coercedArg <- case coercion of
                                    Just (neutralContext, neutralDomain) -> coerceErased neutralContext domain neutralDomain erasedArg
                                    Nothing -> pure erasedArg
                                pure (LApp accumulator coercedArg)
                            else pure accumulator
                    go accumulator' (index + 1) neutral' (substitute binder argument codomain) rest
            _ -> failWith (ExpectedFunctionType instantiatedType)

{- | lower a branch's checked where definitions. runtime definitions are
grouped into strongly connected components over their free variables and
emitted dependencies outermost: acyclic definitions bind outside cyclic
groups. erased definitions only
extend the typing context.
-}
eraseWhereBlock :: Context -> Locals -> [Statement] -> Expression -> Expression -> EraseM LExpr
eraseWhereBlock context locals statements body expected = do
    definitions <- catMaybes <$> mapM checkedDefinition statements
    if null definitions
        then eraseAgainst context locals body expected
        else do
            let context' = extendContextMutualDefinitions definitions context
            bindings <- mapM (bind context') definitions
            let locals' = foldl (\acc (name, binding, _, _, _) -> Map.insert name binding acc) locals bindings
                runtime = [(name, v, ty, value) | (name, RuntimeLocal v, ty, value, _) <- bindings]
                runtimeNames = Set.fromList [name | (name, _, _, _) <- runtime]
                nodes =
                    [ ((name, v, ty, value), name, [dependency | dependency <- Set.toList (freeVariables value), Set.member dependency runtimeNames])
                    | (name, v, ty, value) <- runtime
                    ]
                components = stronglyConnComp nodes
            erasedComponents <- mapM (eraseComponent context' locals') components
            innerBody <- eraseAgainst context' locals' body expected
            pure (foldr (\wrap inner -> wrap inner) innerBody erasedComponents)
  where
    checkedDefinition statement = case statement of
        FixityDeclaration{} -> pure Nothing
        Definition partial name (Just ty) value -> pure (Just (partial, name, ty, value))
        _ -> failWith (UnsupportedErasureStatement statement)
    bind context' (_, name, ty, value)
        | classifyType context' ty == Computational = do
            v <- fresh
            pure (name, RuntimeLocal v, ty, value, True)
        | otherwise = pure (name, ErasedLocal, ty, value, False)
    eraseComponent context' locals' component = case component of
        AcyclicSCC (name, v, ty, value)
            | Set.member name (freeVariables value) -> recursive [(v, ty, value)]
            | otherwise -> do
                rhs <- eraseAgainst context' locals' value ty
                pure (LLet v rhs)
        CyclicSCC members -> recursive (sortOn (\(v, _, _) -> unLVar v) [(v, ty, value) | (_, v, ty, value) <- members])
      where
        recursive members = do
            rhss <- mapM (\(v, ty, value) -> (,) v <$> eraseAgainst context' locals' value ty) members
            pure (LLetRec rhss)
