{-# LANGUAGE OverloadedStrings #-}

module Core.Check
    ( CoreError (..)
    , infer
    , check
    , inferSort
    , convertible
    , weakHeadNormalize
    , shift
    , substituteTop
    ) where

import AST (Identifier (..), Literal (..), PrimOp (..), PrimType (..), Visibility (..))
import Control.Monad (foldM_, unless, when)
import Data.List (sortOn)
import Control.Monad.State.Strict (StateT (..), evalStateT, get, put)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set
import Core.Syntax (CaseAlt (..), DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), globalTypeOf)

data CoreError
    = UnboundBound !Int
    | UnboundGlobal !GlobalRef
    | ExpectedSort !Term
    | ExpectedPi !Term
    | VisibilityMismatch !Visibility !Visibility
    | TypeMismatch !Term !Term
    | ConversionFuelExhausted
    | ExpectedDataType !Term
    | InvalidCaseMotive !Term
    | CaseMotiveVisibility !Int !Visibility !Visibility
    | CaseMotiveDomain !Int !Term !Term
    | CaseMotiveResultNotType !CoreError
    | CaseAlternativeNotConstructor !GlobalRef
    | CaseForeignConstructor !Identifier !GlobalRef
    | UnknownCaseConstructor !Identifier !Identifier
    | DuplicateCaseAlternative !GlobalRef
    | MissingCaseAlternatives !Identifier ![GlobalRef]
    | CaseBinderCount !GlobalRef !Int !Int
    deriving (Eq, Show)

initialFuel :: Int
initialFuel = 10000

-- | Add @amount@ to every index at or above @cutoff@.
shift :: Int -> Int -> Term -> Term
shift amount cutoff term = case term of
    Bound i
        | i >= cutoff -> Bound (i + amount)
        | otherwise -> term
    Lambda v d b -> Lambda v (shift amount cutoff d) (shift amount (cutoff + 1) b)
    Application v f a -> Application v (shift amount cutoff f) (shift amount cutoff a)
    Pi v d b -> Pi v (shift amount cutoff d) (shift amount (cutoff + 1) b)
    Let t v b -> Let (shift amount cutoff t) (shift amount cutoff v) (shift amount (cutoff + 1) b)
    Case scrutinee motive alternatives ->
        Case (shift amount cutoff scrutinee) (shift amount cutoff motive) [ConstructorAlt reference count (shift amount (cutoff + count) body) | ConstructorAlt reference count body <- alternatives]
    Global _ -> term
    Sort _ -> term
    Literal _ -> term
    PrimitiveType _ -> term
    PrimitiveOp _ -> term
    Identity -> term
    Reflexivity -> term
    J -> term
    Void -> term
    Abort -> term

-- | Replace index @depth@ by @replacement@; the replacement is shifted each
-- time the traversal passes under a binder.
substitute :: Int -> Term -> Term -> Term
substitute depth replacement term = case term of
    Bound i
        | i == depth -> replacement
        | otherwise -> term
    Lambda v d b -> Lambda v (go d) (under b)
    Application v f a -> Application v (go f) (go a)
    Pi v d b -> Pi v (go d) (under b)
    Let t v b -> Let (go t) (go v) (under b)
    Case scrutinee motive alternatives ->
        Case (go scrutinee) (go motive) [ConstructorAlt reference count (substitute (depth + count) (shift count 0 replacement) body) | ConstructorAlt reference count body <- alternatives]
    Global _ -> term
    Sort _ -> term
    Literal _ -> term
    PrimitiveType _ -> term
    PrimitiveOp _ -> term
    Identity -> term
    Reflexivity -> term
    J -> term
    Void -> term
    Abort -> term
  where
    go = substitute depth replacement
    under = substitute (depth + 1) (shift 1 0 replacement)

-- | Instantiate index 0 of @body@ and close the gap left by the binder.
substituteTop :: Term -> Term -> Term
substituteTop replacement body = shift (-1) 0 (substitute 0 (shift 1 0 replacement) body)

type Normalize = StateT Int (Either CoreError)

runNormalize :: Normalize a -> Either CoreError a
runNormalize action = evalStateT action initialFuel

tick :: Normalize ()
tick = do
    fuel <- get
    when (fuel <= 0) (StateT (const (Left ConversionFuelExhausted)))
    put (fuel - 1)

-- | Weak-head normal form. Returns the globals unfolded on the way so that
-- later normalization of subterms leaves them neutral instead of looping on
-- recursive definitions.
whnf :: GlobalEnv -> Set Identifier -> Term -> Normalize (Term, Set Identifier)
whnf env unfolding term = tick >> case term of
    Application v f a -> do
        (f', unfolding') <- whnf env unfolding f
        case f' of
            Lambda _ _ body -> whnf env unfolding' (substituteTop a body)
            _ -> pure (Application v f' a, unfolding')
    Let _ value body -> whnf env unfolding (substituteTop value body)
    Global (DefinitionRef name)
        | not (Set.member name unfolding)
        , Just definition <- Map.lookup name (globalDefinitions env) ->
            whnf env (Set.insert name unfolding) definition
    Case scrutinee motive alternatives -> do
        (scrutinee', unfolding') <- whnf env unfolding scrutinee
        case iota env scrutinee' alternatives of
            Just reduced -> whnf env unfolding' reduced
            Nothing -> pure (Case scrutinee' motive alternatives, unfolding')
    _ -> pure (term, unfolding)

-- | Selects the alternative of a constructor application and substitutes its
-- fields, last field first. A scrutinee that is not a well-formed application
-- of a listed constructor stays stuck.
iota :: GlobalEnv -> Term -> [CaseAlt] -> Maybe Term
iota env scrutinee alternatives = case applicationSpine scrutinee of
    (Global reference@(ConstructorRef owner _), arguments) -> do
        declaration <- Map.lookup owner (globalDataDeclarations env)
        let fields = drop (coreDataParameterCount declaration) (map snd arguments)
        body <- case [(count, body) | ConstructorAlt candidate count body <- alternatives, candidate == reference, count == length fields] of
            [(_, body)] -> Just body
            _ -> Nothing
        Just (foldl (flip substituteTop) body (reverse fields))
    _ -> Nothing

-- | A head with its arguments, outermost application last.
applicationSpine :: Term -> (Term, [(Visibility, Term)])
applicationSpine = go []
  where
    go arguments term = case term of
        Application visibility function argument -> go ((visibility, argument) : arguments) function
        _ -> (term, arguments)

applyMany :: Term -> [(Visibility, Term)] -> Term
applyMany = foldl (\function (visibility, argument) -> Application visibility function argument)

normalize :: GlobalEnv -> Set Identifier -> Term -> Normalize Term
normalize env unfolding term = do
    (head', unfolding') <- whnf env unfolding term
    let go = normalize env unfolding'
    case head' of
        Lambda v d b -> Lambda v <$> go d <*> go b
        Pi v d b -> Pi v <$> go d <*> go b
        Application v f a -> Application v <$> go f <*> go a
        Case scrutinee motive alternatives ->
            Case <$> go scrutinee <*> go motive <*> mapM (\(ConstructorAlt reference count body) -> ConstructorAlt reference count <$> go body) alternatives
        _ -> pure head'

convertible :: GlobalEnv -> Term -> Term -> Either CoreError Bool
convertible env left right = runNormalize $ do
    left' <- normalize env Set.empty left
    right' <- normalize env Set.empty right
    pure (left' == right')

whnfPure :: GlobalEnv -> Term -> Either CoreError Term
whnfPure env term = fst <$> runNormalize (whnf env Set.empty term)

-- | Weak-head normal form under the global definitions.
weakHeadNormalize :: GlobalEnv -> Term -> Either CoreError Term
weakHeadNormalize = whnfPure

infer :: GlobalEnv -> [Term] -> Term -> Either CoreError Term
infer env locals term = case term of
    Bound i
        | i >= 0, i < length locals -> Right (shift (i + 1) 0 (locals !! i))
        | otherwise -> Left (UnboundBound i)
    Global name -> maybe (Left (UnboundGlobal name)) Right (globalTypeOf env name)
    Sort level
        | level >= -1 -> Right (Sort (level + 1))
        | otherwise -> Left (ExpectedSort term)
    Pi _ domain codomain -> do
        domainLevel <- inferSort env locals domain
        codomainLevel <- inferSort env (domain : locals) codomain
        pure (Sort (max domainLevel codomainLevel))
    Lambda visibility domain body -> do
        _ <- inferSort env locals domain
        bodyType <- infer env (domain : locals) body
        pure (Pi visibility domain bodyType)
    Application visibility function argument -> do
        functionType <- infer env locals function >>= whnfPure env
        case functionType of
            Pi expected domain codomain -> do
                when (expected /= visibility) (Left (VisibilityMismatch expected visibility))
                check env locals argument domain
                pure (substituteTop argument codomain)
            _ -> Left (ExpectedPi functionType)
    Let annotation value body -> do
        _ <- inferSort env locals annotation
        check env locals value annotation
        bodyType <- infer env (annotation : locals) body
        pure (substituteTop value bodyType)
    Literal literal -> Right $ case literal of
        LitInt _ -> PrimitiveType PTInt
        LitFloat _ -> PrimitiveType PTFloat
        LitChar _ -> PrimitiveType PTChar
        LitString _ -> charList
    PrimitiveType PTIO -> Right (Pi Explicit typeSort typeSort)
    PrimitiveType _ -> Right typeSort
    PrimitiveOp operation -> Right (primitiveOpType operation)
    Identity -> Right identityType
    Reflexivity -> Right reflexivityType
    J -> Right jType
    Void -> Right typeSort
    Abort -> Right abortType
    Case scrutinee motive alternatives -> inferCase env locals scrutinee motive alternatives

inferSort :: GlobalEnv -> [Term] -> Term -> Either CoreError Int
inferSort env locals term = do
    ty <- infer env locals term >>= whnfPure env
    case ty of
        Sort level | level >= -1 -> Right level
        _ -> Left (ExpectedSort ty)

check :: GlobalEnv -> [Term] -> Term -> Term -> Either CoreError ()
check env locals term expected = do
    actual <- infer env locals term
    accepted <- subtype actual
    when (not accepted) (Left (TypeMismatch expected actual))
  where
    subtype actual = do
        actualHead <- whnfPure env actual
        expectedHead <- whnfPure env expected
        case (actualHead, expectedHead) of
            (Sort a, Sort b) -> Right (a <= b)
            _ -> convertible env actual expected

typeSort :: Term
typeSort = Sort (-1)

charList :: Term
charList = Application Explicit (Global (DataRef (Identifier "List"))) (PrimitiveType PTChar)

identityApplied :: Term -> Term -> Term -> Term
identityApplied ty left right =
    Application Explicit (Application Explicit (Application Explicit Identity ty) left) right

identityType, reflexivityType, jType, abortType :: Term
identityType = Pi Explicit typeSort (Pi Explicit (Bound 0) (Pi Explicit (Bound 1) typeSort))
reflexivityType =
    Pi Explicit typeSort $
        Pi Explicit (Bound 0) $
            identityApplied (Bound 1) (Bound 0) (Bound 0)
jType =
    Pi Explicit typeSort $ -- A
        Pi Explicit (Bound 0) $ -- x
            Pi Explicit motive $ -- P
                Pi Explicit base $ -- d
                    Pi Explicit (Bound 3) $ -- y
                        Pi Explicit (identityApplied (Bound 4) (Bound 3) (Bound 0)) $ -- p
                            Application Explicit (Application Explicit (Bound 3) (Bound 1)) (Bound 0)
  where
    motive = Pi Explicit (Bound 1) (Pi Explicit (identityApplied (Bound 2) (Bound 1) (Bound 0)) typeSort)
    base =
        Application Explicit
            (Application Explicit (Bound 0) (Bound 1))
            (Application Explicit (Application Explicit Reflexivity (Bound 2)) (Bound 1))
abortType = Pi Explicit typeSort (Pi Explicit Void (Bound 1))

primitiveOpType :: PrimOp -> Term
primitiveOpType operation = case operation of
    NatToInt -> unary (Global (DataRef (Identifier "Nat"))) int
    IntNeg -> unary int int
    FloatNeg -> unary float float
    IntAdd -> binary int int int
    IntSub -> binary int int int
    IntMul -> binary int int int
    IntPow -> binary int int int
    IntDiv -> binary int int int
    IntMod -> binary int int int
    IntEq -> binary int int bool
    IntNeq -> binary int int bool
    IntLt -> binary int int bool
    IntLe -> binary int int bool
    IntGt -> binary int int bool
    IntGe -> binary int int bool
    BoolEq -> binary bool bool bool
    FloatAdd -> binary float float float
    FloatSub -> binary float float float
    FloatMul -> binary float float float
    FloatDiv -> binary float float float
    FloatEq -> binary float float bool
    FloatLt -> binary float float bool
    FloatLe -> binary float float bool
    FloatGt -> binary float float bool
    FloatGe -> binary float float bool
    StringAppend -> binary charList charList charList
    StringEq -> binary charList charList bool
    CharEq -> binary char char bool
    IntToFloat -> unary int float
    FloatToInt -> unary float int
    FloatTruncate -> unary float int
    CharToInt -> unary char int
    IntToChar -> unary int char
    StringLength -> unary charList int
    StringToList -> unary charList charList
    ListToString -> unary charList charList
    IntToString -> unary int charList
    FloatToString -> unary float charList
    CharToString -> unary char charList
    FloatSqrt -> unary float float
    FloatSin -> unary float float
    FloatCos -> unary float float
    FloatExp -> unary float float
    FloatLog -> unary float float
    StringIndex -> binary charList int (Application Explicit (Global (DataRef (Identifier "Maybe"))) char)
    StringSlice -> binary charList int charList
    IntFold ->
        Pi Implicit typeSort $ -- A
            Pi Explicit int $ -- n
                Pi Explicit (Bound 1) $ -- z
                    Pi Explicit (Pi Explicit int (Pi Explicit (Bound 3) (Bound 4))) $ -- step
                        Bound 3
    IOPure -> Pi Implicit typeSort (Pi Explicit (Bound 0) (ioOf (Bound 1)))
    IOBind ->
        Pi Implicit typeSort $ -- a
            Pi Implicit typeSort $ -- b
                Pi Explicit (ioOf (Bound 1)) $
                    Pi Explicit (Pi Explicit (Bound 2) (ioOf (Bound 2))) $
                        ioOf (Bound 2)
    IOPutStr -> unary charList (ioOf unit)
    IOPutStrLn -> unary charList (ioOf unit)
    IOGetLine -> ioOf charList
    IOReadFile -> unary charList (ioOf charList)
    IOWriteFile -> binary charList charList (ioOf unit)
  where
    unary domain codomain = Pi Explicit domain codomain
    binary left right codomain = Pi Explicit left (Pi Explicit right codomain)
    int = PrimitiveType PTInt
    float = PrimitiveType PTFloat
    char = PrimitiveType PTChar
    bool = Global (DataRef (Identifier "Bool"))
    unit = Global (DataRef (Identifier "Unit"))
    ioOf = Application Explicit (PrimitiveType PTIO)

-- | The Pi binders of a type after normalizing at every step.
peelTelescope :: GlobalEnv -> Term -> Either CoreError ([(Visibility, Term)], Term)
peelTelescope env term = do
    normalized <- whnfPure env term
    case normalized of
        Pi visibility domain codomain -> do
            (rest, result) <- peelTelescope env codomain
            pure ((visibility, domain) : rest, result)
        _ -> Right ([], normalized)

-- | Applies the leading Pis of a type to arguments, checking each against its
-- domain. Returns the Pi visibilities and the instantiated remainder.
instantiateLeading :: GlobalEnv -> [Term] -> [Term] -> Term -> Either CoreError ([Visibility], Term)
instantiateLeading env locals arguments ty = go arguments ty []
  where
    go [] remaining visibilities = Right (reverse visibilities, remaining)
    go (argument : rest) current visibilities = do
        normalized <- whnfPure env current
        case normalized of
            Pi visibility domain codomain -> do
                check env locals argument domain
                go rest (substituteTop argument codomain) (visibility : visibilities)
            _ -> Left (ExpectedPi normalized)

inferCase :: GlobalEnv -> [Term] -> Term -> Term -> [CaseAlt] -> Either CoreError Term
inferCase env locals scrutinee motive alternatives = do
    scrutineeType <- infer env locals scrutinee >>= whnfPure env
    let (headTerm, arguments) = applicationSpine scrutineeType
    (dataName, declaration) <- case headTerm of
        Global (DataRef name) | Just found <- Map.lookup name (globalDataDeclarations env) -> Right (name, found)
        _ -> Left (ExpectedDataType scrutineeType)
    (dataBinders, _) <- peelTelescope env (coreDataType declaration)
    let parameterCount = coreDataParameterCount declaration
        (parameterVisibilities, indexVisibilities) = splitAt parameterCount (map fst dataBinders)
        (parameters, indices) = splitAt parameterCount (map snd arguments)
        indexApplication = zip indexVisibilities
    when (length arguments /= length dataBinders || map fst arguments /= map fst dataBinders) (Left (ExpectedDataType scrutineeType))
    (_, indexTelescope) <- instantiateLeading env locals parameters (coreDataType declaration)
    motiveType <- infer env locals motive
    checkMotive env locals dataName parameterVisibilities indexVisibilities parameters indexTelescope motiveType
    checkAlternatives env locals dataName declaration parameters motive alternatives
    pure (applyMany motive (indexApplication indices ++ [(Explicit, scrutinee)]))

checkMotive :: GlobalEnv -> [Term] -> Identifier -> [Visibility] -> [Visibility] -> [Term] -> Term -> Term -> Either CoreError ()
checkMotive env locals dataName parameterVisibilities indexVisibilities parameters = go 0 locals
  where
    indexCount = length indexVisibilities
    go position context expectedType actualType = do
        expected <- whnfPure env expectedType
        actual <- whnfPure env actualType
        if position < indexCount
            then case (expected, actual) of
                (Pi expectedVisibility expectedDomain expectedCodomain, Pi actualVisibility actualDomain actualCodomain) -> do
                    when (expectedVisibility /= actualVisibility) (Left (CaseMotiveVisibility position expectedVisibility actualVisibility))
                    same <- convertible env expectedDomain actualDomain
                    unless same (Left (CaseMotiveDomain position expectedDomain actualDomain))
                    go (position + 1) (expectedDomain : context) expectedCodomain actualCodomain
                _ -> Left (InvalidCaseMotive actual)
            else case actual of
                Pi Explicit valueDomain result -> do
                    let family = zip parameterVisibilities (map (shift indexCount 0) parameters) ++ zip indexVisibilities [Bound (indexCount - 1 - i) | i <- [0 .. indexCount - 1]]
                        expectedDomain = applyMany (Global (DataRef dataName)) family
                    same <- convertible env expectedDomain valueDomain
                    unless same (Left (CaseMotiveDomain indexCount expectedDomain valueDomain))
                    normalizedResult <- whnfPure env result
                    case normalizedResult of
                        Sort level | level >= -1 -> Right ()
                        _ -> Left (CaseMotiveResultNotType (ExpectedSort normalizedResult))
                Pi visibility _ _ -> Left (CaseMotiveVisibility indexCount Explicit visibility)
                _ -> Left (InvalidCaseMotive actual)

checkAlternatives :: GlobalEnv -> [Term] -> Identifier -> DataDecl -> [Term] -> Term -> [CaseAlt] -> Either CoreError ()
checkAlternatives env locals dataName declaration parameters motive alternatives = do
    foldM_ checkForm [] alternatives
    let missing = [ConstructorRef dataName constructor | constructor <- Map.keys (coreDataConstructors declaration), ConstructorRef dataName constructor `notElem` [reference | ConstructorAlt reference _ _ <- alternatives]]
    unless (null missing) (Left (MissingCaseAlternatives dataName missing))
    mapM_ checkBranch (sortOn (\(ConstructorAlt reference _ _) -> reference) alternatives)
  where
    checkForm seen (ConstructorAlt reference _ _) = case reference of
        ConstructorRef owner constructor
            | owner /= dataName -> Left (CaseForeignConstructor dataName reference)
            | Map.notMember constructor (coreDataConstructors declaration) -> Left (UnknownCaseConstructor dataName constructor)
            | reference `elem` seen -> Left (DuplicateCaseAlternative reference)
            | otherwise -> Right (reference : seen)
        _ -> Left (CaseAlternativeNotConstructor reference)
    checkBranch (ConstructorAlt reference count body) = do
        constructorType <- maybe (Left (UnboundGlobal reference)) Right (globalTypeOf env reference)
        (parameterVisibilities, remaining) <- instantiateLeading env locals parameters constructorType
        (fields, result) <- peelTelescope env remaining
        let fieldCount = length fields
        when (fieldCount /= count) (Left (CaseBinderCount reference fieldCount count))
        let branchLocals = foldl (flip (:)) locals (map snd fields)
            constructorValue =
                applyMany
                    (applyMany (Global reference) (zip parameterVisibilities (map (shift fieldCount 0) parameters)))
                    [(visibility, Bound (fieldCount - 1 - position)) | (position, (visibility, _)) <- zip [0 ..] fields]
            (_, resultArguments) = applicationSpine result
            parameterCount = coreDataParameterCount declaration
            constructorIndices = drop parameterCount resultArguments
            expected = applyMany (shift fieldCount 0 motive) (constructorIndices ++ [(Explicit, constructorValue)])
        check env branchLocals body expected
