{-# LANGUAGE OverloadedStrings #-}

-- | Typing and reduction of @Case@ on constructors, literals and equality
-- proofs. It sits beside the generic
-- kernel and reaches it only through 'CaseOps', so it cannot depend on it.
module Core.Check.Case
    ( CaseOps (..)
    , inferCase
    , reduceCase
    ) where

import AST (Identifier (..), Literal (..), Visibility (..))
import Control.Monad (foldM_, unless, when)
import Core.Error (CoreError (..))
import Core.Syntax (CaseAlt (..), DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), alternativeBody, globalTypeOf)
import Core.Term (applicationSpine, applyMany, shift, substituteTop)
import Data.List (sortOn)
import qualified Data.Map.Strict as Map
import Data.Text (Text)
import qualified Data.Text as Text

data CaseOps = CaseOps
    { caseInfer :: [Term] -> Term -> Either CoreError Term
    , caseCheck :: [Term] -> Term -> Term -> Either CoreError ()
    , caseWhnf :: Term -> Either CoreError Term
    , caseConvertible :: Term -> Term -> Either CoreError Bool
    }

-- | Selects the alternative a scrutinee reduces to: a constructor application
-- substitutes its fields (last field first), a literal takes its first matching
-- literal alternative or the default, and a reflexivity proof takes the
-- equality alternative. Malformed alternatives and neutral scrutinees stay stuck.
reduceCase :: GlobalEnv -> Term -> [CaseAlt] -> Maybe Term
reduceCase env scrutinee alternatives = case (scrutinee, applicationSpine scrutinee) of
    (Literal literal, _) -> reduceLiteral literal alternatives
    (_, (Global reference@(ConstructorRef owner _), arguments))
        | any isLiteralForm alternatives -> do
            text <- termToStringLiteral env scrutinee
            reduceLiteral (LitString text) alternatives
        | otherwise -> do
            declaration <- Map.lookup owner (globalDataDeclarations env)
            let fields = drop (coreDataParameterCount declaration) (map snd arguments)
            body <- case [(count, body) | ConstructorAlt candidate count body <- alternatives, candidate == reference, count == length fields] of
                [(_, body)] -> Just body
                _ -> Nothing
            Just (foldr (\(remaining, field) acc -> substituteTop (shift remaining 0 field) acc) body (zip [0 ..] fields))
    (_, (Reflexivity, [(Explicit, _), (Explicit, _)])) -> case alternatives of
        [ReflAlt body] -> Just body
        _ -> Nothing
    _ -> Nothing

isLiteralForm :: CaseAlt -> Bool
isLiteralForm alternative = case alternative of
    LiteralAlt _ _ -> True
    DefaultAlt _ -> True
    _ -> False

termToStringLiteral :: GlobalEnv -> Term -> Maybe Text
termToStringLiteral env term = case term of
    Literal (LitString s) -> Just s
    _ -> case applicationSpine term of
        (Global (ConstructorRef (Identifier "List") (Identifier "[]")), arguments) -> do
            paramCount <- listParamCount
            if length arguments == paramCount
                then Just Text.empty
                else Nothing
        (Global (ConstructorRef (Identifier "List") (Identifier ":")), arguments) -> do
            paramCount <- listParamCount
            case drop paramCount arguments of
                [(Explicit, Literal (LitChar c)), (Explicit, rest)] ->
                    Text.cons c <$> termToStringLiteral env rest
                _ -> Nothing
        _ -> Nothing
  where
    listParamCount = coreDataParameterCount <$> Map.lookup (Identifier "List") (globalDataDeclarations env)

reduceLiteral :: Literal -> [CaseAlt] -> Maybe Term
reduceLiteral literal alternatives = do
    let patterns = [pattern | LiteralAlt pattern _ <- alternatives]
    defaultBody <- case [body | DefaultAlt body <- alternatives] of
        [body] -> Just body
        _ -> Nothing
    if any (uncurry literalsOverlap) (earlierPairs patterns) || length patterns + 1 /= length alternatives
        then Nothing
        else Just (case [body | LiteralAlt pattern body <- alternatives, literalsOverlap pattern literal] of
            body : _ -> body
            [] -> defaultBody)

-- | Runtime pattern equality: NaN matches nothing and the two zeros match.
literalsOverlap :: Literal -> Literal -> Bool
literalsOverlap (LitFloat left) (LitFloat right) = not (isNaN left || isNaN right) && left == right
literalsOverlap left right = left == right

earlierPairs :: [a] -> [(a, a)]
earlierPairs items = [(earlier, later) | (position, later) <- zip [0 :: Int ..] items, earlier <- take position items]

-- | The Pi binders of a type after normalizing at every step.
peelTelescope :: CaseOps -> Term -> Either CoreError ([(Visibility, Term)], Term)
peelTelescope ops term = do
    normalized <- caseWhnf ops term
    case normalized of
        Pi visibility domain codomain -> do
            (rest, result) <- peelTelescope ops codomain
            pure ((visibility, domain) : rest, result)
        _ -> Right ([], normalized)

-- | Applies the leading Pis of a type to arguments, checking each against its
-- domain. Returns the Pi visibilities and the instantiated remainder.
instantiateLeading :: CaseOps -> [Term] -> [Term] -> Term -> Either CoreError ([Visibility], Term)
instantiateLeading ops locals arguments ty = go arguments ty []
  where
    go [] remaining visibilities = Right (reverse visibilities, remaining)
    go (argument : rest) current visibilities = do
        normalized <- caseWhnf ops current
        case normalized of
            Pi visibility domain codomain -> do
                caseCheck ops locals argument domain
                go rest (substituteTop argument codomain) (visibility : visibilities)
            _ -> Left (ExpectedPi normalized)

inferCase :: CaseOps -> GlobalEnv -> [Term] -> Term -> Term -> [CaseAlt] -> Either CoreError Term
inferCase ops env locals scrutinee motive alternatives
    | any isLiteralForm alternatives = inferLiteralCase ops locals scrutinee motive alternatives
    | any isReflForm alternatives = inferReflCase ops locals scrutinee motive alternatives
    | otherwise = inferConstructorCase ops env locals scrutinee motive alternatives
  where
    isReflForm alternative = case alternative of
        ReflAlt _ -> True
        _ -> False

inferConstructorCase :: CaseOps -> GlobalEnv -> [Term] -> Term -> Term -> [CaseAlt] -> Either CoreError Term
inferConstructorCase ops env locals scrutinee motive alternatives = do
    scrutineeType <- caseInfer ops locals scrutinee >>= caseWhnf ops
    let (headTerm, arguments) = applicationSpine scrutineeType
    (dataName, declaration) <- case headTerm of
        Identity -> Left MissingReflAlternative
        Global (DataRef name) | Just found <- Map.lookup name (globalDataDeclarations env) -> Right (name, found)
        _ -> Left (ExpectedDataType scrutineeType)
    (dataBinders, _) <- peelTelescope ops (coreDataType declaration)
    let parameterCount = coreDataParameterCount declaration
        (parameterVisibilities, indexVisibilities) = splitAt parameterCount (map fst dataBinders)
        (parameters, indices) = splitAt parameterCount (map snd arguments)
        indexApplication = zip indexVisibilities
    when (length arguments /= length dataBinders || map fst arguments /= map fst dataBinders) (Left (ExpectedDataType scrutineeType))
    (_, indexTelescope) <- instantiateLeading ops locals parameters (coreDataType declaration)
    _ <- instantiateLeading ops locals indices indexTelescope
    motiveType <- caseInfer ops locals motive
    checkMotive ops locals dataName parameterVisibilities indexVisibilities parameters indexTelescope motiveType
    checkAlternatives ops env locals dataName declaration parameters motive alternatives
    pure (applyMany motive (indexApplication indices ++ [(Explicit, scrutinee)]))

checkMotive :: CaseOps -> [Term] -> Identifier -> [Visibility] -> [Visibility] -> [Term] -> Term -> Term -> Either CoreError ()
checkMotive ops locals dataName parameterVisibilities indexVisibilities parameters = go 0 locals
  where
    indexCount = length indexVisibilities
    go position context expectedType actualType = do
        expected <- caseWhnf ops expectedType
        actual <- caseWhnf ops actualType
        if position < indexCount
            then case (expected, actual) of
                (Pi expectedVisibility expectedDomain expectedCodomain, Pi actualVisibility actualDomain actualCodomain) -> do
                    when (expectedVisibility /= actualVisibility) (Left (CaseMotiveVisibility position expectedVisibility actualVisibility))
                    same <- caseConvertible ops expectedDomain actualDomain
                    unless same (Left (CaseMotiveDomain position expectedDomain actualDomain))
                    go (position + 1) (expectedDomain : context) expectedCodomain actualCodomain
                _ -> Left (InvalidCaseMotive actual)
            else case actual of
                Pi Explicit valueDomain result -> do
                    let family = zip parameterVisibilities (map (shift indexCount 0) parameters) ++ zip indexVisibilities [Bound (indexCount - 1 - i) | i <- [0 .. indexCount - 1]]
                        expectedDomain = applyMany (Global (DataRef dataName)) family
                    same <- caseConvertible ops expectedDomain valueDomain
                    unless same (Left (CaseMotiveDomain indexCount expectedDomain valueDomain))
                    normalizedResult <- caseWhnf ops result
                    case normalizedResult of
                        Sort level | level >= -1 -> Right ()
                        _ -> Left (CaseMotiveResultNotType (ExpectedSort normalizedResult))
                Pi visibility _ _ -> Left (CaseMotiveVisibility indexCount Explicit visibility)
                _ -> Left (InvalidCaseMotive actual)

checkAlternatives :: CaseOps -> GlobalEnv -> [Term] -> Identifier -> DataDecl -> [Term] -> Term -> [CaseAlt] -> Either CoreError ()
checkAlternatives ops env locals dataName declaration parameters motive alternatives = do
    foldM_ checkForm [] alternatives
    let missing = [ConstructorRef dataName constructor | constructor <- Map.keys (coreDataConstructors declaration), ConstructorRef dataName constructor `notElem` [reference | ConstructorAlt reference _ _ <- alternatives]]
    unless (null missing) (Left (MissingCaseAlternatives dataName missing))
    mapM_ checkBranch (sortOn (\(reference, _, _) -> reference) [(reference, count, body) | ConstructorAlt reference count body <- alternatives])
  where
    checkForm seen alternative = case alternative of
        ConstructorAlt reference _ _ -> checkReference seen reference
        other -> Left (CaseAlternativeForm other)
    checkReference seen reference = case reference of
        ConstructorRef owner constructor
            | owner /= dataName -> Left (CaseForeignConstructor dataName reference)
            | Map.notMember constructor (coreDataConstructors declaration) -> Left (UnknownCaseConstructor dataName constructor)
            | reference `elem` seen -> Left (DuplicateCaseAlternative reference)
            | otherwise -> Right (reference : seen)
        _ -> Left (CaseAlternativeNotConstructor reference)
    checkBranch (reference, count, body) = do
        constructorType <- maybe (Left (UnboundGlobal reference)) Right (globalTypeOf env reference)
        (parameterVisibilities, remaining) <- instantiateLeading ops locals parameters constructorType
        (fields, result) <- peelTelescope ops remaining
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
        caseCheck ops branchLocals body expected

-- | Checks a motive that binds the listed domains explicitly, each expressed
-- under the binders before it, and returns a type.
checkSimpleMotive :: CaseOps -> [Term] -> Term -> Either CoreError ()
checkSimpleMotive ops = go 0
  where
    go position expectedDomains actualType = do
        actual <- caseWhnf ops actualType
        case (expectedDomains, actual) of
            (expected : rest, Pi visibility domain codomain) -> do
                when (visibility /= Explicit) (Left (CaseMotiveVisibility position Explicit visibility))
                same <- caseConvertible ops expected domain
                unless same (Left (CaseMotiveDomain position expected domain))
                go (position + 1) rest codomain
            (_ : _, _) -> Left (InvalidCaseMotive actual)
            ([], Sort level) | level >= -1 -> Right ()
            ([], _) -> Left (CaseMotiveResultNotType (ExpectedSort actual))

inferLiteralCase :: CaseOps -> [Term] -> Term -> Term -> [CaseAlt] -> Either CoreError Term
inferLiteralCase ops locals scrutinee motive alternatives = do
    mapM_ (\alternative -> case alternative of LiteralAlt _ _ -> Right (); DefaultAlt _ -> Right (); other -> Left (CaseAlternativeForm other)) alternatives
    scrutineeType <- caseInfer ops locals scrutinee >>= caseWhnf ops
    case length [() | DefaultAlt _ <- alternatives] of
        0 -> Left (MissingDefaultAlternative scrutineeType)
        1 -> Right ()
        _ -> Left MultipleDefaultAlternatives
    let patterns = [pattern | LiteralAlt pattern _ <- alternatives]
    mapM_ (\(earlier, later) -> when (literalsOverlap earlier later) (Left (DuplicateLiteralAlternative later))) (earlierPairs patterns)
    mapM_
        ( \pattern -> do
            actual <- caseInfer ops locals (Literal pattern)
            same <- caseConvertible ops scrutineeType actual
            unless same (Left (LiteralAlternativeType pattern scrutineeType actual))
        )
        patterns
    motiveType <- caseInfer ops locals motive
    checkSimpleMotive ops [scrutineeType] motiveType
    let motiveAt argument = applyMany motive [(Explicit, argument)]
    mapM_
        ( \alternative -> case alternative of
            LiteralAlt pattern body -> caseCheck ops locals body (motiveAt (Literal pattern))
            _ -> caseCheck ops locals (alternativeBody alternative) (motiveAt scrutinee)
        )
        alternatives
    pure (motiveAt scrutinee)

inferReflCase :: CaseOps -> [Term] -> Term -> Term -> [CaseAlt] -> Either CoreError Term
inferReflCase ops locals scrutinee motive alternatives = do
    mapM_ (\alternative -> case alternative of ReflAlt _ -> Right (); other -> Left (CaseAlternativeForm other)) alternatives
    case length alternatives of
        1 -> Right ()
        _ -> Left DuplicateReflAlternative
    scrutineeType <- caseInfer ops locals scrutinee >>= caseWhnf ops
    (domain, left, right) <- case applicationSpine scrutineeType of
        (Identity, [(Explicit, domain), (Explicit, left), (Explicit, right)]) -> Right (domain, left, right)
        _ -> Left (ExpectedDataType scrutineeType)
    motiveType <- caseInfer ops locals motive
    let proofDomain = applyMany Identity [(Explicit, shift 1 0 domain), (Explicit, shift 1 0 left), (Explicit, Bound 0)]
    checkSimpleMotive ops [domain, proofDomain] motiveType
    let reflexivity = applyMany Reflexivity [(Explicit, domain), (Explicit, left)]
        expected = applyMany motive [(Explicit, left), (Explicit, reflexivity)]
    mapM_ (\alternative -> caseCheck ops locals (alternativeBody alternative) expected) alternatives
    pure (applyMany motive [(Explicit, right), (Explicit, scrutinee)])
