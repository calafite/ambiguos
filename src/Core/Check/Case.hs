-- | Typing and reduction of constructor @Case@. It sits beside the generic
-- kernel and reaches it only through 'CaseOps', so it cannot depend on it.
module Core.Check.Case
    ( CaseOps (..)
    , inferCase
    , reduceConstructorCase
    ) where

import AST (Identifier, Visibility (..))
import Control.Monad (foldM_, unless, when)
import Core.Error (CoreError (..))
import Core.Syntax (CaseAlt (..), DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), globalTypeOf)
import Core.Term (applicationSpine, applyMany, shift, substituteTop)
import Data.List (sortOn)
import qualified Data.Map.Strict as Map

data CaseOps = CaseOps
    { caseInfer :: [Term] -> Term -> Either CoreError Term
    , caseCheck :: [Term] -> Term -> Term -> Either CoreError ()
    , caseWhnf :: Term -> Either CoreError Term
    , caseConvertible :: Term -> Term -> Either CoreError Bool
    }

-- | Selects the alternative of a constructor application and substitutes its
-- fields, last field first. A scrutinee that is not a well-formed application
-- of a listed constructor stays stuck.
reduceConstructorCase :: GlobalEnv -> Term -> [CaseAlt] -> Maybe Term
reduceConstructorCase env scrutinee alternatives = case applicationSpine scrutinee of
    (Global reference@(ConstructorRef owner _), arguments) -> do
        declaration <- Map.lookup owner (globalDataDeclarations env)
        let fields = drop (coreDataParameterCount declaration) (map snd arguments)
        body <- case [(count, body) | ConstructorAlt candidate count body <- alternatives, candidate == reference, count == length fields] of
            [(_, body)] -> Just body
            _ -> Nothing
        Just (foldl (flip substituteTop) body (reverse fields))
    _ -> Nothing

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
inferCase ops env locals scrutinee motive alternatives = do
    scrutineeType <- caseInfer ops locals scrutinee >>= caseWhnf ops
    let (headTerm, arguments) = applicationSpine scrutineeType
    (dataName, declaration) <- case headTerm of
        Global (DataRef name) | Just found <- Map.lookup name (globalDataDeclarations env) -> Right (name, found)
        _ -> Left (ExpectedDataType scrutineeType)
    (dataBinders, _) <- peelTelescope ops (coreDataType declaration)
    let parameterCount = coreDataParameterCount declaration
        (parameterVisibilities, indexVisibilities) = splitAt parameterCount (map fst dataBinders)
        (parameters, indices) = splitAt parameterCount (map snd arguments)
        indexApplication = zip indexVisibilities
    when (length arguments /= length dataBinders || map fst arguments /= map fst dataBinders) (Left (ExpectedDataType scrutineeType))
    (_, indexTelescope) <- instantiateLeading ops locals parameters (coreDataType declaration)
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
