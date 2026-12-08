-- | Independent validation of a Core signature: deterministic namespaces,
-- well-sorted types, inductive-family telescopes with uniform parameters,
-- conservative strict positivity per mutual group, and checked definitions.
-- Errors are reported in a fixed order: namespaces, ordinary types, data
-- declarations, positivity, definitions.
module Core.Validate
    ( GlobalNamespace (..)
    , ValidationError (..)
    , validateGlobalEnv
    ) where

import AST (Identifier, Visibility)
import Core.Check (CoreError, check, convertible, inferSort, weakHeadNormalize)
import Core.Syntax (CaseAlt (..), DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..))
import Data.Graph (SCC (..), stronglyConnComp)
import Data.List (sort)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set

data GlobalNamespace = OrdinaryType | Definition | DataType | DataConstructor
    deriving (Eq, Ord, Show)

data ValidationError
    = DuplicateGlobalName !Identifier ![GlobalNamespace]
    | ConstructorInMultipleData !Identifier ![Identifier]
    | InvalidGlobalType !Identifier !CoreError
    | DefinitionWithoutType !Identifier
    | DefinitionOfDataConstant !Identifier
    | InvalidGlobalDefinition !Identifier !CoreError
    | InvalidDataType !Identifier !CoreError
    | InvalidDataParameterCount !Identifier !Int !Int
    | InvalidConstructorType !Identifier !Identifier !CoreError
    | ConstructorTelescopeTooShort !Identifier !Identifier !Int !Int
    | ConstructorResultMismatch !Identifier !Identifier !Term
    | ConstructorResultArity !Identifier !Identifier !Int !Int
    | ConstructorResultVisibility !Identifier !Identifier !Int !Visibility !Visibility
    | NonUniformDataParameter !Identifier !Identifier !Int !Term !Term
    | NonStrictlyPositive !Identifier !Identifier !Identifier
    deriving (Eq, Show)

validateGlobalEnv :: GlobalEnv -> Either ValidationError ()
validateGlobalEnv env = do
    validateNamespaces env
    mapM_ validateType (Map.toAscList (globalTypes env))
    mapM_ (validateData env) (Map.toAscList (globalDataDeclarations env))
    validatePositivity env
    mapM_ validateDefinition (Map.toAscList (globalDefinitions env))
  where
    validateType (name, ty) =
        either (Left . InvalidGlobalType name) (const (Right ())) (inferSort env [] ty)
    validateDefinition (name, body) = case Map.lookup name (globalTypes env) of
        Nothing -> Left (DefinitionWithoutType name)
        Just ty -> either (Left . InvalidGlobalDefinition name) Right (check env [] body ty)

validateNamespaces :: GlobalEnv -> Either ValidationError ()
validateNamespaces env = do
    mapM_
        (\(constructor, owners) -> Left (ConstructorInMultipleData constructor (sort owners)))
        (take 1 [(constructor, owners) | (constructor, owners) <- Map.toAscList ownersOf, length owners > 1])
    mapM_ checkName (Set.toAscList names)
  where
    ownersOf = Map.fromListWith (++) [(constructor, [owner]) | (owner, declaration) <- Map.toList (globalDataDeclarations env), constructor <- Map.keys (coreDataConstructors declaration)]
    constructorNames = Map.keysSet ownersOf
    dataNames = Map.keysSet (globalDataDeclarations env)
    names = Set.unions [Map.keysSet (globalTypes env), Map.keysSet (globalDefinitions env), dataNames, constructorNames]
    checkName name =
        let declared =
                [OrdinaryType | Map.member name (globalTypes env)]
                    ++ [DataType | Set.member name dataNames]
                    ++ [DataConstructor | Set.member name constructorNames]
         in -- A datatype and a constructor may share a spelling: references
            -- are qualified, so only an ordinary global may not reuse either.
            if length declared > 1 && OrdinaryType `elem` declared
                then Left (DuplicateGlobalName name declared)
                else
                    if Map.member name (globalDefinitions env) && (Set.member name dataNames || Set.member name constructorNames)
                        then Left (DefinitionOfDataConstant name)
                        else Right ()

-- | The Pi binders of a type after normalizing at every step, so a telescope
-- hidden behind a definition or a let is still counted.
peelNormalized :: GlobalEnv -> Term -> Either CoreError ([(Visibility, Term)], Term)
peelNormalized env term = do
    normalized <- weakHeadNormalize env term
    case normalized of
        Pi visibility domain codomain -> do
            (rest, result) <- peelNormalized env codomain
            pure ((visibility, domain) : rest, result)
        _ -> Right ([], normalized)

-- | A head with its arguments, outermost application last.
spine :: Term -> (Term, [(Visibility, Term)])
spine = go []
  where
    go arguments term = case term of
        Application visibility function argument -> go ((visibility, argument) : arguments) function
        _ -> (term, arguments)

validateData :: GlobalEnv -> (Identifier, DataDecl) -> Either ValidationError ()
validateData env (name, declaration) = do
    either (Left . InvalidDataType name) (const (Right ())) (inferSort env [] (coreDataType declaration))
    (dataBinders, _) <- either (Left . InvalidDataType name) Right (peelNormalized env (coreDataType declaration))
    let total = length dataBinders
        parameters = coreDataParameterCount declaration
    if parameters < 0 || parameters > total then Left (InvalidDataParameterCount name parameters total) else Right ()
    mapM_ (validateConstructor total parameters (map fst dataBinders)) (Map.toAscList (coreDataConstructors declaration))
  where
    validateConstructor total parameters dataVisibilities (constructor, constructorType) = do
        either (Left . InvalidConstructorType name constructor) (const (Right ())) (inferSort env [] constructorType)
        (binders, normalized) <- either (Left . InvalidConstructorType name constructor) Right (peelNormalized env constructorType)
        let binderCount = length binders
        if binderCount < parameters then Left (ConstructorTelescopeTooShort name constructor binderCount parameters) else Right ()
        let (headTerm, arguments) = spine normalized
        if headTerm /= Global (DataRef name) then Left (ConstructorResultMismatch name constructor normalized) else Right ()
        if length arguments /= total then Left (ConstructorResultArity name constructor total (length arguments)) else Right ()
        mapM_
            ( \(position, expected, (actual, _)) ->
                if expected /= actual then Left (ConstructorResultVisibility name constructor position expected actual) else Right ()
            )
            (zip3 [0 ..] dataVisibilities arguments)
        mapM_
            ( \position -> do
                let expected = Bound (binderCount - 1 - position)
                    actual = snd (arguments !! position)
                same <- either (Left . InvalidConstructorType name constructor) Right (convertible env expected actual)
                if same then Right () else Left (NonUniformDataParameter name constructor position expected actual)
            )
            [0 .. parameters - 1]

-- | Data names occurring in a type, looking through definitions.
occurrences :: GlobalEnv -> Term -> Either CoreError (Set Identifier)
occurrences env = go
  where
    dataNames = Map.keysSet (globalDataDeclarations env)
    go term = do
        normalized <- weakHeadNormalize env term
        case normalized of
            Global (DataRef name) -> Right (if Set.member name dataNames then Set.singleton name else Set.empty)
            Pi _ domain codomain -> Set.union <$> go domain <*> go codomain
            Lambda _ domain body -> Set.union <$> go domain <*> go body
            Application _ function argument -> Set.union <$> go function <*> go argument
            Let annotation value body -> Set.unions <$> mapM go [annotation, value, body]
            Case scrutinee motive alternatives -> Set.unions <$> mapM go (scrutinee : motive : [body | ConstructorAlt _ _ body <- alternatives])
            _ -> Right Set.empty

-- | The field types of a constructor: its binder domains after the parameters.
fieldsOf :: GlobalEnv -> Identifier -> Identifier -> DataDecl -> Term -> Either ValidationError [Term]
fieldsOf env owner constructor declaration constructorType =
    either
        (Left . InvalidConstructorType owner constructor)
        (Right . drop (coreDataParameterCount declaration) . map snd . fst)
        (peelNormalized env constructorType)

validatePositivity :: GlobalEnv -> Either ValidationError ()
validatePositivity env = do
    edges <- traverse dependencies (Map.toAscList declarations)
    let groups =
            sort
                [ sort members
                | component <- stronglyConnComp [(name, name, Set.toAscList targets) | (name, targets) <- edges]
                , let members = case component of
                        AcyclicSCC single -> [single]
                        CyclicSCC several -> several
                ]
    mapM_ checkGroup groups
  where
    declarations = globalDataDeclarations env
    dependencies (name, declaration) = do
        fields <- traverse (\(constructor, constructorType) -> fieldsOf env name constructor declaration constructorType) (Map.toAscList (coreDataConstructors declaration))
        sets <- traverse (occurrencesOf name) (concat fields)
        pure (name, Set.unions sets)
    occurrencesOf name field = either (Left . InvalidDataType name) Right (occurrences env field)
    checkGroup members = mapM_ (checkData (Set.fromList members)) members
    checkData group name = case Map.lookup name declarations of
        Nothing -> Right ()
        Just declaration ->
            mapM_
                (\(constructor, constructorType) -> fieldsOf env name constructor declaration constructorType >>= mapM_ (positive group name constructor))
                (Map.toAscList (coreDataConstructors declaration))
    positive group owner constructor field = do
        normalized <- either (Left . InvalidConstructorType owner constructor) Right (weakHeadNormalize env field)
        case normalized of
            Pi _ domain codomain -> do
                domainOccurs <- found owner constructor domain
                rejectIf group owner constructor domainOccurs
                positive group owner constructor codomain
            _ -> do
                let (headTerm, arguments) = spine normalized
                case headTerm of
                    Global (DataRef name)
                        | Set.member name group -> do
                            argumentOccurs <- Set.unions <$> mapM (found owner constructor . snd) arguments
                            rejectIf group owner constructor argumentOccurs
                    _ -> do
                        everything <- found owner constructor normalized
                        rejectIf group owner constructor everything
    found owner constructor term = either (Left . InvalidConstructorType owner constructor) Right (occurrences env term)
    rejectIf group owner constructor occurring = case Set.toAscList (Set.intersection group occurring) of
        offender : _ -> Left (NonStrictlyPositive owner constructor offender)
        [] -> Right ()
