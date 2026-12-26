{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-24
-- modified: 2026-12-26

{- | the termination of the definitions of a core environment.

the analysis reads only checked terms and declarations and takes nothing from the elaborator. a
clique of definitions is accepted when every endless chain of calls inside it would make some
argument smaller for ever (the size-change principle of Lee, Jones and Ben-Amram), and an argument
is smaller only when the recursor of a datatype says so. the sizes are these: a value of a datatype
is a tree whose immediate subtrees are the fields that the declaration gives the type of the
datatype or of a partner in its group, and an integer above a literal can be counted down to it.
nothing else has a size. in particular a value of a type variable has none, since an equation
between types may identify a type of small values with a type of large ones, and a field whose
declared type is a parameter of the datatype is not a subtree, whatever stands for the parameter.
-}
module Core.Termination (
    unjustifiedDefinitions,
) where

import AST (Identifier (..), Literal (..), PrimOp (..), PrimType (..), Visibility (..))
import Core.Check (weakHeadNormalize)
import Core.DeclarationOrder (globalReferences)
import Core.Dictionary (analysedDefinitions)
import Core.Syntax (CaseAlt (..), DataDecl (..), GlobalEnv (..), GlobalRef (..), Term (..), alternativeBody)
import Core.Term (applicationSpine)
import Data.Graph (SCC (..), stronglyConnComp)
import Data.List (sort)
import Data.Map.Strict (Map)
import qualified Data.Map.Lazy as LazyMap
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set

-- | how an argument compares with a parameter of the caller.
data SizeRelation
    = StrictlySmaller
    | NotLarger
    deriving (Eq, Ord, Show)

-- | the relations of one call: from the parameters of the caller, counted by the first number, to those of the callee.
data SizeMatrix = SizeMatrix !Int !(Map (Int, Int) SizeRelation)
    deriving (Eq, Ord, Show)

-- | the kind of size the values of a type have. two datatypes can be compared when they are in the group with the same number.
data Measure
    = IntegerMeasure
    | GroupMeasure !Int
    deriving (Eq, Show)

-- | what the declaration of a constructor says of one of its fields.
data FieldRole
    = Subtree
    | FunctionToSubtrees
    | OtherField
    deriving (Eq, Show)

-- | the number of the mutual group of every datatype, and the roles of the fields of every constructor.
data DataSizes = DataSizes
    { groupNumbers :: Map Identifier Int
    , constructorRoles :: Map GlobalRef [FieldRole]
    }

-- | a definition of a clique: the sizes of its parameters, the domains of its leading lambdas, and the body below them.
data Member = Member
    { memberName :: !Identifier
    , memberMeasures :: ![Maybe Measure]
    , memberDomains :: ![Term]
    , memberBody :: !Term
    }

-- | what is known of a variable: how it compares with some parameters, or that it is a function whose results are smaller than some.
data Knowledge
    = Sized !(Map Int SizeRelation)
    | SmallerResults !(Set Int)

{- | how a tree is built, as far as the matches around a place show it: a variable of which nothing is known, or a
constructor over the shapes of its recursive fields. the other fields are left out. two trees with one shape have the same
immediate subtrees, by induction on the shape, and so the same size, whatever their other fields are.
-}
data Shape
    = Unmatched !Int
    | Built !GlobalRef ![Shape]
    deriving (Eq)

-- | the facts at one place of a body. variables are named by their level, counted from the outermost binder.
data Scope = Scope
    { scopeDepth :: !Int
    , scopeKnowledge :: !(Map Int Knowledge)
    , scopeShapes :: !(Map Int Shape)
    , scopeBounded :: !(Set Int)
    , scopeGuards :: !(Map Int (Int, Identifier))
    }

{- | the definitions whose recursion is not justified, in the order of the cliques and then by name.
the graph of the cliques follows the bodies and the declared types. a cycle that passes through a
type is never justified, because a type must make sense before the definition it is given to.
-}
unjustifiedDefinitions :: GlobalEnv -> [Identifier]
unjustifiedDefinitions env = concatMap uncheckedIn (stronglyConnComp [(name, name, Set.toAscList uses) | (name, uses) <- Map.toAscList references])
  where
    definitions = analysedDefinitions env
    sizes = dataSizes env
    references = Map.mapWithKey (\name body -> Set.intersection (Map.keysSet definitions) (Set.union (definitionReferences body) (typeReferences env name))) definitions
    uncheckedIn component = case component of
        AcyclicSCC _ -> []
        CyclicSCC clique -> unjustifiedIn env sizes [(name, body) | name <- sort clique, Just body <- [Map.lookup name definitions]]

-- | the definitions a term names.
definitionReferences :: Term -> Set Identifier
definitionReferences term = Set.fromList [name | DefinitionRef name <- Set.toList (globalReferences term)]

-- | the definitions the declared type of a constant names.
typeReferences :: GlobalEnv -> Identifier -> Set Identifier
typeReferences env name = foldMap definitionReferences (Map.lookup name (globalTypes env))

{- | the members of a clique that may call themselves for ever.
the types of the parameters are read in the whole environment. a type that unfolds to a member of
the clique makes a cycle through that type, which is refused on its own, so no accepted clique has
a size that depends on the clique.
-}
unjustifiedIn :: GlobalEnv -> DataSizes -> [(Identifier, Term)] -> [Identifier]
unjustifiedIn env sizes clique = [memberName member | member <- members, Set.member (memberName member) looping]
  where
    members = [readMember env sizes name body | (name, body) <- clique]
    arities = Map.fromList [(memberName member, memberMeasures member) | member <- members]
    looping = loopsWithoutDecrease [(memberName caller, callee, matrix) | caller <- members, (callee, matrix) <- memberCalls env sizes arities caller]

-- | reads a definition: the domains of its leading lambdas, each with the size of its values, and the body.
readMember :: GlobalEnv -> DataSizes -> Identifier -> Term -> Member
readMember env sizes name definition = Member name (map (measureOf env sizes) domains) domains body
  where
    (domains, body) = leadingDomains definition

-- | splits the leading lambdas of a definition from the body below them.
leadingDomains :: Term -> ([Term], Term)
leadingDomains term = case term of
    Lambda _ domain inner ->
        let (domains, body) = leadingDomains inner
         in (domain : domains, body)
    _ -> ([], term)

{- | the size that the values of a type have, if any.
the type is reduced to its weak head form with its variables left unknown. a variable, a product, a
stuck match, a quotient, an identity and a type that cannot be reduced within the budget have none.
-}
measureOf :: GlobalEnv -> DataSizes -> Term -> Maybe Measure
measureOf env sizes term = case weakHeadNormalize env term of
    Right (PrimitiveType PTInt) -> Just IntegerMeasure
    Right normalized
        | (Global (DataRef name), _) <- applicationSpine normalized -> GroupMeasure <$> Map.lookup name (groupNumbers sizes)
    _ -> Nothing

-- | reads the groups of the datatypes and the roles of the fields from the declarations alone.
dataSizes :: GlobalEnv -> DataSizes
dataSizes env = DataSizes{groupNumbers = numbers, constructorRoles = roles}
  where
    heads =
        LazyMap.fromList
            [ (ConstructorRef owner constructor, map (fieldHead env) (constructorFields env declaration constructorType))
            | (owner, declaration) <- Map.toList (globalDataDeclarations env)
            , (constructor, constructorType) <- Map.toList (coreDataConstructors declaration)
            ]
    held owner = Set.toList (Set.fromList [name | (ConstructorRef holder _, fields) <- LazyMap.toList heads, holder == owner, Just (_, name) <- fields])
    components = stronglyConnComp [(owner, owner, held owner) | owner <- Map.keys (globalDataDeclarations env)]
    numbers = Map.fromList [(name, number) | (number, component) <- zip [0 ..] components, name <- foldr (:) [] component]
    roles = LazyMap.mapWithKey (map . fieldRole numbers) heads

-- | the role of a field in a constructor, from the datatype its declared type ends at.
fieldRole :: Map Identifier Int -> GlobalRef -> Maybe (Bool, Identifier) -> FieldRole
fieldRole numbers constructor field = case (constructor, field) of
    (ConstructorRef owner _, Just (False, name)) | Map.lookup name numbers == Map.lookup owner numbers -> Subtree
    (ConstructorRef owner _, Just (True, name)) | name == owner -> FunctionToSubtrees
    _ -> OtherField

{- | the types of the fields of a constructor, after the parameters of its datatype.
the parameters stay variables, so a field whose declared type is a parameter shows that variable.
-}
constructorFields :: GlobalEnv -> DataDecl -> Term -> [Term]
constructorFields env declaration = drop (coreDataParameterCount declaration) . domains
  where
    domains term = case weakHeadNormalize env term of
        Right (Pi _ domain codomain) -> domain : domains codomain
        _ -> []

{- | the datatype a field ends at, and whether it is behind a function.
every step reduces to the weak head form, as strict positivity does.
-}
fieldHead :: GlobalEnv -> Term -> Maybe (Bool, Identifier)
fieldHead env field = case weakHeadNormalize env field of
    Right (Pi _ _ codomain) -> (\(_, name) -> (True, name)) <$> fieldHead env codomain
    Right normalized | (Global (DataRef name), _) <- applicationSpine normalized -> Just (False, name)
    _ -> Nothing

{- | the calls a member makes to its clique.
a name in the declared type of the member, or in the type of a parameter, is a call without any
relation, and so is a call that is given no argument.
-}
memberCalls :: GlobalEnv -> DataSizes -> Map Identifier [Maybe Measure] -> Member -> [(Identifier, SizeMatrix)]
memberCalls env sizes arities caller =
    [(callee, SizeMatrix (length measures) Map.empty) | callee <- Set.toList typeCalls, Map.member callee arities]
        ++ callsIn (Reading sizes parameterCounts arities measures) initialScope (memberBody caller)
  where
    measures = memberMeasures caller
    typeCalls = Set.union (typeReferences env (memberName caller)) (foldMap definitionReferences (memberDomains caller))
    parameterCounts = Map.map coreDataParameterCount (globalDataDeclarations env)
    initialScope =
        Scope
            { scopeDepth = length measures
            , scopeKnowledge = Map.fromList [(level, Sized (Map.singleton level NotLarger)) | (level, Just _) <- zip [0 ..] measures]
            , scopeShapes = Map.empty
            , scopeBounded = Set.empty
            , scopeGuards = Map.empty
            }

-- | what stays the same while a body is read: the sizes of the datatypes, their parameter counts, the parameters of the clique, and those of the caller.
data Reading = Reading
    { readingSizes :: !DataSizes
    , readingParameterCounts :: !(Map Identifier Int)
    , readingClique :: !(Map Identifier [Maybe Measure])
    , readingCaller :: ![Maybe Measure]
    }

-- | the calls inside a term, in every one of its parts.
callsIn :: Reading -> Scope -> Term -> [(Identifier, SizeMatrix)]
callsIn reading scope term = case term of
    Application{} ->
        let (function, spine) = applicationSpine term
            arguments = map snd spine
            functionCalls = case function of
                Global _ -> callTo reading scope function arguments
                _ -> appliedCalls reading scope (map (knowledgeOf reading scope) arguments) function
         in functionCalls ++ concatMap (callsIn reading scope) arguments
    Case scrutinee motive alternatives -> matchCalls reading scope scrutinee motive alternatives []
    Lambda _ domain body -> callsIn reading scope domain ++ callsIn reading (bind Nothing scope) body
    Pi _ domain codomain -> callsIn reading scope domain ++ callsIn reading (bind Nothing scope) codomain
    Let annotation value body ->
        callsIn reading scope annotation ++ callsIn reading scope value ++ callsIn reading (bindValue reading value scope) body
    ByRun body -> callsIn reading scope body
    Global _ -> callTo reading scope term []
    Bound _ -> []
    Prop -> []
    Sort _ -> []
    Literal _ -> []
    PrimitiveType _ -> []
    PrimitiveOp _ -> []
    Identity -> []
    Reflexivity -> []
    J -> []
    Quotient _ -> []
    Axiom _ -> []
    Access _ -> []
    Void -> []
    Abort -> []

{- | the call made by applying a member of the clique, or nothing for any other function.
a relation counts only when both parameters have a size and the two sizes can be compared. an
argument that is missing gives no relation.
-}
callTo :: Reading -> Scope -> Term -> [Term] -> [(Identifier, SizeMatrix)]
callTo reading scope function arguments =
    [ (callee, SizeMatrix (length (readingCaller reading)) (Map.fromListWith min entries))
    | Global (DefinitionRef callee) <- [function]
    , Just parameters <- [Map.lookup callee (readingClique reading)]
    , let entries =
            [ ((origin, position), relation)
            | (position, Just target, argument) <- zip3 [0 ..] parameters arguments
            , Just (Sized relations) <- [knowledgeOf reading scope argument]
            , (origin, relation) <- Map.toList relations
            , (Just source : _) <- [drop origin (readingCaller reading)]
            , source == target
            ]
    ]

-- | the calls of a match that is applied to arguments, given what is known of each argument.
matchCalls :: Reading -> Scope -> Term -> Term -> [CaseAlt] -> [Maybe Knowledge] -> [(Identifier, SizeMatrix)]
matchCalls reading scope scrutinee motive alternatives applied =
    callsIn reading scope scrutinee ++ callsIn reading scope motive ++ concatMap branch alternatives
  where
    branch alternative = appliedCalls reading (alternativeScope reading scrutinee alternative scope) applied (alternativeBody alternative)

{- | the calls of a term that is applied to arguments, given what is known of each.
a lambda applied to an argument is its body with the argument put in for the variable, so the variable
keeps what is known of the argument. a match applied to arguments is the match whose alternatives are
applied to them.
-}
appliedCalls :: Reading -> Scope -> [Maybe Knowledge] -> Term -> [(Identifier, SizeMatrix)]
appliedCalls reading scope applied body = case (applied, body) of
    (known : rest, Lambda _ domain inner) -> callsIn reading scope domain ++ appliedCalls reading (bind known scope) rest inner
    (_, Case scrutinee motive alternatives) -> matchCalls reading scope scrutinee motive alternatives applied
    _ -> callsIn reading scope body

-- | the scope below one more binder, with what is known of its variable.
bind :: Maybe Knowledge -> Scope -> Scope
bind known scope =
    scope
        { scopeDepth = scopeDepth scope + 1
        , scopeKnowledge = foldr (Map.insert (scopeDepth scope)) (scopeKnowledge scope) known
        }

-- | the scope below a local definition, whose variable stands for the value.
bindValue :: Reading -> Term -> Scope -> Scope
bindValue reading value scope =
    (bind (knowledgeOf reading scope value) scope)
        { scopeBounded = if any (`Set.member` scopeBounded scope) source then Set.insert level (scopeBounded scope) else scopeBounded scope
        , scopeGuards = foldr (Map.insert level) (scopeGuards scope) (guardOf scope value)
        }
  where
    level = scopeDepth scope
    source = boundLevel scope value

{- | the scope of an alternative.
the fields of a constructor are bound with what the declaration says of them, and the constructor over
its recursive fields is remembered as the shape of the value that was matched. the outcome of an integer
comparison tells whether the integer is above a literal.
-}
alternativeScope :: Reading -> Term -> CaseAlt -> Scope -> Scope
alternativeScope reading scrutinee alternative scope = case alternative of
    ConstructorAlt constructor count _ ->
        let roles = fieldRoles (readingSizes reading) constructor count
            recursive = [level | (level, role) <- zip [scopeDepth scope ..] roles, role /= OtherField]
            bound = foldl (\current role -> bind (matched >>= fieldKnowledge role) current) scope roles
         in bound
                { scopeShapes = Map.union (matchedShapes (shapeOf reading scope scrutinee) constructor recursive) (scopeShapes scope)
                , scopeBounded = Set.union (Set.fromList [level | Just (level, outcome) <- [guardOf scope scrutinee], constructor == ConstructorRef (Identifier "Bool") outcome]) (scopeBounded scope)
                }
    _ -> scope
  where
    matched = boundLevel scope scrutinee >>= \level -> Map.lookup level (scopeKnowledge scope)

-- | the roles of the fields an alternative binds. when the count is not that of the declaration, no field has one.
fieldRoles :: DataSizes -> GlobalRef -> Int -> [FieldRole]
fieldRoles sizes constructor count = case Map.lookup constructor (constructorRoles sizes) of
    Just roles | length roles == count -> roles
    _ -> replicate count OtherField

-- | what is known of a field, from its role and from what is known of the value that holds it.
fieldKnowledge :: FieldRole -> Knowledge -> Maybe Knowledge
fieldKnowledge role matched = case (role, matched) of
    (Subtree, Sized relations) -> Just (Sized (allSmaller relations))
    (FunctionToSubtrees, Sized relations) -> Just (SmallerResults (Map.keysSet relations))
    _ -> Nothing

-- | the relations of something that is smaller than what has the given ones.
allSmaller :: Map Int SizeRelation -> Map Int SizeRelation
allSmaller = Map.map (const StrictlySmaller)

{- | the shapes that a match adds, from the shape of the matched value, the constructor and the levels of its recursive fields.
a variable of which nothing was known is built from these fields. when the same constructor was already seen in
the value, the new fields are the old ones.
-}
matchedShapes :: Maybe Shape -> GlobalRef -> [Int] -> Map Int Shape
matchedShapes matched constructor recursive = case matched of
    Just (Unmatched level) -> Map.singleton level (Built constructor (map Unmatched recursive))
    Just (Built known parts) | known == constructor && length parts == length recursive -> Map.fromList (zip recursive parts)
    _ -> Map.empty

{- | the shape of a term that consists of variables and constructors, or nothing for any other term.
a constructor counts only with all of its fields, and only its recursive fields are read.
-}
shapeOf :: Reading -> Scope -> Term -> Maybe Shape
shapeOf reading scope term = case applicationSpine term of
    (Bound _, []) -> variableShape scope <$> boundLevel scope term
    (Global constructor@(ConstructorRef owner _), arguments)
        | Just parameterCount <- Map.lookup owner (readingParameterCounts reading)
        , Just roles <- Map.lookup constructor (constructorRoles (readingSizes reading))
        , length arguments == parameterCount + length roles ->
            Built constructor <$> traverse (shapeOf reading scope) [field | (role, (_, field)) <- zip roles (drop parameterCount arguments), role /= OtherField]
    _ -> Nothing

-- | the shape of a variable with everything that the matches show of its parts.
variableShape :: Scope -> Int -> Shape
variableShape scope = expand . Unmatched
  where
    expand shape = case shape of
        Unmatched level -> maybe shape expand (Map.lookup level (scopeShapes scope))
        Built constructor parts -> Built constructor (map expand parts)

{- | what is known of the size of a term.
a variable keeps what its binder gave it, a function field applied to arguments returns a subtree, an
integer above a literal gets smaller by a positive literal, and a constructor over its fields has the size
of every variable with the same shape.
-}
knowledgeOf :: Reading -> Scope -> Term -> Maybe Knowledge
knowledgeOf reading scope term = case term of
    Bound _ -> known term
    Application Explicit (Application Explicit (PrimitiveOp IntSub) minuend) (Literal (LitInt decrement))
        | decrement >= 1
        , any (`Set.member` scopeBounded scope) (boundLevel scope minuend)
        , Just (Sized relations) <- known minuend ->
            Just (Sized (allSmaller relations))
    _ -> case applicationSpine term of
        (function@(Bound _), _ : _) | Just (SmallerResults origins) <- known function -> Just (Sized (Map.fromSet (const StrictlySmaller) origins))
        (Global (ConstructorRef _ _), _) | Just shape <- shapeOf reading scope term, relations@(_ : _) <- relationsOf shape -> Just (Sized (Map.unionsWith min relations))
        _ -> Nothing
  where
    relationsOf shape = [relations | (level, Sized relations) <- Map.toList (scopeKnowledge scope), variableShape scope level == shape]
    known variable = boundLevel scope variable >>= \level -> Map.lookup level (scopeKnowledge scope)

-- | the level of a term that is a variable.
boundLevel :: Scope -> Term -> Maybe Int
boundLevel scope term = case term of
    Bound index | index < scopeDepth scope -> Just (scopeDepth scope - 1 - index)
    _ -> Nothing

-- | the variable that a comparison with a literal, or a name for one, bounds from below, and the outcome that says so.
guardOf :: Scope -> Term -> Maybe (Int, Identifier)
guardOf scope term = case term of
    Application Explicit (Application Explicit (PrimitiveOp comparison) variable) (Literal (LitInt _)) ->
        bounded variable (lookup comparison [(IntLe, "False"), (IntLt, "False"), (IntGt, "True"), (IntGe, "True")])
    Application Explicit (Application Explicit (PrimitiveOp comparison) (Literal (LitInt _))) variable ->
        bounded variable (lookup comparison [(IntGe, "False"), (IntGt, "False"), (IntLt, "True"), (IntLe, "True")])
    _ -> boundLevel scope term >>= \level -> Map.lookup level (scopeGuards scope)
  where
    bounded variable outcome = (,) <$> boundLevel scope variable <*> (Identifier <$> outcome)

{- | the definitions that may call themselves for ever, by the size-change principle.
the calls are closed under composition, and a definition is listed when one of its loops repeats
itself without making a parameter smaller.
-}
loopsWithoutDecrease :: [(Identifier, Identifier, SizeMatrix)] -> Set Identifier
loopsWithoutDecrease calls =
    Set.fromList
        [ caller
        | (caller, callee, matrix) <- Set.toList (closeCalls (Set.fromList calls))
        , caller == callee
        , compose matrix matrix == matrix
        , not (decreases matrix)
        ]

-- | whether some parameter gets smaller each time a loop is taken.
decreases :: SizeMatrix -> Bool
decreases (SizeMatrix parameters entries) = or [Map.lookup (position, position) entries == Just StrictlySmaller | position <- [0 .. parameters - 1]]

-- | the relations of two calls made one after the other. the stronger of two relations is kept.
compose :: SizeMatrix -> SizeMatrix -> SizeMatrix
compose (SizeMatrix parameters first) (SizeMatrix _ second) =
    SizeMatrix parameters . Map.fromListWith min $
        [ ((origin, position), min left right)
        | ((origin, middle), left) <- Map.toList first
        , ((start, position), right) <- Map.toList second
        , middle == start
        ]

-- | every call that the given ones allow, in any number of steps.
closeCalls :: Set (Identifier, Identifier, SizeMatrix) -> Set (Identifier, Identifier, SizeMatrix)
closeCalls current
    | Set.size next == Set.size current = current
    | otherwise = closeCalls next
  where
    calls = Set.toList current
    next =
        Set.union current . Set.fromList $
            [ (caller, callee, compose first second)
            | (caller, middle, first) <- calls
            , (start, callee, second) <- calls
            , middle == start
            ]
