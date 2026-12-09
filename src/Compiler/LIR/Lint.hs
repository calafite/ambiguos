-- | Structural invariants of 'Compiler.LIR': closed scope, registered and
-- saturated constructors, correctly classified and saturated primitives, and
-- flat, well-ordered case alternatives. Errors are collected, not short-circuited.
module Compiler.LIR.Lint
    ( LintError (..)
    , lintModule
    , primRuntimeArity
    ) where

import AST (Identifier, Literal (..), PrimOp (..))
import Compiler.LIR
    ( LAlt (..)
    , LConTag (..)
    , LDecl (..)
    , LExpr (..)
    , LModule (..)
    , LPrimOp (..)
    , LVar
    )
import Data.List (nub, (\\))
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set

-- | Each error names the declaration it occurs in.
data LintError
    = LintUnboundLocal !Identifier !LVar
    | LintUnboundGlobal !Identifier !Identifier
    | LintUnknownConstructor !Identifier !LConTag
    | LintConstructorTagMismatch !Identifier !LConTag !LConTag
    | LintConstructorArity !Identifier !LConTag !Int
    | LintInvalidPrimitive !Identifier !LPrimOp
    | LintInvalidDictionaryArity !Identifier !Int !Int
    | LintPrimitiveArity !Identifier !LPrimOp !Int !Int
    | LintDuplicateLetRecBinder !Identifier !LVar
    | LintDuplicateConstructorAlternative !Identifier !LConTag
    | LintDuplicateLiteralAlternative !Identifier !Literal
    | LintMultipleDefaults !Identifier
    | LintDefaultNotLast !Identifier
    | LintAlternativeBinderCount !Identifier !LConTag !Int
    deriving (Eq, Show)

effectfulOperations :: [PrimOp]
effectfulOperations = [IOPutStr, IOPutStrLn, IOGetLine, IOReadFile, IOWriteFile]

structuralOperations :: [PrimOp]
structuralOperations = [IntFold, IOPure, IOBind]

validClassification :: LPrimOp -> Bool
validClassification primitive = case primitive of
    LPrimPure operation -> operation `notElem` (effectfulOperations ++ structuralOperations)
    LPrimIO operation -> operation `elem` effectfulOperations

-- | Saturated runtime arity after erasure; 'Nothing' for operations that
-- erasure must lower structurally or that are misclassified.
primRuntimeArity :: LPrimOp -> Maybe Int
primRuntimeArity primitive = case primitive of
    LPrimPure operation
        | validClassification primitive -> Just (pureArity operation)
        | otherwise -> Nothing
    LPrimIO operation -> case operation of
        IOPutStr -> Just 2
        IOPutStrLn -> Just 2
        IOGetLine -> Just 1
        IOReadFile -> Just 2
        IOWriteFile -> Just 3
        _ -> Nothing
  where
    pureArity operation
        | operation == ArraySet = 3
        | operation `elem` unaryOperations = 1
        | otherwise = 2
    unaryOperations =
        [ ArrayLength, NatToInt, IntNeg, FloatNeg, CharToInt, IntToChar, StringLength
        , IntToFloat, FloatToInt, FloatTruncate, IntToString, FloatToString, CharToString
        , StringToList, ListToString, FloatSqrt, FloatSin, FloatCos, FloatExp, FloatLog
        ]

lintModule :: LModule -> Either [LintError] ()
lintModule lmodule = case concatMap lintDeclaration (Map.toAscList (lmoduleDeclarations lmodule)) of
    [] -> Right ()
    errors -> Left errors
  where
    lintDeclaration (name, declaration) =
        [ LintInvalidDictionaryArity name (ldeclDictArity declaration) leading
        | ldeclDictArity declaration < 0 || ldeclDictArity declaration > leading
        ]
            ++ lintExpression name Set.empty (ldeclBody declaration)
      where
        leading = leadingLambdas (ldeclBody declaration)
    leadingLambdas expression = case expression of
        LLam _ body -> 1 + leadingLambdas body
        _ -> 0 :: Int

    lintExpression :: Identifier -> Set LVar -> LExpr -> [LintError]
    lintExpression decl scope expression = case expression of
        LVarRef v
            | Set.member v scope -> []
            | otherwise -> [LintUnboundLocal decl v]
        LGlobal name
            | Map.member name (lmoduleDeclarations lmodule) || Map.member name (lmoduleConstructors lmodule) -> []
            | otherwise -> [LintUnboundGlobal decl name]
        LLit _ -> []
        LUnitErased -> []
        LUnreachable -> []
        LCon tag arguments ->
            checkTag decl tag
                ++ [LintConstructorArity decl tag (length arguments) | length arguments /= conArity tag]
                ++ concatMap go arguments
        LLam v body -> lintExpression decl (Set.insert v scope) body
        LApp function argument -> go function ++ go argument
        LPrim primitive arguments ->
            checkPrimitive decl primitive (length arguments) ++ concatMap go arguments
        LLet v value body -> go value ++ lintExpression decl (Set.insert v scope) body
        LLetRec bindings body ->
            let binders = map fst bindings
                inner = foldr Set.insert scope binders
             in [LintDuplicateLetRecBinder decl v | v <- nub (binders \\ nub binders)]
                    ++ concatMap (lintExpression decl inner . snd) bindings
                    ++ lintExpression decl inner body
        LCase scrutinee alternatives ->
            go scrutinee ++ checkAlternatives decl alternatives ++ concatMap (lintAlternative decl scope) alternatives
      where
        go = lintExpression decl scope

    lintAlternative decl scope alternative = case alternative of
        LAltCon tag binders body ->
            checkTag decl tag
                ++ [LintAlternativeBinderCount decl tag (length binders) | length binders /= conArity tag]
                ++ lintExpression decl (foldr Set.insert scope binders) body
        LAltLit _ body -> lintExpression decl scope body
        LAltDefault body -> lintExpression decl scope body

    checkTag decl tag = case Map.lookup (conName tag) (lmoduleConstructors lmodule) of
        Nothing -> [LintUnknownConstructor decl tag]
        Just registered
            | registered == tag -> []
            | otherwise -> [LintConstructorTagMismatch decl registered tag]

    checkPrimitive decl primitive actual
        | not (validClassification primitive) = [LintInvalidPrimitive decl primitive]
        | otherwise = case primRuntimeArity primitive of
            Just expected | expected /= actual -> [LintPrimitiveArity decl primitive expected actual]
            _ -> []

    checkAlternatives decl alternatives =
        duplicateConstructors decl alternatives
            ++ duplicateLiterals decl alternatives
            ++ defaultErrors decl alternatives

    duplicateConstructors decl alternatives =
        let tags = [tag | LAltCon tag _ _ <- alternatives]
         in [LintDuplicateConstructorAlternative decl tag | tag <- nub (tags \\ nub tags)]
    duplicateLiterals decl alternatives =
        let literals = [literal | LAltLit literal _ <- alternatives]
         in [LintDuplicateLiteralAlternative decl literal | literal <- overlappingLiterals literals]
    defaultErrors decl alternatives =
        let defaults = [() | LAltDefault _ <- alternatives]
            lastIsDefault = case reverse alternatives of
                LAltDefault _ : _ -> True
                _ -> False
         in [LintMultipleDefaults decl | length defaults > 1]
                ++ [LintDefaultNotLast decl | not (null defaults), not lastIsDefault]

-- | Whether two literal patterns can match the same value. IEEE equality is
-- what the runtime uses: +0 and -0 overlap and a NaN overlaps nothing.
literalOverlaps :: Literal -> Literal -> Bool
literalOverlaps (LitFloat a) (LitFloat b) = not (isNaN a || isNaN b) && a == b
literalOverlaps a b = a == b

-- | Every literal that overlaps an earlier one, once per later occurrence.
overlappingLiterals :: [Literal] -> [Literal]
overlappingLiterals literals = [literal | (index, literal) <- zip [0 :: Int ..] literals, any (literalOverlaps literal) (take index literals)]
