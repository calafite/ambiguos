{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-23

module InjectivityTests (testInjectivity) where

import Control.Monad (unless)
import Core.Gate (verifyCoreContext)
import Data.Text (Text)
import qualified Data.Text as Text
import Parser (parseProgram)
import Support (orFail)
import System.Exit (exitFailure)
import TypeChecker (Context, checkStatements, renderTypeDiagnostic)

-- | the declarations the probes build on: a data type former over proposition families, a
-- parameterised type former, two families indexed by types, a data value that holds a type,
-- a definition that stands for a data type and the empty proposition.
preamble :: Text
preamble =
    Text.unlines
        [ "data Falsity :: Prop where {}"
        , ""
        , "data I :: (Type -> Prop) -> Type where {}"
        , ""
        , "data W (a :: Type -> Prop) :: Type where"
        , "    MkW :: W a"
        , ""
        , "data Fam :: Type -> Type 1 where"
        , "    MkFam :: (a :: Type) -> Fam (List a)"
        , ""
        , "data FamNat :: Type -> Type 1 where"
        , "    MkFamNat :: FamNat (List Nat)"
        , ""
        , "data Both :: Type 1 where"
        , "    MkBoth :: Type -> Nat -> Both"
        , ""
        , "data Two :: Type where"
        , "    MkTwo :: Nat -> Nat -> Two"
        , ""
        , "data Hidden :: Type 1 where"
        , "    MkHidden :: (a :: Type) -> (b :: Type) -> Id Type (List a) (List b) -> Hidden"
        , ""
        , "viaAlias :: (Type -> Prop) -> Type"
        , "viaAlias a = I a"
        , ""
        ]

-- | the closed program that derives the empty type from the injectivity of a type former.
hurParadox :: Text
hurParadox =
    Text.unlines
        [ "inj :: (a :: Type -> Prop) -> (b :: Type -> Prop) -> Id Type (I a) (I b) -> (x :: Type) -> a x -> b x"
        , "inj a b h x p = case h of"
        , "    Refl -> p"
        , ""
        , "sym :: (s :: Type) -> (t :: Type) -> Id Type s t -> Id Type t s"
        , "sym s t h = case h of"
        , "    Refl -> Refl Type s"
        , ""
        , "data P (x :: Type) :: Prop where"
        , "    MkP :: (a :: Type -> Prop) -> Id Type (I a) x -> (a x -> Falsity) -> P x"
        , ""
        , "notP :: P (I P) -> Falsity"
        , "notP h = case h of"
        , "    MkP a eq na -> na (inj P a (sym (I a) (I P) eq) (I P) h)"
        , ""
        , "yesP :: P (I P)"
        , "yesP = MkP P (Refl Type (I P)) notP"
        , ""
        , "bad :: Void"
        , "bad = case notP yesP of {}"
        ]

-- | programs that must check in the elaborator and in the core.
acceptedProbes :: [(String, Text)]
acceptedProbes =
    [ ("a match on equal types refines nothing", Text.unlines ["sameType :: (a :: Type -> Prop) -> Id Type (I a) (I a) -> Nat", "sameType a h = case h of { Refl -> Zero }"])
    , ("a match on types equal after unfolding a definition", Text.unlines ["viaUnfold :: (a :: Type -> Prop) -> Id Type (viaAlias a) (I a) -> Nat", "viaUnfold a h = case h of { Refl -> Zero }"])
    , ("a match on a family at the type its constructor names", Text.unlines ["famSame :: FamNat (List Nat) -> Nat", "famSame MkFamNat = Zero"])
    , ("a type argument is inferred from a list of numbers", Text.unlines ["inferred :: Maybe (List Nat)", "inferred = Just []"])
    , ("an instance is found for a list of numbers", Text.unlines ["sameList :: Bool", "sameList = [Zero] == [Zero]"])
    ]

-- | programs that only the elaborator is asked about, because the core has no injection
-- for the constructors of data in a match on identity.
elaboratorOnlyProbes :: [(String, Text)]
elaboratorOnlyProbes =
    [ ("data constructors stay injective in a match on identity", Text.unlines ["sameNumber :: (m :: Nat) -> (n :: Nat) -> Id Nat (Succ m) (Succ n) -> Id Nat m n", "sameNumber m n h = case h of { Refl -> Refl Nat m }"])
    , ("two constructor arguments stay injective in a match on identity", Text.unlines ["samePair :: (m :: Nat) -> (n :: Nat) -> Id Two (MkTwo m Zero) (MkTwo n Zero) -> Id Nat m n", "samePair m n h = case h of { Refl -> Refl Nat m }"])
    ]

-- | programs the elaborator must refuse with the dependent elimination diagnostic.
rejectedProbes :: [(String, Text)]
rejectedProbes =
    [ ("a data type former is not injective in a case", Text.unlines ["injectData :: (a :: Type -> Prop) -> (b :: Type -> Prop) -> Id Type (I a) (I b) -> (x :: Type) -> a x -> b x", "injectData a b h x p = case h of { Refl -> p }"])
    , ("a data type former is not injective in a clause", Text.unlines ["injectClause :: (a :: Type -> Prop) -> (b :: Type -> Prop) -> Id Type (I a) (I b) -> (x :: Type) -> a x -> b x", "injectClause a b Refl x p = p"])
    , ("a data type former is not injective under a lambda", Text.unlines ["injectLambda :: (a :: Type -> Prop) -> (b :: Type -> Prop) -> Id Type (I a) (I b) -> (x :: Type) -> a x -> b x", "injectLambda a b = \\h x p -> case h of { Refl -> p }"])
    , ("a data type former is not injective in a where function", Text.unlines ["injectWhere :: (a :: Type -> Prop) -> (b :: Type -> Prop) -> Id Type (I a) (I b) -> (x :: Type) -> a x -> b x", "injectWhere a b h x p = go h", "  where", "    go :: Id Type (I a) (I b) -> b x", "    go q = case q of { Refl -> p }"])
    , ("a definition that stands for a data type is not injective", Text.unlines ["injectAlias :: (a :: Type -> Prop) -> (b :: Type -> Prop) -> Id Type (viaAlias a) (viaAlias b) -> (x :: Type) -> a x -> b x", "injectAlias a b h x p = case h of { Refl -> p }"])
    , ("a parameterised data type is not injective", Text.unlines ["injectParameter :: (a :: Type -> Prop) -> (b :: Type -> Prop) -> Id Type (W a) (W b) -> (x :: Type) -> a x -> b x", "injectParameter a b h x p = case h of { Refl -> p }"])
    , ("a list type is not injective", Text.unlines ["injectList :: (a :: Type) -> (b :: Type) -> Id Type (List a) (List b) -> a -> b", "injectList a b h x = case h of { Refl -> x }"])
    , ("a partly applied type former is not injective", Text.unlines ["injectPartial :: (a :: Type) -> (b :: Type) -> Id (Type -> Type) (Either a) (Either b) -> a -> b", "injectPartial a b h x = case h of { Refl -> x }"])
    , ("a function type is not injective in its domain", Text.unlines ["injectDomain :: (a :: Type) -> (b :: Type) -> (c :: Type) -> (d :: Type) -> Id Type (a -> b) (c -> d) -> a -> c", "injectDomain a b c d h x = case h of { Refl -> x }"])
    , ("a function type is not injective in its result", Text.unlines ["injectResult :: (a :: Type) -> (b :: Type) -> (c :: Type) -> (d :: Type) -> Id Type (a -> b) (c -> d) -> b -> d", "injectResult a b c d h x = case h of { Refl -> x }"])
    , ("a dependent function type is not injective", Text.unlines ["injectDependent :: (a :: Type) -> (c :: Type) -> Id Type ((x :: a) -> Nat) ((y :: c) -> Nat) -> a -> c", "injectDependent a c h x = case h of { Refl -> x }"])
    , ("an application of a variable is not injective", Text.unlines ["injectApplication :: (f :: Type -> Type) -> (g :: Type -> Type) -> (a :: Type) -> (b :: Type) -> Id Type (f a) (g b) -> a -> b", "injectApplication f g a b h x = case h of { Refl -> x }"])
    , ("a type inside a data value is not injective", Text.unlines ["injectHeld :: (a :: Type) -> (b :: Type) -> Id Both (MkBoth (List a) Zero) (MkBoth (List b) Zero) -> a -> b", "injectHeld a b h x = case h of { Refl -> x }"])
    , ("a nested reflexivity pattern is not injective", Text.unlines ["injectNested :: Hidden -> Nat", "injectNested h = case h of { MkHidden a b Refl -> Zero; MkHidden a b other -> Succ Zero }"])
    , ("a reflexivity pattern guard is not injective", Text.unlines ["injectGuard :: (a :: Type) -> (b :: Type) -> Id Type (List a) (List b) -> a -> Nat", "injectGuard a b h x | Refl <- h = Zero", "injectGuard a b h x = Succ Zero"])
    , ("a family indexed by a type is not matched at a variable type", Text.unlines ["famVariable :: (b :: Type) -> Fam (List b) -> Nat", "famVariable b (MkFam a) = Zero"])
    , ("a family indexed by a type is not matched at another type", Text.unlines ["famOther :: Fam (List Nat) -> Nat", "famOther (MkFam a) = Zero"])
    , ("a case on a family indexed by a type is not injective", Text.unlines ["famCase :: (b :: Type) -> Fam (List b) -> Nat", "famCase b f = case f of { MkFam a -> Zero }"])
    ]

-- | the closed paradox, which must be refused by the elaborator at the step that uses injectivity.
paradoxProbe :: (String, Text)
paradoxProbe = ("the closed paradox is refused at the injectivity step", hurParadox)

-- | programs whose empty match must stay refused because nothing rules the match out.
nonExhaustiveProbes :: [(String, Text)]
nonExhaustiveProbes =
    [ ("an identity between data type formers is not an empty match", Text.unlines ["noInjection :: (a :: Type -> Prop) -> (b :: Type -> Prop) -> Id Type (I a) (I b) -> Void", "noInjection a b h = case h of {}"])
    , ("an identity between function types is not an empty match", Text.unlines ["noFunction :: (a :: Type) -> (b :: Type) -> Id Type (a -> Nat) (b -> Bool) -> Void", "noFunction a b h = case h of {}"])
    ]

-- | the text a refusal of an unsolvable equation between types must contain.
refusalText :: Text
refusalText = "Dependent elimination failed"

-- | run every probe against a context that already has the prelude.
testInjectivity :: Context -> IO ()
testInjectivity preludeContext = do
    statements <- orFail "injectivity preamble parse" (parseProgram preamble)
    (base, _, _) <- orFail "injectivity preamble" (checkStatements preludeContext statements)
    let failures =
            concatMap (acceptedFailures base) acceptedProbes
                ++ concatMap (elaboratedFailures base) elaboratorOnlyProbes
                ++ concatMap (rejectedFailures base [refusalText]) rejectedProbes
                ++ concatMap (rejectedFailures base [refusalText, "definition 'inj'"]) [paradoxProbe]
                ++ concatMap (rejectedFailures base ["Non-exhaustive"]) nonExhaustiveProbes
    unless (null failures) $ do
        mapM_ (putStrLn . ("FAIL: " ++)) failures
        exitFailure

-- | report why a probe that must check is refused by the elaborator or by the core.
acceptedFailures :: Context -> (String, Text) -> [String]
acceptedFailures base (label, source) = case parseProgram source of
    Left err -> [label ++ ": parse error: " ++ show err]
    Right statements -> case checkStatements base statements of
        Left diagnostic -> [label ++ ": the elaborator refused: " ++ Text.unpack (renderTypeDiagnostic Nothing Nothing diagnostic)]
        Right (updated, _, _) -> [label ++ ": the core refused: " ++ show err | Left err <- [verifyCoreContext updated]]

-- | report why a probe that only the elaborator is asked about is refused.
elaboratedFailures :: Context -> (String, Text) -> [String]
elaboratedFailures base (label, source) = case parseProgram source of
    Left err -> [label ++ ": parse error: " ++ show err]
    Right statements -> [label ++ ": the elaborator refused: " ++ Text.unpack (renderTypeDiagnostic Nothing Nothing diagnostic) | Left diagnostic <- [checkStatements base statements]]

-- | report why a probe that must be refused is accepted or refused without every expected text.
rejectedFailures :: Context -> [Text] -> (String, Text) -> [String]
rejectedFailures base expected (label, source) = case parseProgram source of
    Left err -> [label ++ ": parse error: " ++ show err]
    Right statements -> case checkStatements base statements of
        Right _ -> [label ++ ": the elaborator accepted the program"]
        Left diagnostic ->
            let rendered = renderTypeDiagnostic Nothing Nothing diagnostic
             in [label ++ ": the diagnostic does not mention " ++ Text.unpack needle ++ ": " ++ Text.unpack rendered | needle <- expected, not (needle `Text.isInfixOf` rendered)]
