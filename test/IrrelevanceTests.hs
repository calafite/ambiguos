{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-23
-- modified: 2026-12-23
module IrrelevanceTests (testIrrelevance) where

import Data.Text (Text)
import qualified Data.Text as Text
import Parser (parseProgram)
import Support (assert, orFail)
import TypeChecker (Context, checkStatements, renderTypeDiagnostic)

-- | the declarations every probe below builds on: a two constructor proposition,
-- families over it, a data family, a record with a proof field and a second proposition.
preamble :: Text
preamble =
    Text.unlines
        [ "data Choice :: Prop where"
        , "    LeftChoice :: Choice"
        , "    RightChoice :: Choice"
        , ""
        , "data Other :: Prop where"
        , "    OnlyOther :: Other"
        , ""
        , "data Wrap :: Choice -> Type where"
        , "    MkWrap :: Wrap LeftChoice"
        , ""
        , "data Idx :: Nat -> Type where"
        , "    MkIdx :: Idx Zero"
        , ""
        , "data Sig :: Type where"
        , "    MkSig :: Nat -> Choice -> Sig"
        , ""
        , "data Tag :: Prop -> Type where"
        , "    MkTag :: Tag Choice"
        , ""
        , "data Fam :: Choice -> Type where"
        , "    FamLeft :: Fam LeftChoice"
        , "    FamRight :: Fam RightChoice"
        , ""
        , "data Nest :: Prop where"
        , "    Base :: Nest"
        , "    Wrapped :: Nest -> Nest"
        , ""
        , "data Twice :: Nest -> Nest -> Type where"
        , "    MkTwice :: (n :: Nest) -> Twice n (Wrapped n)"
        , ""
        ]

-- | attempts to derive an empty type from interchangeable proofs, each rejected by the
-- elaborator with the text its diagnostic must contain.
attackProbes :: [(String, Text, Text)]
attackProbes =
    [ ("an empty match on a family that proofs now inhabit", "onlyLeft :: Wrap RightChoice -> Void\nonlyLeft w = case w of {}\n", "Non-exhaustive")
    , ("an empty match returning an impossible identity", "onlyLeft :: Wrap RightChoice -> Id Bool True False\nonlyLeft w = case w of {}\n", "Non-exhaustive")
    , ("a two member family missing the member over the other proof", "gone :: Fam RightChoice -> Nat\ngone f = case f of\n    FamRight -> Zero\n", "Non-exhaustive")
    , ("an index that contains itself under a proof constructor", "noTwice :: (m :: Nest) -> Twice m m -> Void\nnoTwice m t = case t of {}\n", "Non-exhaustive")
    , ("a branch for a member over the other proof", "pick :: Wrap RightChoice -> Nat\npick w = case w of\n    MkWrap -> Zero\n", "Type mismatch")
    , ("a clause for a member over the other proof", "pickClause :: Wrap RightChoice -> Nat\npickClause MkWrap = Zero\n", "Type mismatch")
    ]

-- | run every probe against a context that already has the prelude.
testIrrelevance :: Context -> IO ()
testIrrelevance preludeContext = do
    base <- checkText "irrelevance preamble" preludeContext preamble
    mapM_ (assertAttackRejected base) attackProbes

-- | parse and check source text in a context, stopping the suite on any failure.
checkText :: String -> Context -> Text -> IO Context
checkText label context source = do
    statements <- orFail (label ++ " parse") (parseProgram source)
    (updated, _, _) <- orFail label (checkStatements context statements)
    pure updated

-- | assert that the elaborator itself rejects an attack, without relying on the core.
assertAttackRejected :: Context -> (String, Text, Text) -> IO ()
assertAttackRejected base (label, source, expected) = do
    statements <- orFail (label ++ " parse") (parseProgram source)
    case checkStatements base statements of
        Left diagnostic ->
            assert
                (expected `Text.isInfixOf` renderTypeDiagnostic Nothing Nothing diagnostic)
                (label ++ ": diagnostic does not mention " ++ Text.unpack expected ++ ": " ++ show diagnostic)
        Right _ -> assert False (label ++ ": the elaborator accepted the attack")
