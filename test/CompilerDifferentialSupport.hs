{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-08
-- modified: 2026-12-23

-- | Closed ground probes shared by the LIR/LCNF differential tests.
module CompilerDifferentialSupport
    ( probeSource
    , probeNames
    , toCValue
    ) where

import AST (Identifier (..))
import Compiler.LCNF (CtorTag (..))
import Compiler.LCNF.Eval (CValue (..))
import qualified Compiler.LIR as L
import qualified Compiler.LIR.Eval as E
import qualified Data.Text as Text

probeNames :: [Identifier]
probeNames = [Identifier (Text.pack ("probe" ++ show n)) | n <- [1 .. 26 :: Int]]

toCValue :: E.LValue -> Maybe CValue
toCValue value = case value of
    E.LValLit literal -> Just (CValLit literal)
    E.LValCon tag fields -> CValCon (CtorTag (L.conTagIndex tag) (L.conName tag) (L.conArity tag) False) <$> mapM toCValue fields
    E.LValArray elements -> CValArray <$> mapM toCValue elements
    E.LValErased -> Just CValErased
    E.LValClosure {} -> Nothing

probeSource :: Text.Text
probeSource =
    Text.unlines
        [ "diffNested :: Maybe (Maybe Int) -> Int"
        , "diffNested value = case value of"
        , "    Just (Just n) -> n + 1"
        , "    _ -> 0"
        , "diffGuard :: Int -> Int"
        , "diffGuard n = case n of"
        , "    x | x > 10 -> 1"
        , "      | x > 5 -> 2"
        , "    _ -> 3"
        , "diffWhere :: Maybe Int -> Int"
        , "diffWhere value = case value of"
        , "    Just n -> result"
        , "      where result = n * 2"
        , "    Nothing -> 0"
        , "probe1 :: Int"
        , "probe1 = 1 + 2 * 3"
        , "probe2 :: Int"
        , "probe2 = div 7 2"
        , "probe3 :: Int"
        , "probe3 = length [1, 2, 3]"
        , "probe4 :: [Int]"
        , "probe4 = map (\\x -> x + 1) [1, 2, 3]"
        , "probe5 :: Int"
        , "probe5 = foldr (\\x acc -> x + acc) 0 [1, 2, 3]"
        , "probe6 :: Int"
        , "probe6 = (\\f -> f (f 1)) (\\x -> x * 2)"
        , "probe7 :: Bool"
        , "probe7 = not True"
        , "probe8 :: Nat"
        , "probe8 = addition (Succ Zero) (Succ Zero)"
        , "probe9 :: [Int]"
        , "probe9 = reverse [1, 2, 3]"
        , "probe10 :: [Int]"
        , "probe10 = take 2 [1, 2, 3]"
        , "probe11 :: Int"
        , "probe11 = primIntFold 5 0 (\\i acc -> acc + i)"
        , "probe12 :: Int"
        , "probe12 = diffNested (Just (Just 4))"
        , "probe13 :: Int"
        , "probe13 = diffNested (Just Nothing)"
        , "probe14 :: Int"
        , "probe14 = diffGuard 11"
        , "probe15 :: Int"
        , "probe15 = diffGuard 7"
        , "probe16 :: Int"
        , "probe16 = diffGuard 1"
        , "probe17 :: Int"
        , "probe17 = diffWhere (Just 5)"
        , "probe18 :: Int"
        , "probe18 = diffWhere Nothing"
        , "probe19 :: String"
        , "probe19 = show 5"
        , "probe20 :: Ordering"
        , "probe20 = compare 1 2"
        , "probe21 :: (Int, Bool)"
        , "probe21 = (1, True)"
        , "probe22 :: Maybe Int"
        , "probe22 = fmap (\\x -> x + 1) (Just 2)"
        , "probe23 :: [Int]"
        , "probe23 = [1, 2] ++ [3]"
        , "probe24 :: String"
        , "probe24 = \"ab\" ++ \"cd\""
        , "data Lift (p :: Prop) = Lift p"
        , "probe25 :: Maybe (Lift (Id Nat Zero Zero))"
        , "probe25 = Just (Lift (Refl Nat Zero))"
        , "probe26 :: [Int]"
        , "probe26 = filter (\\x -> x > 1) [1, 2, 3]"
        ]
