{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-25
module CoreLevelTests (testCoreLevels) where

import AST (Identifier (..))
import Core.Level (Level (..), LevelError (..), instantiateLevel, levelAtMost, levelAtMostChecked, levelEquivalent, levelEquivalentChecked, levelIsZero, levelNeverZero, levelParameters)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import Support (assert)
import Text.ParserCombinators.ReadP (ReadP, char, eof, readP_to_S, skipSpaces, (<++))

-- | exercise fixed laws, simultaneous substitution, and deterministic semantic comparisons.
testCoreLevels :: IO ()
testCoreLevels = do
    testFixed
    testSubstitution
    testRegions
    testRandom
    testCorpus

-- | check fixed boundary cases for each level constructor.
testFixed :: IO ()
testFixed = do
    let zero = LevelZero
        one = LevelSucc zero
        u = LevelParameter (Identifier "u")
        v = LevelParameter (Identifier "v")
    assert (levelEquivalent (LevelMax zero one) one) "maximum with zero is equivalent"
    assert (not (levelEquivalent (LevelIMax one u) (LevelMax one u))) "imax can vanish"
    assert (not (levelEquivalent u (LevelSucc u))) "successor differs"
    assert (levelEquivalent (LevelIMax u one) (LevelMax u one)) "positive imax is maximum"
    assert (levelEquivalent (LevelIMax u (LevelIMax v u)) (LevelIMax v u)) "nested imax law"
    assert (levelEquivalent (LevelMax u (LevelIMax v u)) (LevelIMax (LevelMax u v) u)) "guarded maximum law"
    assert (levelEquivalent (LevelIMax u (LevelMax v one)) (LevelMax (LevelIMax u v) (LevelIMax u one))) "imax distributes"
    assert (levelIsZero zero && not (levelIsZero one) && not (levelIsZero u)) "zero leaves"
    assert (levelIsZero (LevelMax zero zero) && not (levelIsZero (LevelMax zero u))) "zero maximum"
    assert (levelIsZero (LevelIMax one zero) && not (levelIsZero (LevelIMax zero u))) "zero imax"
    assert (not (levelNeverZero zero) && levelNeverZero one && not (levelNeverZero u)) "positive leaves"
    assert (levelNeverZero (LevelMax zero one) && not (levelNeverZero (LevelMax zero u))) "positive maximum"
    assert (not (levelNeverZero (LevelIMax one zero)) && levelNeverZero (LevelIMax zero one)) "positive imax"
    assert (levelAtMost u (LevelMax u v) && not (levelAtMost (LevelSucc u) u)) "order offsets"
    assert (not (levelAtMost (LevelSucc (LevelSucc u)) (LevelMax (LevelSucc u) (LevelSucc one)))) "offsets grow unbounded"
    assert (levelAtMost one (LevelMax u one) && not (levelAtMost one u)) "order constants"
    assert (not (levelAtMost (LevelIMax (LevelSucc one) u) (LevelIMax zero u))) "positive guard starts at one"
    let w = LevelParameter (Identifier "w")
        nestedLeft = LevelSucc (LevelIMax (LevelMax (LevelIMax u w) (LevelMax w zero)) u)
        nestedRight = LevelSucc (LevelIMax (LevelIMax zero (LevelIMax w v)) (LevelIMax (LevelSucc u) u))
    assert (not (levelAtMost nestedLeft nestedRight)) "nested left guards are collected"

-- | check simultaneous replacement and preservation of semantic equality.
testSubstitution :: IO ()
testSubstitution = do
    let u = Identifier "u"
        v = Identifier "v"
        left = LevelMax (LevelParameter u) (LevelParameter v)
        right = LevelMax (LevelParameter v) (LevelParameter u)
        assignment = Map.fromList [(u, LevelParameter v), (v, LevelSucc (LevelParameter u))]
    assert (instantiateLevel assignment (LevelParameter u) == LevelParameter v) "simultaneous substitution"
    assert (levelEquivalent (instantiateLevel assignment left) (instantiateLevel assignment right)) "substitution preserves equivalence"
    assert (levelParameters left == Set.fromList [u, v]) "parameter collection"

-- | reject expensive comparisons without reporting a false positive.
testRegions :: IO ()
testRegions = do
    let guarded count = LevelIMax LevelZero (foldr LevelMax LevelZero [LevelParameter (Identifier ("guard" <> fromStringNumber number)) | number <- [1 .. count]])
        twelve = guarded 12
        thirteen = guarded 13
    assert (levelAtMost twelve (LevelMax twelve LevelZero)) "twelve guards accepted"
    assert (not (levelAtMost thirteen (LevelMax thirteen LevelZero))) "thirteen guards refused"
    assert (not (levelEquivalent thirteen (LevelMax thirteen LevelZero))) "thirteen guards refuse equality"
    assert (levelAtMostChecked twelve (LevelMax twelve LevelZero) == Right True) "checked order accepts twelve guards"
    assert (levelAtMostChecked thirteen (LevelMax thirteen LevelZero) == Left LevelDecisionLimit) "checked order reports thirteen guards"
    assert (levelAtMostChecked LevelZero thirteen == Left LevelDecisionLimit) "checked order reports right guards"
    assert (levelEquivalentChecked thirteen (LevelMax thirteen LevelZero) == Left LevelDecisionLimit) "checked equality reports limit"
    assert (levelEquivalentChecked thirteen thirteen == Right True) "checked identical levels need no search"

-- | convert a natural number to text for a deterministic identifier.
fromStringNumber :: Int -> Text.Text
fromStringNumber = Text.pack . show

-- | compare both decisions with exhaustive evaluation over a fixed finite grid.
testRandom :: IO ()
testRandom = do
    let samples = take 2000 (pairs 1741)
        same (left, right) = all (\assignment -> evaluate assignment left == evaluate assignment right) assignments
        ordered (left, right) = all (\assignment -> evaluate assignment left <= evaluate assignment right) assignments
    assert (length (filter same samples) >= 100) "random equality class has at least 100"
    assert (length (filter ordered samples) >= 100) "random order class has at least 100"
    mapM_ checkPair samples
  where
    -- | compare one generated pair and its substituted commutative maximum.
    checkPair (left, right) = do
        let values = [(evaluate assignment left, evaluate assignment right) | assignment <- assignments]
            substitution = Map.fromList [(Identifier "u", right), (Identifier "v", left)]
            first = instantiateLevel substitution (LevelMax left right)
            second = instantiateLevel substitution (LevelMax right left)
        assert (levelEquivalent first second) "random substitution preserves equivalence"
        assert (levelEquivalent left right == all (uncurry (==)) values) "random equality agrees with grid"
        assert (levelAtMost left right == all (uncurry (<=)) values) "random order agrees with grid"
        assert (levelIsZero left == all ((== 0) . fst) values) "random zero agrees with grid"
        assert (levelNeverZero left == all ((> 0) . fst) values) "random positive agrees with grid"

-- | enumerate the fixed assignments used by the semantic oracle.
assignments :: [Map.Map Identifier Integer]
assignments = [Map.fromList (zip names values) | first <- grid, second <- grid, third <- grid, let values = [first, second, third]]
  where
    names = map Identifier ["u", "v", "w"]
    grid = [0, 1, 2, 3, 5, 9]

-- | evaluate independently of the symbolic decision procedure.
evaluate :: Map.Map Identifier Integer -> Level -> Integer
evaluate assignment level = case level of
    LevelZero -> 0
    LevelSucc inner -> 1 + evaluate assignment inner
    LevelMax left right -> max (evaluate assignment left) (evaluate assignment right)
    LevelIMax left right -> let result = evaluate assignment right in if result == 0 then 0 else max (evaluate assignment left) result
    LevelParameter name -> Map.findWithDefault 0 name assignment

-- | generate deterministic level pairs without a random package.
pairs :: Integer -> [(Level, Level)]
pairs seed = let (left, next) = generate 4 seed; (right, rest) = generate 4 next in (left, right) : pairs rest

-- | produce a bounded random syntax tree and the next generator state.
generate :: Int -> Integer -> (Level, Integer)
generate depth seed
    | depth == 0 = (leaves !! fromInteger ((next `div` 65536) `mod` 4), next)
    | otherwise = case (next `div` 65536) `mod` 5 of
        0 -> (LevelZero, next)
        1 -> (leaves !! fromInteger ((afterLeft `div` 65536) `mod` 4), afterLeft)
        2 -> (LevelSucc left, afterLeft)
        3 -> (LevelMax left right, afterRight)
        _ -> (LevelIMax left right, afterRight)
  where
    next = advance seed
    (left, afterLeft) = generate (depth - 1) next
    (right, afterRight) = generate (depth - 1) afterLeft
    leaves = LevelZero : map (LevelParameter . Identifier) ["u", "v", "w"]

-- | check all saved Lean kernel and library acceptances against our decisions.
testCorpus :: IO ()
testCorpus = do
    rows <- Text.lines <$> TextIO.readFile "test/fixtures/core-level-pairs.tsv"
    assert (length rows == 6000) "corpus has 6000 pairs"
    mapM_ checkRow (zip [1 :: Int ..] rows)
  where
    -- | check one row and identify any discrepancy by row number.
    checkRow (number, row) = case Text.splitOn "\t" row of
        [leftText, rightText, kernelEqual, kernelField, libraryEqual, _, _, _] -> do
            left <- parseLevel leftText
            right <- parseLevel rightText
            let label = "corpus row " ++ show number
            assert (kernelEqual /= "true" || levelEquivalent left right) (label ++ " kernel equality")
            assert (libraryEqual /= "true" || levelEquivalent left right) (label ++ " library equality")
            assert (kernelField /= "true" || levelIsZero left || levelAtMost right left) (label ++ " field check")
        _ -> fail ("malformed corpus row " ++ show number)

-- | parse one complete corpus expression or fail on malformed data.
parseLevel :: Text.Text -> IO Level
parseLevel text = case [level | (level, "") <- readP_to_S (levelParser <* eof) (Text.unpack text)] of
    [level] -> pure level
    _ -> fail ("invalid corpus level: " ++ Text.unpack text)

-- | parse the small prefix notation used by the saved corpus.
levelParser :: ReadP Level
levelParser = atomic <++ compound
  where
    -- | parse a zero or one of the three named parameters.
    atomic = (LevelZero <$ char '0') <++ (LevelParameter . Identifier . Text.singleton <$> (char 'u' <++ char 'v' <++ char 'w'))
    -- | parse a parenthesized successor, maximum, or imax.
    compound = do
        _ <- char '('
        operator <- char 'S' <++ char 'M' <++ char 'I'
        skipSpaces
        left <- levelParser
        case operator of
            'S' -> char ')' >> pure (LevelSucc left)
            'M' -> binary LevelMax left
            _ -> binary LevelIMax left
    -- | parse the remaining operand and close the expression.
    binary constructor left = do
        skipSpaces
        right <- levelParser
        _ <- char ')'
        pure (constructor left right)

-- | advance a reproducible pseudorandom state.
advance :: Integer -> Integer
advance seed = (1664525 * seed + 1013904223) `mod` 4294967296
