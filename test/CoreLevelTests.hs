{-# LANGUAGE OverloadedStrings #-}

-- author: Walter Linhares
-- created: 2026-12-25
-- modified: 2026-12-26
module CoreLevelTests (testCoreLevels) where

import AST (Identifier (..))
import Core.Level (Level (..), LevelError (..), instantiateLevel, levelAtMost, levelAtMostChecked, levelEquivalent, levelEquivalentChecked, levelIsZero, levelNeverZero, levelNumeral, levelParameters)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import qualified Data.Text as Text
import qualified Data.Text.IO as TextIO
import Numeric.Natural (Natural)
import Support (assert)
import Text.ParserCombinators.ReadP (ReadP, char, eof, readP_to_S, skipSpaces, (<++))

-- | exercise fixed laws, compact numerals, substitution, and semantic comparisons.
testCoreLevels :: IO ()
testCoreLevels = do
    testFixed
    testCompactFixed
    testSubstitution
    testRegions
    testRandom
    testCompactRandom
    testCorpus

-- | recursively replace each compact numeral with nested successors on zero.
expandNumerals :: Level -> Level
expandNumerals level = case level of
    LevelZero -> LevelZero
    LevelNumeral count -> expandCount count
    LevelSucc inner -> LevelSucc (expandNumerals inner)
    LevelMax left right -> LevelMax (expandNumerals left) (expandNumerals right)
    LevelIMax left right -> LevelIMax (expandNumerals left) (expandNumerals right)
    LevelParameter name -> LevelParameter name
  where
    -- | build a successor chain of the given length on zero.
    expandCount :: Natural -> Level
    expandCount 0 = LevelZero
    expandCount count = LevelSucc (expandCount (count - 1))

-- | recursively collapse closed successor chains on zero into compact numerals.
compactNumerals :: Level -> Level
compactNumerals level = case level of
    LevelZero -> LevelZero
    LevelNumeral numeral -> LevelNumeral numeral
    LevelSucc inner -> case compactNumerals inner of
        LevelZero -> LevelNumeral 1
        LevelNumeral count -> LevelNumeral (count + 1)
        compacted -> LevelSucc compacted
    LevelMax left right -> LevelMax (compactNumerals left) (compactNumerals right)
    LevelIMax left right -> LevelIMax (compactNumerals left) (compactNumerals right)
    LevelParameter name -> LevelParameter name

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

-- | check fixed boundary cases and large ranks for compact numerals.
testCompactFixed :: IO ()
testCompactFixed = do
    let numeralZero = LevelNumeral 0
        numeralOne = LevelNumeral 1
        largeRank = LevelNumeral 100000000
        previousRank = LevelNumeral 99999999
        nextRank = LevelNumeral 100000001
        paramU = LevelParameter (Identifier "u")
    assert (levelIsZero numeralZero) "compact zero is zero"
    assert (not (levelNeverZero numeralZero)) "compact zero is not positive"
    assert (levelEquivalent numeralZero LevelZero) "compact zero matches zero"
    assert (levelNumeral numeralZero == Just 0) "compact zero evaluates to zero"
    assert (not (levelIsZero numeralOne)) "compact one is not zero"
    assert (levelNeverZero numeralOne) "compact one is positive"
    assert (levelEquivalent numeralOne (LevelSucc LevelZero)) "compact one matches successor of zero"
    assert (levelNumeral numeralOne == Just 1) "compact one evaluates to one"
    assert (levelEquivalent largeRank (LevelSucc previousRank)) "large numeral matches successor"
    assert (levelAtMost largeRank nextRank && not (levelAtMost nextRank largeRank)) "large numeral strictly below next rank"
    assert (levelEquivalent (LevelMax largeRank paramU) (LevelMax paramU (LevelSucc previousRank))) "large numeral maximum commutes"
    assert (levelIsZero (LevelIMax largeRank LevelZero)) "large numeral imax zero is zero"
    assert (levelNumeral (LevelIMax largeRank LevelZero) == Just 0) "large numeral imax zero evaluates to zero"
    assert (levelEquivalent (LevelIMax paramU largeRank) (LevelMax paramU largeRank)) "large numeral positive imax is maximum"
    assert (levelIsZero (LevelIMax paramU LevelZero)) "symbolic zero imax is still zero"
    assert (levelNumeral (LevelIMax paramU LevelZero) == Nothing) "symbolic zero imax is not closed"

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
    let guardedWith prefix count = LevelIMax LevelZero (foldr LevelMax LevelZero [LevelParameter (Identifier (prefix <> fromStringNumber number)) | number <- [1 .. count]])
        guarded = guardedWith "guard"
        twelve = guarded 12
        thirteen = guarded 13
        sixLeft = guardedWith "leftGuard" 6
        sixRight = guardedWith "rightGuard" 6
        sevenLeft = guardedWith "leftGuard" 7
        nestedThirteen =
            LevelSucc
                ( LevelMax
                    (guardedWith "nestA" 5)
                    ( LevelIMax
                        (guardedWith "nestB" 4)
                        ( LevelSucc
                            ( LevelMax
                                (LevelParameter (Identifier "nestC1"))
                                (LevelIMax (LevelParameter (Identifier "nestC2")) (LevelMax (LevelParameter (Identifier "nestC3")) (LevelParameter (Identifier "nestC4"))))
                            )
                        )
                    )
                )
        nonGuardsForward = foldr LevelMax LevelZero [LevelParameter (Identifier ("free" <> fromStringNumber number)) | number <- [1 .. 20]]
        nonGuardsReverse = foldl (flip LevelMax) LevelZero [LevelParameter (Identifier ("free" <> fromStringNumber number)) | number <- [1 .. 20]]
    assert (levelAtMost twelve (LevelMax twelve LevelZero)) "twelve guards accepted"
    assert (not (levelAtMost thirteen (LevelMax thirteen LevelZero))) "thirteen guards refused"
    assert (not (levelEquivalent thirteen (LevelMax thirteen LevelZero))) "thirteen guards refuse equality"
    assert (levelAtMostChecked twelve (LevelMax twelve LevelZero) == Right True) "checked order accepts twelve guards"
    assert (levelAtMostChecked thirteen (LevelMax thirteen LevelZero) == Left LevelDecisionLimit) "checked order reports thirteen guards"
    assert (levelAtMostChecked LevelZero thirteen == Left LevelDecisionLimit) "checked order reports right guards"
    assert (levelEquivalentChecked thirteen (LevelMax thirteen LevelZero) == Left LevelDecisionLimit) "checked equality reports limit"
    assert (levelEquivalentChecked thirteen thirteen == Right True) "checked identical levels need no search"
    assert (levelAtMostChecked sixLeft sixRight == Right False) "split twelve guards decide false order"
    assert (levelAtMostChecked sixLeft (LevelMax sixLeft sixRight) == Right True) "split twelve guards decide true order"
    assert (levelEquivalentChecked sixLeft sixRight == Right False) "split twelve guards decide false equality"
    assert (levelEquivalentChecked (LevelMax sixLeft sixRight) (LevelMax sixRight sixLeft) == Right True) "split twelve guards decide true equality"
    assert (levelAtMostChecked sevenLeft sixRight == Left LevelDecisionLimit) "split thirteen guards order hits limit"
    assert (levelEquivalentChecked sevenLeft sixRight == Left LevelDecisionLimit) "split thirteen guards equality hits limit"
    assert (levelAtMostChecked nestedThirteen LevelZero == Left LevelDecisionLimit) "nested thirteen guards order hits limit"
    assert (levelEquivalentChecked nestedThirteen LevelZero == Left LevelDecisionLimit) "nested thirteen guards equality hits limit"
    assert (levelEquivalentChecked nonGuardsForward nonGuardsReverse == Right True) "twenty non-guard parameters are accepted"

-- | convert a natural number to text for a deterministic identifier.
fromStringNumber :: Int -> Text.Text
fromStringNumber = Text.pack . show

-- | compare both decisions with exhaustive evaluation over a fixed finite grid.
testRandom :: IO ()
testRandom = do
    let standardLeaves = LevelZero : map (LevelParameter . Identifier) ["u", "v", "w"]
        samples = take 2000 (pairsWith standardLeaves 1741)
        same (left, right) = all (\assignment -> evaluate assignment left == evaluate assignment right) assignments
        ordered (left, right) = all (\assignment -> evaluate assignment left <= evaluate assignment right) assignments
    assert (length (filter same samples) >= 100) "random equality class has at least 100"
    assert (length (filter ordered samples) >= 100) "random order class has at least 100"
    mapM_ checkPair samples
  where
    -- | compare one generated pair and its substituted commutative maximum.
    checkPair (left, right) = do
        let substitution = Map.fromList [(Identifier "u", right), (Identifier "v", left)]
            first = instantiateLevel substitution (LevelMax left right)
            second = instantiateLevel substitution (LevelMax right left)
        assert (levelEquivalent first second) "random substitution preserves equivalence"
        assertGridAgreement "random" left right

-- | compare compact numeral trees against expanded trees and the finite grid oracle.
testCompactRandom :: IO ()
testCompactRandom = do
    let compactLeaves =
            [LevelZero, LevelNumeral 0, LevelNumeral 1, LevelNumeral 2, LevelNumeral 3, LevelNumeral 5]
                ++ map (LevelParameter . Identifier) ["u", "v", "w"]
        samples = take 2000 (pairsWith compactLeaves 2903)
    mapM_ checkCompactPair samples
  where
    -- | verify compact decisions match both expanded trees and grid evaluation.
    checkCompactPair (left, right) = do
        let oldLeft = expandNumerals left
            oldRight = expandNumerals right
            substitution =
                Map.fromList
                    [ (Identifier "u", LevelSucc right)
                    , (Identifier "v", LevelNumeral 2)
                    , (Identifier "w", LevelMax (LevelParameter (Identifier "u")) (LevelNumeral 1))
                    ]
        assert (levelEquivalent left right == levelEquivalent oldLeft oldRight) "compact random equality matches expanded"
        assert (levelAtMost left right == levelAtMost oldLeft oldRight) "compact random order matches expanded"
        assert (levelEquivalentChecked left right == levelEquivalentChecked oldLeft oldRight) "compact random checked equality matches expanded"
        assert (levelAtMostChecked left right == levelAtMostChecked oldLeft oldRight) "compact random checked order matches expanded"
        assert (levelIsZero left == levelIsZero oldLeft) "compact random zero matches expanded"
        assert (levelNeverZero left == levelNeverZero oldLeft) "compact random positive matches expanded"
        assert (levelParameters left == levelParameters oldLeft) "compact random parameters match expanded"
        assert (levelEquivalent (instantiateLevel substitution left) (instantiateLevel substitution oldLeft)) "compact random substitution preserves equivalence"
        assertGridAgreement "compact random" left right

-- | verify that symbolic decisions match exhaustive evaluation on the finite grid.
assertGridAgreement :: String -> Level -> Level -> IO ()
assertGridAgreement label left right = do
    let values = [(evaluate assignment left, evaluate assignment right) | assignment <- assignments]
    assert (levelEquivalent left right == all (uncurry (==)) values) (label ++ " equality agrees with grid")
    assert (levelAtMost left right == all (uncurry (<=)) values) (label ++ " order agrees with grid")
    assert (levelIsZero left == all ((== 0) . fst) values) (label ++ " zero agrees with grid")
    assert (levelNeverZero left == all ((> 0) . fst) values) (label ++ " positive agrees with grid")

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
    LevelNumeral numeral -> toInteger numeral
    LevelSucc inner -> 1 + evaluate assignment inner
    LevelMax left right -> max (evaluate assignment left) (evaluate assignment right)
    LevelIMax left right -> let result = evaluate assignment right in if result == 0 then 0 else max (evaluate assignment left) result
    LevelParameter name -> Map.findWithDefault 0 name assignment

-- | generate deterministic level pairs from the given leaf pool.
pairsWith :: [Level] -> Integer -> [(Level, Level)]
pairsWith leaves seed = let (left, next) = generateWith leaves 4 seed; (right, rest) = generateWith leaves 4 next in (left, right) : pairsWith leaves rest

-- | produce a bounded random syntax tree from the given leaves and next generator state.
generateWith :: [Level] -> Int -> Integer -> (Level, Integer)
generateWith leaves depth seed
    | depth == 0 = (pickLeaf next, next)
    | otherwise = case (next `div` 65536) `mod` 5 of
        0 -> (LevelZero, next)
        1 -> (pickLeaf afterLeft, afterLeft)
        2 -> (LevelSucc left, afterLeft)
        3 -> (LevelMax left right, afterRight)
        _ -> (LevelIMax left right, afterRight)
  where
    next = advance seed
    (left, afterLeft) = generateWith leaves (depth - 1) next
    (right, afterRight) = generateWith leaves (depth - 1) afterLeft
    leafCount = toInteger (length leaves)
    -- | select one leaf deterministically from the generator state.
    pickLeaf state = leaves !! fromInteger ((state `div` 65536) `mod` leafCount)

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
                compactLeft = compactNumerals left
                compactRight = compactNumerals right
            assert (kernelEqual /= "true" || levelEquivalent left right) (label ++ " kernel equality")
            assert (libraryEqual /= "true" || levelEquivalent left right) (label ++ " library equality")
            assert (kernelField /= "true" || levelIsZero left || levelAtMost right left) (label ++ " field check")
            assert (levelEquivalent compactLeft compactRight == levelEquivalent left right) (label ++ " compact equality")
            assert (levelAtMost compactLeft compactRight == levelAtMost left right) (label ++ " compact order")
            assert (levelAtMost compactRight compactLeft == levelAtMost right left) (label ++ " compact reverse order")
            assert (levelEquivalentChecked compactLeft compactRight == levelEquivalentChecked left right) (label ++ " compact checked equality")
            assert (levelAtMostChecked compactLeft compactRight == levelAtMostChecked left right) (label ++ " compact checked order")
            assert (levelIsZero compactLeft == levelIsZero left) (label ++ " compact zero")
            assert (levelNeverZero compactLeft == levelNeverZero left) (label ++ " compact positive")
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
