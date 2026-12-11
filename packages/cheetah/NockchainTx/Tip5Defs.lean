-- Split from NockchainTx/Tip5.lean (Nock Pure, Apache-2.0): definitions only, Mathlib-free. No def changed except that `private` was dropped from helper defs the proof module also uses. See NOTICE.

import NockchainTx.CurrentV1Defs

/-
# Canonical Nockchain TIP5 and hashable nouns

Executable Lean transcription of the canonical seven-round TIP5 implementation at Nockchain
commit `ad00ce97c0ac04ea8c1a1e48517b2cd7a7ec00c0`.

The pinned Rust implementation uses Montgomery arithmetic and an optimized cyclotomic MDS.  This
model keeps the same Montgomery representation and byte lookup S-box, but uses the Rust test
suite's equivalent dense circulant MDS formula.  That makes the consensus mapping reviewable
without importing the implementation's signed-integer/Karatsuba optimization machinery.
-/

namespace NockchainTx
namespace Tip5

open Nock
open NockchainTx.V1

def prime : Nat := 18_446_744_069_414_584_321
def rate : Nat := 10
def stateSize : Nat := 16
def digestLength : Nat := 5
def rounds : Nat := 7

/-- `2^64 mod prime`, the Montgomery encoding of one. -/
def montOne : Nat := 4_294_967_295

/-- `(2^64)⁻¹ mod prime`. At this Goldilocks prime it is also the Rust `R2` constant. -/
def montInverse : Nat := 18_446_744_065_119_617_025

def fieldAdd (a b : Nat) : Nat := (a + b) % prime
def fieldMul (a b : Nat) : Nat := (a * b) % prime
def montMul (a b : Nat) : Nat := (a * b * montInverse) % prime
def montify (a : Nat) : Nat := (a * montOne) % prime
def demont (a : Nat) : Nat := (a * montInverse) % prime

def lookupTable : List Nat :=
  [0, 7, 26, 63, 124, 215, 85, 254, 214, 228, 45, 185, 140, 173, 33, 240, 29,
    177, 176, 32, 8, 110, 87, 202, 204, 99, 150, 106, 230, 14, 235, 128, 213, 239,
    212, 138, 23, 130, 208, 6, 44, 71, 93, 116, 146, 189, 251, 81, 199, 97, 38, 28,
    73, 179, 95, 84, 152, 48, 35, 119, 49, 88, 242, 3, 148, 169, 72, 120, 62,
    161, 166, 83, 175, 191, 137, 19, 100, 129, 112, 55, 221, 102, 218, 61, 151,
    237, 68, 164, 17, 147, 46, 234, 203, 216, 22, 141, 65, 57, 123, 12, 244, 54,
    219, 231, 96, 77, 180, 154, 5, 253, 133, 165, 98, 195, 205, 134, 245, 30, 9,
    188, 59, 142, 186, 197, 181, 144, 92, 31, 224, 163, 111, 74, 58, 69, 113,
    196, 67, 246, 225, 10, 121, 50, 60, 157, 90, 122, 2, 250, 101, 75, 178, 159,
    24, 36, 201, 11, 243, 132, 198, 190, 114, 233, 39, 52, 21, 209, 108, 238, 91,
    187, 18, 104, 194, 37, 153, 34, 200, 143, 126, 155, 236, 118, 64, 80, 172,
    89, 94, 193, 135, 183, 86, 107, 252, 13, 167, 206, 136, 220, 207, 103, 171,
    160, 76, 182, 227, 217, 158, 56, 174, 4, 66, 109, 139, 162, 184, 211, 249,
    47, 125, 232, 117, 43, 16, 42, 127, 20, 241, 25, 149, 105, 156, 51, 53, 168,
    145, 247, 223, 79, 78, 226, 15, 222, 82, 115, 70, 210, 27, 41, 1, 170, 40,
    131, 192, 229, 248, 255]

def roundConstants : List Nat :=
  [6_813_007_285_744_613_222, 9_538_108_458_283_805_344, 8_266_796_718_228_611_711, 10_279_833_152_781_686_635,
    16_136_178_252_164_695_712, 11_678_500_968_092_896_548, 18_177_224_533_631_314_584, 8_519_208_882_353_197_867,
    15_278_933_395_031_186_751, 5_605_030_382_266_121_712, 3_266_079_902_019_342_405, 16_977_155_338_689_078_860,
    575_533_378_161_618_286, 14_008_024_146_379_968_822, 16_952_256_074_650_551_489, 10_699_818_153_468_018_415,
    16_274_322_239_097_854_776, 16_277_174_423_203_830_480, 15_551_543_598_572_731_978, 17_734_447_432_847_017_984,
    10_634_644_696_612_177_250, 14_223_629_804_877_666_866, 9_951_585_614_956_111_842, 13_410_522_825_507_264_153,
    15_504_271_780_310_363_158, 15_788_426_030_062_030_790, 7_247_426_745_733_321_025, 15_545_848_059_337_170_693,
    7_257_327_654_080_199_927, 2_632_620_606_461_733_813, 5_468_949_404_670_321_892, 3_408_181_798_280_532_022,
    6_407_521_478_186_447_124, 10_532_483_258_532_500_040, 9_962_573_180_077_511_189, 14_997_058_441_937_336_819,
    8_347_291_381_276_979_462, 1_834_710_304_424_753_372, 8_919_127_106_750_279_878, 17_952_692_726_686_580_444,
    10_425_759_383_842_794_244, 3_571_063_091_305_112_274, 11_196_674_225_031_209_104, 17_831_978_239_644_188_755,
    7_386_054_759_687_923_415, 49_233_562_557_975_441, 15_763_370_708_992_892_484, 7_042_466_268_943_341_941,
    14_925_546_578_125_121_441, 5_737_865_664_192_390_903, 6_112_071_640_890_712_275, 7_093_386_846_491_465_789,
    12_933_769_084_390_453_308, 840_431_699_266_909_703, 2_593_502_341_286_518_015, 805_532_971_224_672_190,
    662_776_811_092_263_083, 1_082_592_850_076_858_062, 2_260_713_232_066_289_719, 18_161_814_497_919_979_745,
    11_436_170_062_534_698_819, 9_156_670_326_168_191_466, 13_690_674_722_453_603_930, 16_450_526_946_025_880_915,
    3_443_037_901_035_637_703, 13_512_956_751_884_108_002, 12_765_464_435_334_038_877, 16_857_582_347_068_713_433,
    4_403_818_324_750_733_470, 16_327_824_648_413_653_612, 9_624_633_671_524_957_693, 11_798_148_227_002_487_001,
    4_806_282_851_616_964_758, 13_789_375_745_913_111_929, 8_048_230_392_833_675_591, 15_394_445_679_479_006_170,
    5_381_819_560_221_452_561, 4_546_720_664_034_456_941, 17_286_163_612_312_122_987, 16_936_562_784_938_244_714,
    11_067_749_825_657_848_638, 5_556_080_822_347_806_028, 3_866_118_074_743_041_663, 2_201_009_632_364_155_631,
    10_808_969_316_669_713_964, 9_312_983_943_061_336_112, 17_369_380_183_573_126_906, 12_953_586_427_039_891_533,
    16_564_382_082_196_301_935, 6_117_018_641_086_235_131, 2_379_948_990_303_454_544, 9_900_641_007_991_965_131,
    14_289_331_750_432_136_160, 12_105_488_135_916_678_431, 14_113_550_218_116_986_428, 13_441_194_625_000_926_086,
    8_346_758_232_352_358_445, 13_109_503_806_329_090_541, 16_233_458_644_157_342_064, 3_717_000_905_522_992_223,
    4_028_024_080_310_608_291, 16_928_904_978_228_437_531, 486_523_272_751_840_851, 17_746_229_827_600_458_028,
    4_231_774_801_891_550_196, 11_401_341_037_617_516_726, 12_004_481_761_165_906_799, 1_880_237_553_532_135_241,
    7_506_757_868_197_934_780, 1_656_439_004_520_781_315, 7_739_084_580_576_441_604, 17_945_328_382_079_677_663]

def mdsFirstColumn : List Nat :=
  [61_402, 1_108, 28_750, 33_823, 7_454, 43_244, 53_865, 12_034,
    56_951, 27_521, 41_351, 40_901, 12_021, 59_689, 26_798, 17_845]

def listAt (values : List Nat) (index : Nat) : Nat := values.getD index 0

def byteSubstitute (value : Nat) : Nat :=
  (List.range 8).foldl (fun result index =>
    let byte := (value / (2 ^ (8 * index))) % 256
    result + listAt lookupTable byte * (2 ^ (8 * index))) 0

def montPow7 (value : Nat) : Nat :=
  let square := montMul value value
  let fourth := montMul square square
  let cube := montMul value square
  montMul cube fourth

def sbox (state : List Nat) : List Nat :=
  (List.range stateSize).map fun index =>
    if index < 4 then byteSubstitute (listAt state index) else montPow7 (listAt state index)

/-- Dense circulant form of the canonical MDS. The pinned Rust test
    `tip5_mds_cyclomul_matches_dense_reference` equates this with its optimized implementation. -/
def mds (state : List Nat) : List Nat :=
  (List.range stateSize).map fun row =>
    (List.range stateSize).foldl (fun acc column =>
      let coefficient := listAt mdsFirstColumn ((row + stateSize - column) % stateSize)
      fieldAdd acc (fieldMul coefficient (listAt state column))) 0

def round (roundIndex : Nat) (state : List Nat) : List Nat :=
  let mixed := mds (sbox state)
  (List.range stateSize).map fun index =>
    fieldAdd (listAt roundConstants (roundIndex * stateSize + index)) (listAt mixed index)

def permute (state : List Nat) : List Nat :=
  (List.range rounds).foldl (fun current roundIndex => round roundIndex current) state

def absorbBlock (state block : List Nat) : List Nat :=
  let absorbed := (List.range stateSize).map fun index =>
    if index < rate then listAt block index else listAt state index
  permute absorbed

/-- Canonical fixed-ten-cell arithmetic. Callers of this total extension must supply exactly ten
    ordinary field representatives; `hashTen?` enforces that consensus input domain. Capacity is
    initialized to Montgomery one exactly as in `hash_ten_cell_mont`. -/
def hashTen (input : List Nat) : List Nat :=
  let initial := (List.range stateSize).map fun index =>
    if index < rate then montify (listAt input index) else montOne
  (permute initial).take digestLength |>.map demont

/-- Checked fixed-width entrypoint matching the canonical field-element input domain. -/
def hashTen? (input : List Nat) : Option (List Nat) :=
  if input.length = rate && input.all (· < prime) then some (hashTen input) else none

/-- Canonical variable-length belt sponge with `1,0,…` padding in Montgomery form. -/
def hashVarlen (input : List Nat) : List Nat :=
  let blockCount := input.length / rate + 1
  let paddedLength := blockCount * rate
  let padded := (List.range paddedLength).map fun index =>
    if index < input.length then montify (listAt input index)
    else if index = input.length then montOne
    else 0
  let finalState := (List.range blockCount).foldl (fun state blockIndex =>
    absorbBlock state ((padded.drop (blockIndex * rate)).take rate))
    (List.replicate stateSize 0)
  finalState.take digestLength |>.map demont

/-- Checked variable-width entrypoint matching the canonical field-element input domain. -/
def hashVarlen? (input : List Nat) : Option (List Nat) :=
  if input.all (· < prime) then some (hashVarlen input) else none

def digestOfLimbs (limbs : List Nat) : Digest :=
  { limb0 := listAt limbs 0
    limb1 := listAt limbs 1
    limb2 := listAt limbs 2
    limb3 := listAt limbs 3
    limb4 := listAt limbs 4 }

def hashTenDigest (left right : Digest) : Digest :=
  digestOfLimbs (hashTen (left.limbs ++ right.limbs))

def nounLeaves : Noun → List Nat
  | .atom value => [value]
  | .cell left right => nounLeaves left ++ nounLeaves right

def nounDyck : Noun → List Nat
  | .atom _ => []
  | .cell left right => 0 :: nounDyck left ++ 1 :: nounDyck right

def hashNoun (noun : Noun) : Digest :=
  digestOfLimbs (hashVarlen ((nounLeaves noun).length :: (nounLeaves noun ++ nounDyck noun)))

def nounHashInputBased (noun : Noun) : Bool :=
  NockchainTx.V1.NoteData.nounIsBased prime noun && decide ((nounLeaves noun).length < prime)

def hashNoun? (noun : Noun) : Option Digest :=
  if nounHashInputBased noun then some (hashNoun noun) else none

/-! ## Zoon noun ordering -/

/-- Compare TIP5 digests as the base-`prime` atoms produced by Hoon's `digest-to-atom`.
    With canonical limbs this is reverse lexicographic order, matching Rust's `lth_tip`. -/
def digestLess (left right : Digest) : Bool :=
  if left.limb4 != right.limb4 then left.limb4 < right.limb4
  else if left.limb3 != right.limb3 then left.limb3 < right.limb3
  else if left.limb2 != right.limb2 then left.limb2 < right.limb2
  else if left.limb1 != right.limb1 then left.limb1 < right.limb1
  else left.limb0 < right.limb0

/-- Exact weak structural order of Hoon's `dor-tip`: atoms precede cells, atoms use numeric order,
    and cells use lexicographic head-then-tail order. -/
def dorTip : Noun → Noun → Bool
  | .atom left, .atom right => left <= right
  | .atom _, .cell _ _ => true
  | .cell _ _, .atom _ => false
  | .cell leftHead leftTail, .cell rightHead rightTail =>
      if leftHead = rightHead then dorTip leftTail rightTail else dorTip leftHead rightHead
termination_by left right => left.size + right.size
decreasing_by
  all_goals
    simp [Noun.size]
    omega

/-- Hoon's `gor-tip`: order by the TIP5 noun digest, with `dor-tip` as collision fallback. -/
def gorTip? (left right : Noun) : Option Bool := do
  let leftTip ← hashNoun? left
  let rightTip ← hashNoun? right
  return if leftTip = rightTip then dorTip left right else digestLess leftTip rightTip

/-- Hoon's `mor-tip`: order by a second TIP5 compression of the noun digest. -/
def morTip? (left right : Noun) : Option Bool := do
  let leftTip ← hashNoun? left
  let rightTip ← hashNoun? right
  let leftDouble := hashTenDigest leftTip leftTip
  let rightDouble := hashTenDigest rightTip rightTip
  return if leftDouble = rightDouble then dorTip left right else digestLess leftDouble rightDouble

def orderNounBy? (key? : Noun → Option Digest) (left right : Noun) : Option Bool := do
  let leftKey ← key? left
  let rightKey ← key? right
  return if leftKey = rightKey then dorTip left right else digestLess leftKey rightKey

def priorityNoun? (noun : Noun) : Option Digest := do
  let tip ← hashNoun? noun
  return hashTenDigest tip tip

/-- The consensus `hashable` grammar after Hoon sugar expansion. -/
inductive Hashable where
  | leaf (noun : Noun)
  | digest (value : Digest)
  | pair (left right : Hashable)
deriving Repr, DecidableEq

namespace Hashable

def based : Hashable → Bool
  | .leaf noun => nounHashInputBased noun
  | .digest value => value.based prime
  | .pair left right => left.based && right.based

def hash : Hashable → Digest
  | .leaf noun => hashNoun noun
  | .digest value => value
  | .pair left right => hashTenDigest left.hash right.hash

/-- Checked hashable entrypoint. The total `hash` above is its arithmetic extension outside the
    consensus field-based input domain. -/
def hash? (value : Hashable) : Option Digest :=
  if value.based then some value.hash else none

def ofNoun : Noun → Hashable
  | .atom value => .leaf (.atom value)
  | .cell left right => .pair (ofNoun left) (ofNoun right)

/-- Hoon `hash-hashable (hashable noun)`, used by V1 `%hax`.  This is intentionally distinct
    from `Tip5.hashNoun`: the latter models `hash-noun-varlen`, while this function hashes each
    atom with the variable-length sponge and combines cells with `hash-ten-cell`. -/
def hashNounRecursive (noun : Noun) : Digest :=
  (ofNoun noun).hash

/-- Checked recursive noun hashing on the consensus field-based input domain. -/
def hashNounRecursive? (noun : Noun) : Option Digest :=
  (ofNoun noun).hash?

def tuple : List Hashable → Hashable
  | [] => .leaf (.atom 0)
  | [value] => value
  | value :: values => .pair value (tuple values)

def listUnchecked (items : List Hashable) : Hashable :=
  let hashedNoun := items.foldr (fun item tail => .cell
    (.cell (.atom item.hash.limb0) (.cell (.atom item.hash.limb1)
      (.cell (.atom item.hash.limb2) (.cell (.atom item.hash.limb3) (.atom item.hash.limb4)))))
    tail) (.atom 0)
  .leaf hashedNoun

def list (items : List Hashable) : Option Hashable :=
  if items.all Hashable.based then some (listUnchecked items) else none

end Hashable

end Tip5
end NockchainTx

