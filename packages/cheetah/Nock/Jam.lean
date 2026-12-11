/-
# Canonical jam encoding and decoding

Executable `jam` and `cue` for the canonical noun serialization used by Hoon and NockVM. Bits are
produced and consumed least-significant-bit first within each byte. The tag grammar, `mat`/`rub`
length coding, structural backreference map, and repeated-atom size choice follow `++jam`/`++cue`
and Nockchain's Rust implementation at the transaction-model anchor. Backreferences resolve to
previously completed nouns; cyclic nouns are deliberately outside `Nock.Noun`, which is an
inductive tree.
-/

import Nock.Tree

namespace Nock.Jam

inductive CueError where
  | truncated
  | missingLengthSentinel
  | badBackreference (offset : Nat)
  | exhausted
deriving Repr, DecidableEq

inductive HexError where
  | invalidDigit (digit : Char)
  | oddDigitCount
deriving Repr, DecidableEq

abbrev Bits := Array Bool
abbrev JamReferences := List (Nock.Noun × Nat)
abbrev References := JamReferences

structure JamResult where
  bits : List Bool
  references : JamReferences

/-- Number of significant binary digits in an atom (`met 0` in Hoon). -/
def bitWidth (value : Nat) : Nat :=
  if value = 0 then 0 else Nat.log2 value + 1

/-- The low `width` bits of `value`, least-significant bit first. -/
def natBitsLE (value width : Nat) : List Bool :=
  (List.range width).map value.testBit

/-- Encode the payload part shared by atoms and backreferences (`++mat`). -/
def matBits (value : Nat) : List Bool :=
  if value = 0 then
    [true]
  else
    let width := bitWidth value
    let widthWidth := bitWidth width
    List.replicate widthWidth false ++ [true] ++
      natBitsLE width (widthWidth - 1) ++ natBitsLE value width

def lookupJamReference (noun : Nock.Noun) : JamReferences → Option Nat
  | [] => none
  | (candidate, offset) :: rest =>
      if candidate = noun then some offset else lookupJamReference noun rest

def atomJamBits (value : Nat) : List Bool :=
  false :: matBits value

def backreferenceJamBits (offset : Nat) : List Bool :=
  true :: true :: matBits offset

/--
Encode one noun while threading the map from structurally equal nouns to their first bit offset.
The atom/backreference choice is the exact Nockchain rule: re-encode a repeated atom when its raw
bit width is no greater than the offset's bit width; cells always use a backreference.
-/
def encode : Nock.Noun → Nat → JamReferences → JamResult
  | noun, cursor, references =>
      match lookupJamReference noun references with
      | some offset =>
          let bits :=
            match noun with
            | .atom value =>
                if bitWidth value ≤ bitWidth offset then
                  atomJamBits value
                else
                  backreferenceJamBits offset
            | .cell _ _ => backreferenceJamBits offset
          ⟨bits, references⟩
      | none =>
          match noun with
          | .atom value => ⟨atomJamBits value, (noun, cursor) :: references⟩
          | .cell head tail =>
              let headResult := encode head (cursor + 2) references
              let tailCursor := cursor + 2 + headResult.bits.length
              let tailResult := encode tail tailCursor headResult.references
              ⟨true :: false :: (headResult.bits ++ tailResult.bits),
                (noun, cursor) :: tailResult.references⟩

/-- Canonical jam bit string, in the order consumed by `cue` (least-significant bit first). -/
def jamBits (noun : Nock.Noun) : List Bool :=
  (encode noun 0 []).bits

def packedByte (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : Bool) : Nat :=
  b₀.toNat + 2 * b₁.toNat + 4 * b₂.toNat + 8 * b₃.toNat +
    16 * b₄.toNat + 32 * b₅.toNat + 64 * b₆.toNat + 128 * b₇.toNat

/-- Pack a least-significant-bit-first stream into minimally many bytes. -/
def bitsToBytes : List Bool → List Nat
  | [] => []
  | [b₀] => [packedByte b₀ false false false false false false false]
  | [b₀, b₁] => [packedByte b₀ b₁ false false false false false false]
  | [b₀, b₁, b₂] => [packedByte b₀ b₁ b₂ false false false false false]
  | [b₀, b₁, b₂, b₃] => [packedByte b₀ b₁ b₂ b₃ false false false false]
  | [b₀, b₁, b₂, b₃, b₄] => [packedByte b₀ b₁ b₂ b₃ b₄ false false false]
  | [b₀, b₁, b₂, b₃, b₄, b₅] => [packedByte b₀ b₁ b₂ b₃ b₄ b₅ false false]
  | [b₀, b₁, b₂, b₃, b₄, b₅, b₆] => [packedByte b₀ b₁ b₂ b₃ b₄ b₅ b₆ false]
  | b₀ :: b₁ :: b₂ :: b₃ :: b₄ :: b₅ :: b₆ :: b₇ :: rest =>
      packedByte b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ :: bitsToBytes rest

/-- Serialize a noun to the canonical little-endian byte representation of its jam atom. -/
def jamBytes (noun : Nock.Noun) : List Nat :=
  bitsToBytes (jamBits noun)

/--
Little-endian 64-bit-word storage used when NockVM/Roswell writes a jam atom as raw bytes.  Jam is
an atom, so this zero padding is not part of its value; it is nevertheless part of committed
Nockchain `.jam` files produced through `%file %write`.
-/
def jamBytesWordPaddedLE (noun : Nock.Noun) : List Nat :=
  let bytes := jamBytes noun
  bytes ++ List.replicate ((8 - bytes.length % 8) % 8) 0

private def byteHex (byte : Nat) : String :=
  let digits := Nat.toDigits 16 byte
  String.ofList (List.replicate (2 - digits.length) '0' ++ digits)

/-- Lowercase hexadecimal rendering used by the cross-language line protocol. -/
def bytesToHex (bytes : List Nat) : String :=
  bytes.foldl (fun output byte => output ++ byteHex byte) ""

def readNatLEList : List Bool → Nat → Except CueError (Nat × List Bool)
  | bits, 0 => .ok (0, bits)
  | [], _ + 1 => .error .truncated
  | bit :: bits, count + 1 => do
      let (rest, remaining) ← readNatLEList bits count
      return ((if bit then 1 else 0) + 2 * rest, remaining)

def zeroRunList : List Bool → Except CueError (Nat × List Bool)
  | [] => .error .missingLengthSentinel
  | true :: bits => .ok (0, bits)
  | false :: bits => do
      let (zeros, remaining) ← zeroRunList bits
      return (zeros + 1, remaining)

/-- List-stream form of `++rub`; the middle result is the number of consumed bits. -/
def rubList (bits : List Bool) : Except CueError (Nat × Nat × List Bool) := do
  let (zeros, afterSentinel) ← zeroRunList bits
  if zeros = 0 then
    return (0, 1, afterSentinel)
  else
    let (low, afterLow) ← readNatLEList afterSentinel (zeros - 1)
    let width := 2 ^ (zeros - 1) + low
    let (value, remaining) ← readNatLEList afterLow width
    return (value, zeros + 1 + (zeros - 1) + width, remaining)

/-- Decode the `++rub` length-prefixed atom beginning at `cursor`. -/
def rub (bits : Bits) (cursor : Nat) : Except CueError (Nat × Nat) := do
  let (value, consumed, _) ← rubList (bits.toList.drop cursor)
  return (value, cursor + consumed)

def lookupReference (offset : Nat) : References → Option Nock.Noun
  | [] => none
  | (noun, candidate) :: rest =>
      if candidate = offset then some noun else lookupReference offset rest

def parse : Nat → Nat → List Bool → References →
    Except CueError (Nock.Noun × Nat × List Bool × References)
  | 0, _, _, _ => .error .exhausted
  | _ + 1, _, [], _ => .error .truncated
  | fuel + 1, cursor, first :: bits, references => do
      if !first then
        let (value, consumed, remaining) ← rubList bits
        let noun := Nock.Noun.atom value
        return (noun, cursor + 1 + consumed, remaining, (noun, cursor) :: references)
      else
        match bits with
        | [] => .error .truncated
        | second :: afterTags =>
            if !second then
              let (head, afterHead, afterHeadBits, headReferences) ←
                parse fuel (cursor + 2) afterTags references
              let (tail, afterTail, afterTailBits, tailReferences) ←
                parse fuel afterHead afterHeadBits headReferences
              let noun := Nock.Noun.cell head tail
              return (noun, afterTail, afterTailBits, (noun, cursor) :: tailReferences)
            else
              let (offset, consumed, remaining) ← rubList afterTags
              match lookupReference offset references with
              | some noun => return (noun, cursor + 2 + consumed, remaining, references)
              | none => .error (.badBackreference offset)

/-- Expand bytes to the little-endian bit order consumed by canonical jam. -/
def bytesToBits (bytes : List Nat) : Bits :=
  (bytes.flatMap fun byte => natBitsLE byte 8).toArray

/-- Decode one canonical jam byte string into the shared `Nock.Noun` representation. -/
def cueBytes (bytes : List Nat) : Except CueError Nock.Noun := do
  let bits := bytesToBits bytes
  let (noun, _, _, _) ← parse (bits.size + 1) 0 bits.toList []
  return noun

private def hexNibble? (digit : Char) : Option Nat :=
  let value := digit.toNat
  if 48 ≤ value ∧ value ≤ 57 then
    some (value - 48)
  else if 65 ≤ value ∧ value ≤ 70 then
    some (value - 55)
  else if 97 ≤ value ∧ value ≤ 102 then
    some (value - 87)
  else
    none

private def isHexWhitespace (digit : Char) : Bool :=
  digit = ' ' || digit = '\n' || digit = '\r' || digit = '\t'

private def decodeHexDigits : List Char → Except HexError (List Nat)
  | [] => .ok []
  | [_] => .error .oddDigitCount
  | high :: low :: rest => do
      let highValue ←
        match hexNibble? high with
        | some value => .ok value
        | none => .error (.invalidDigit high)
      let lowValue ←
        match hexNibble? low with
        | some value => .ok value
        | none => .error (.invalidDigit low)
      return (16 * highValue + lowValue) :: (← decodeHexDigits rest)

/-- Decode a whitespace-insensitive hexadecimal fixture into bytes. -/
def decodeHex (source : String) : Except HexError (List Nat) :=
  decodeHexDigits (source.toList.filter fun digit => !isHexWhitespace digit)

/-- Decode a hexadecimal canonical jam fixture. -/
def cueHex (source : String) : Except (Sum HexError CueError) Nock.Noun := do
  let bytes ← (decodeHex source).mapError Sum.inl
  (cueBytes bytes).mapError Sum.inr

example : cueBytes [0x02] = .ok (.atom 0) := by rfl
example : cueBytes [0x0c] = .ok (.atom 1) := by rfl
example : cueBytes [0x29] = .ok (.cell (.atom 0) (.atom 0)) := by rfl
example : cueBytes [0x71, 0xc8, 0xd0, 0x02] =
    .ok (.cell (.atom 1) (.cell (.atom 2) (.cell (.atom 3) (.atom 0)))) := by rfl
example : cueBytes [] = .error .truncated := by rfl
example : cueBytes [0x07] = .error (.badBackreference 0) := by rfl

theorem jam_atom_zero : jamBytes (.atom 0) = [0x02] := by rfl
theorem jam_atom_one : jamBytes (.atom 1) = [0x0c] := by rfl
theorem jam_atom_zero_word_padded :
    jamBytesWordPaddedLE (.atom 0) = [0x02, 0, 0, 0, 0, 0, 0, 0] := by rfl
theorem jam_repeated_zero_cell :
    jamBytes (.cell (.atom 0) (.atom 0)) = [0x29] := by rfl
theorem jam_right_spine_smoke :
    jamBytes (.cell (.atom 1) (.cell (.atom 2) (.cell (.atom 3) (.atom 0)))) =
      [0x71, 0xc8, 0xd0, 0x02] := by rfl

theorem cue_jam_atom_zero : cueBytes (jamBytes (.atom 0)) = .ok (.atom 0) := by rfl
theorem cue_jam_atom_one : cueBytes (jamBytes (.atom 1)) = .ok (.atom 1) := by rfl
theorem cue_jam_repeated_zero_cell :
    cueBytes (jamBytes (.cell (.atom 0) (.atom 0))) =
      .ok (.cell (.atom 0) (.atom 0)) := by rfl
theorem cue_jam_right_spine_smoke :
    let noun := .cell (.atom 1) (.cell (.atom 2) (.cell (.atom 3) (.atom 0)))
    cueBytes (jamBytes noun) = .ok noun := by rfl

theorem jamBits_ne_nil (noun : Nock.Noun) : jamBits noun ≠ [] := by
  cases noun with
  | atom value =>
      change (false :: matBits value) ≠ []
      exact List.cons_ne_nil false (matBits value)
  | cell head tail =>
      change (true :: false :: _) ≠ []
      exact List.cons_ne_nil true _

end Nock.Jam
