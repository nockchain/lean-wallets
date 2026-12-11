/-
  Wallet/Keys/Bip39.lean — BIP-39, transcribed from nockchain ed1edfcc (hoon/common/bip39.hoon).

  Representation.  Entropy is a big-endian `Bytes`; the bit string of `from-entropy` is the Nat
  `full = ofBE entropy * 2^cs + checksum` (entropy in the high bits, `cs = ENT/32` checksum bits low; Hoon `can 0 [cs^check wid^dat]`),
  cut into 11-bit pieces from the high end, first word = high bits.  Checksum = top `cs` bits of SHA-256 of the entropy bytes.
  The core works on word lists (`List String`); `entropyToMnemonic` / `mnemonicToEntropy` add join / split on ASCII space.

  Model choices:
  * `entropyToWords` is `none` unless the entropy has 16/20/24/28/32 bytes (the wallet only ever feeds 32 bytes).
  * `mnemonicToEntropy` / `toSeed` take Lean `String`s; their UTF-8 bytes are those of the transcribed `tape` for ASCII input.
-/
import Wallet.Keys.Hash
import Wallet.Keys.WordList
set_option autoImplicit false

namespace Wallet.Keys.Bip39

/-- Word at an 11-bit index (`""` when the index is out of range). -/
def wordAt (i : Nat) : String := wordList.getD i ""

/-- `index-of`, scanning the list from position `k` (Hoon `word-index`, first match). -/
def idxOf (w : String) : List String → Nat → Option Nat
  | [], _ => none
  | x :: xs, k => if w = x then some k else idxOf w xs (k + 1)

/-- Index of a word in the English list, if present. -/
def wordIndex (w : String) : Option Nat := idxOf w wordList 0

/-- Entropy lengths in bytes (ENT = 128, 160, 192, 224, 256 bits). -/
def validLen (l : Nat) : Bool := decide (16 ≤ l ∧ l ≤ 32 ∧ l % 4 = 0)

/-- Checksum bits `ENT/32 = bytes/4`. -/
def csBits (len : Nat) : Nat := len / 4

/-- Checksum of entropy: the top `cs` bits of SHA-256. -/
def checksum (e : Bytes) : Nat := ofBE (sha256 e) / 2 ^ (256 - csBits e.length)

/-- The `ENT + cs`-bit string as a Nat. -/
def fullOf (e : Bytes) : Nat := ofBE e * 2 ^ csBits e.length + checksum e

/-- `n` 11-bit indices of `full`, high piece first (`n` pieces: `full mod 2048^n`). -/
def idxs : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, full => idxs n (full / 2048) ++ [full % 2048]

/-- Entropy → word list (`from-entropy`); `none` for an unsupported entropy length. -/
def entropyToWords (e : Bytes) : Option (List String) :=
  if validLen e.length then
    some ((idxs ((8 * e.length + csBits e.length) / 11) (fullOf e)).map wordAt)
  else none

/-- Word list → entropy (`from-mnemonic`, after tokenisation): word count in {12,15,18,21,24}, all words in the list,
checksum must match.  `none` on any failure. -/
def mnemonicToEntropyW (ws : List String) : Option Bytes :=
  if 12 ≤ ws.length ∧ ws.length ≤ 24 ∧ ws.length % 3 = 0 then
    match ws.mapM wordIndex with
    | none => none
    | some is =>
      let n := ws.length
      let full := is.foldl (fun acc i => acc * 2048 + i) 0
      let cs := n / 3
      let entBytes := (11 * n - cs) / 8
      let entropy := toBE entBytes (full / 2 ^ cs)
      if full % 2 ^ cs = ofBE (sha256 entropy) / 2 ^ (256 - cs) then some entropy else none
  else none

/-- Mnemonic sentence: words joined by single spaces. -/
def entropyToMnemonic (e : Bytes) : Option String := (entropyToWords e).map (String.intercalate " ")

/-- Split on ASCII space, dropping empty tokens (`split-words`). -/
def splitWords (m : String) : List String := (m.splitOn " ").filter (· ≠ "")

/-- Mnemonic sentence → entropy (`from-mnemonic`). -/
def mnemonicToEntropy (m : String) : Option Bytes := mnemonicToEntropyW (splitWords m)

/-- `to-seed`: PBKDF2-HMAC-SHA512, password = mnemonic bytes, salt = `"mnemonic" ++ passphrase`, 2048 iterations, 64 bytes. -/
def toSeed (mnemonic passphrase : String) : Bytes :=
  pbkdf2 mnemonic.toUTF8.toList ("mnemonic" ++ passphrase).toUTF8.toList 2048 64

end Wallet.Keys.Bip39
