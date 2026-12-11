/-
  Wallet.PQ.Kat.Tip5Canon — byte KATs for the canonical Tip5 digest (executed `#guard` tier,
  not kernel-checked).  40-byte hex images of the limb accept vectors of `NockchainTx/Tip5CanonKat.lean`, byte-level
  reject vectors, and the hash-agreement guards on the bridge side:
  `NockchainTx.Tip5.hashVarlen` = `Wallet.Tip5.hashVarlen` on `[]` and a short input, and `tip5Hash.H []`.
-/
import Wallet.PQ.Hash.Tip5Canon
import NockchainTx.Tip5Defs
import NockchainTx.Tip5CanonV1
set_option autoImplicit false

namespace Wallet.PQ.Kat.Tip5Canon

open Wallet.PQ Wallet.PQ.Tip5Pack Wallet.PQ.Tip5Canon NockchainTx.Tip5Canon

def hexVal (c : Char) : Nat := if c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 87

def parseHexAux : List Char → List UInt8
  | a :: b :: r => (hexVal a * 16 + hexVal b).toUInt8 :: parseHexAux r
  | _ => []

/-- Hex string (lower case, even length) to bytes. -/
def parseHex (s : String) : List UInt8 := parseHexAux s.toList

def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- Bytes to a lower-case hex string. -/
def toHex (l : List UInt8) : String :=
  String.ofList (l.flatMap fun b => [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)])

def mkDig (l : List UInt8) : Option (Dig 40) := if h : l.length = 40 then some ⟨l, h⟩ else none

/-- limbs -> checked digest -> hex. -/
def encodeHex (limbs : List Nat) : Option String := (ofList? limbs).map fun d => toHex (toDig d).toList

/-- hex -> bytes -> checked digest -> limbs. -/
def decodeHex (hex : String) : Option (List Nat) := ((mkDig (parseHex hex)).bind ofDig?).map toList

def kAccepts (limbs : List Nat) (hex : String) : Bool :=
  encodeHex limbs == some hex && decodeHex hex == some limbs && (mkDig (parseHex hex)).isSome

def kRejectsHex (hex : String) : Bool := (mkDig (parseHex hex)).isSome && (decodeHex hex).isNone

def w0 : String := "0000000000000000"
def wPm1 : String := "ffffffff00000000"
def wP : String := "ffffffff00000001"
def wMax : String := "ffffffffffffffff"

-- hex helpers
#guard toHex (parseHex "00ff10a5") == "00ff10a5"
#guard (parseHex (w0 ++ w0 ++ w0 ++ w0 ++ w0)).length == 40

-- Accept vectors.
#guard kAccepts [0, 0, 0, 0, 0] (w0 ++ w0 ++ w0 ++ w0 ++ w0)
#guard kAccepts [18446744069414584320, 18446744069414584320, 18446744069414584320, 18446744069414584320,
  18446744069414584320] (wPm1 ++ wPm1 ++ wPm1 ++ wPm1 ++ wPm1)
#guard kAccepts [1, 2, 3, 4, 5]
  ("0000000000000001" ++ "0000000000000002" ++ "0000000000000003" ++ "0000000000000004" ++ "0000000000000005")
#guard kAccepts [2 ^ 56 - 1, 2 ^ 32, 2 ^ 63, 18446744069414584320, 0]
  ("00ffffffffffffff" ++ "0000000100000000" ++ "8000000000000000" ++ wPm1 ++ w0)

-- Reject vectors (bytes): word 0 = P, word 2 = P, word 4 = ff*8, word 0 = ff*8, word 4 = P.
#guard kRejectsHex (wP ++ w0 ++ w0 ++ w0 ++ w0)
#guard kRejectsHex (w0 ++ w0 ++ wP ++ w0 ++ w0)
#guard kRejectsHex (w0 ++ w0 ++ w0 ++ w0 ++ wMax)
#guard kRejectsHex (wMax ++ w0 ++ w0 ++ w0 ++ w0)
#guard kRejectsHex (w0 ++ w0 ++ w0 ++ w0 ++ wP)
-- Wrong byte lengths never become a `Dig 40`.
#guard (mkDig (parseHex (w0 ++ w0 ++ w0 ++ w0))).isNone
#guard (mkDig (parseHex (w0 ++ w0 ++ w0 ++ w0 ++ w0 ++ w0))).isNone
#guard (mkDig []).isNone

-- Constant bridge.
#guard Wallet.Tip5.P == NockchainTx.Tip5Canon.P
#guard NockchainTx.Tip5.prime == NockchainTx.Tip5Canon.P

-- Hash agreement: the NockchainTx and wallet sponges return the same limbs.
#guard NockchainTx.Tip5.hashVarlen [] == Wallet.Tip5.hashVarlen []
#guard NockchainTx.Tip5.hashVarlen [1, 2, 3] == Wallet.Tip5.hashVarlen [1, 2, 3]
#guard (Wallet.Tip5.hashVarlen []).length == 5

-- `tip5Hash.H []` and `tip5Hash.H [1,2,3]` are canonical and equal the byte image of `tip5S`.
#guard (decodeHex (toHex (tip5Hash.H []))).isSome
#guard decodeHex (toHex (tip5Hash.H [])) == some (Wallet.Tip5.hashVarlen (pack7Len []))
#guard (decodeHex (toHex (tip5Hash.H [1, 2, 3]))).isSome
#guard (toDig (tip5S [])).toList == tip5Hash.H []
#guard (toDig (tip5S [1, 2, 3])).toList == tip5Hash.H [1, 2, 3]
#guard (tip5Hash.H []).length == 40

end Wallet.PQ.Kat.Tip5Canon
