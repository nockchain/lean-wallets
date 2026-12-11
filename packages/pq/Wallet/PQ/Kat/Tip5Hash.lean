/-
  Wallet.PQ.Kat.Tip5Hash — executed-tier Tip5 hash KATs for the Hoon reference tests.

  `tip5Hash.H` (Wallet/PQ/Hash/Tip5.lean) on fixed inputs: the bytes 0x00, 0x01, … of lengths 0, 1, 7, 8, 55, 56
  and 131. The digest is the 40-byte `digestBytes` image of `hashVarlen (pack7Len x)`. Our own vectors, no
  external source. `#guard` / `#eval` evaluation only, not kernel-checked.
-/
import Wallet.PQ.Hash.Tip5

set_option autoImplicit false

namespace Wallet.PQ.Kat.Tip5Hash
open Wallet.PQ

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def toHex (l : List UInt8) : String :=
  String.ofList (l.flatMap fun b => [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)])

/-- The input of length `k`: bytes `0, 1, …, k-1`. -/
def input (k : ℕ) : List UInt8 := (List.range k).map (fun i => i.toUInt8)

def lens : List ℕ := [0, 1, 7, 8, 55, 56, 131]

def digest (k : ℕ) : List UInt8 := tip5Hash.H (input k)

#guard lens.all (fun k => (input k).length == k)
#guard lens.all (fun k => (digest k).length == 40)
-- mutation check: the 7-byte and 8-byte inputs (one padding boundary apart) give different digests
#guard digest 7 != digest 8

def entry (k : ℕ) : String :=
  "{\"id\":\"tip5-len" ++ toString k ++ "\",\"in_hex\":\"" ++ toHex (input k) ++
    "\",\"digest_hex\":\"" ++ toHex (digest k) ++ "\"}"

#eval IO.println ("TIP5HASH_JSON_BEGIN\n[" ++ ",".intercalate (lens.map entry) ++ "]\nTIP5HASH_JSON_END")

end Wallet.PQ.Kat.Tip5Hash
