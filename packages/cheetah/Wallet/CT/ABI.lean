/-
  Wallet/CT/ABI.lean — byte-level C ABI for the constant-time Cheetah Schnorr signers.
  `abiSignV1 sk m` / `abiSignV2 sk m`: sk = 64 bytes (8 little-endian u64 belts), m = 8k bytes (k LE belts, each < p).
  Result: `#[0] ++ chal(32 LE) ++ s(32 LE)` (65 bytes), or a 1-byte refusal code:
    1 = signer refused (invalid key / nonce-zero abort), 2 = sk size /= 64, 3 = m size % 8 /= 0, 4 = some m belt >= p.
  `decodeWords` is shifts/ors only; its loop structure depends only on `b.size`.  `encode256` is applied only to
  public outputs.  Branches below are on sizes and on the PUBLIC message words.  Mathlib-free.
-/
import Wallet.CT.Sign
set_option autoImplicit false

namespace Wallet.CT
namespace ABI

/-- Little-endian u64 word `i` of `b` (shifts and ors only, no table or branch on byte values). -/
def wordAt (b : ByteArray) (i : Nat) : UInt64 :=
  (List.range 8).foldl (fun acc j => acc ||| ((b.get! (8 * i + j)).toUInt64 <<< (8 * j).toUInt64)) 0

/-- Decode `b.size / 8` little-endian u64 words. -/
def decodeWords (b : ByteArray) : List UInt64 :=
  (List.range (b.size / 8)).map (wordAt b)

/-- 32 little-endian bytes of `x` (public outputs only). -/
def encode256 (x : Nat) : ByteArray :=
  ByteArray.mk ((List.range 32).map (fun i => ((x >>> (8 * i)) % 256).toUInt8)).toArray

/-- Output encoding of a signer result. -/
def encOut : Option (Nat × Nat) → ByteArray
  | none => ByteArray.mk #[1]
  | some (c, s) => ByteArray.mk #[0] ++ encode256 c ++ encode256 s

/-- Public message words are all below the field prime. -/
def wordsOk (ws : List UInt64) : Bool := ws.all fun w => decide (w.toNat < Cheetah.p)

/-- Shared ABI body, parametrised by the CT signer. -/
def abiWith (f : List UInt64 → List Nat → Option (Nat × Nat)) (sk m : ByteArray) : ByteArray :=
  if sk.size ≠ 64 then ByteArray.mk #[2]
  else if m.size % 8 ≠ 0 then ByteArray.mk #[3]
  else
    let mw := decodeWords m
    if !wordsOk mw then ByteArray.mk #[4]
    else encOut (f (decodeWords sk) (mw.map UInt64.toNat))

@[export wallet_ct_sign_v1_lean]
def abiSignV1 (sk m : ByteArray) : ByteArray := abiWith Sign.ctSign sk m

@[export wallet_ct_sign_v2_lean]
def abiSignV2 (sk m : ByteArray) : ByteArray := abiWith Sign.ctSignV2 sk m

end ABI
end Wallet.CT
