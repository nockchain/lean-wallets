/-
  Wallet/CT/ABIProofs.lean — the ABI result is the encoding of the spec signer on the decoded inputs,
  by `ctSign_eq_spec` / `ctSignV2_eq_spec`; plus the refusal codes.  Mathlib side.
-/
import Wallet.CT.ABI
import Wallet.CT.SignProofs
set_option autoImplicit false

namespace Wallet.CT
namespace ABI

theorem decodeWords_length (b : ByteArray) : (decodeWords b).length = b.size / 8 := by
  simp [decodeWords]

theorem decodeWords_sk_length (b : ByteArray) (h : b.size = 64) : (decodeWords b).length = 8 := by
  rw [decodeWords_length, h]

theorem wordsOk_iff (ws : List UInt64) : wordsOk ws = true ↔ ∀ w ∈ ws, w.toNat < Cheetah.p := by
  simp [wordsOk]

theorem abiWith_eq (f : List UInt64 → List Nat → Option (Nat × Nat)) (g : List Nat → List Nat → Option (Nat × Nat))
    (hf : ∀ skW m, skW.length = 8 → f skW m = g (skW.map UInt64.toNat) m)
    (sk m : ByteArray) (h1 : sk.size = 64) (h2 : m.size % 8 = 0)
    (h3 : ∀ w ∈ decodeWords m, w.toNat < Cheetah.p) :
    abiWith f sk m = encOut (g ((decodeWords sk).map UInt64.toNat) ((decodeWords m).map UInt64.toNat)) := by
  unfold abiWith
  have h4 : wordsOk (decodeWords m) = true := (wordsOk_iff _).2 h3
  simp only [h1, h2, h4, ne_eq, not_true_eq_false, if_false, Bool.not_true, Bool.false_eq_true]
  rw [hf _ _ (decodeWords_sk_length sk h1)]

theorem abiSignV1_eq (sk m : ByteArray) (h1 : sk.size = 64) (h2 : m.size % 8 = 0)
    (h3 : ∀ w ∈ decodeWords m, w.toNat < Cheetah.p) :
    abiSignV1 sk m =
      encOut (Cheetah.Schnorr.sign ((decodeWords sk).map UInt64.toNat) ((decodeWords m).map UInt64.toNat)) :=
  abiWith_eq Sign.ctSign Cheetah.Schnorr.sign Sign.ctSign_eq_spec sk m h1 h2 h3

theorem abiSignV2_eq (sk m : ByteArray) (h1 : sk.size = 64) (h2 : m.size % 8 = 0)
    (h3 : ∀ w ∈ decodeWords m, w.toNat < Cheetah.p) :
    abiSignV2 sk m =
      encOut (Cheetah.SchnorrV2.signV2 ((decodeWords sk).map UInt64.toNat) ((decodeWords m).map UInt64.toNat)) :=
  abiWith_eq Sign.ctSignV2 Cheetah.SchnorrV2.signV2 Sign.ctSignV2_eq_spec sk m h1 h2 h3

theorem abiWith_refuse2 (f : List UInt64 → List Nat → Option (Nat × Nat)) (sk m : ByteArray) (h : sk.size ≠ 64) :
    abiWith f sk m = ByteArray.mk #[2] := by
  unfold abiWith; simp [h]

theorem abiWith_refuse3 (f : List UInt64 → List Nat → Option (Nat × Nat)) (sk m : ByteArray) (h1 : sk.size = 64)
    (h : m.size % 8 ≠ 0) : abiWith f sk m = ByteArray.mk #[3] := by
  unfold abiWith; simp [h1, h]

theorem abiWith_refuse4 (f : List UInt64 → List Nat → Option (Nat × Nat)) (sk m : ByteArray) (h1 : sk.size = 64)
    (h2 : m.size % 8 = 0) (w : UInt64) (hw : w ∈ decodeWords m) (hp : Cheetah.p ≤ w.toNat) :
    abiWith f sk m = ByteArray.mk #[4] := by
  unfold abiWith
  have : wordsOk (decodeWords m) = false := by
    by_contra hne
    have := (wordsOk_iff _).1 (by simpa using hne) w hw
    omega
  simp [h1, h2, this]

theorem abiSignV1_refuse2 (sk m : ByteArray) (h : sk.size ≠ 64) : abiSignV1 sk m = ByteArray.mk #[2] :=
  abiWith_refuse2 _ sk m h

theorem abiSignV1_refuse3 (sk m : ByteArray) (h1 : sk.size = 64) (h : m.size % 8 ≠ 0) :
    abiSignV1 sk m = ByteArray.mk #[3] := abiWith_refuse3 _ sk m h1 h

theorem abiSignV1_refuse4 (sk m : ByteArray) (h1 : sk.size = 64) (h2 : m.size % 8 = 0) (w : UInt64)
    (hw : w ∈ decodeWords m) (hp : Cheetah.p ≤ w.toNat) : abiSignV1 sk m = ByteArray.mk #[4] :=
  abiWith_refuse4 _ sk m h1 h2 w hw hp

theorem abiSignV2_refuse2 (sk m : ByteArray) (h : sk.size ≠ 64) : abiSignV2 sk m = ByteArray.mk #[2] :=
  abiWith_refuse2 _ sk m h

theorem abiSignV2_refuse3 (sk m : ByteArray) (h1 : sk.size = 64) (h : m.size % 8 ≠ 0) :
    abiSignV2 sk m = ByteArray.mk #[3] := abiWith_refuse3 _ sk m h1 h

theorem abiSignV2_refuse4 (sk m : ByteArray) (h1 : sk.size = 64) (h2 : m.size % 8 = 0) (w : UInt64)
    (hw : w ∈ decodeWords m) (hp : Cheetah.p ≤ w.toNat) : abiSignV2 sk m = ByteArray.mk #[4] :=
  abiWith_refuse4 _ sk m h1 h2 w hw hp

end ABI
end Wallet.CT
