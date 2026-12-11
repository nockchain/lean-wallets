/-
  Wallet.PQ.ABI.SlhByteTie — byte-level tie for SLH-DSA-SHA2-128s: the good-length iff of `slhVerifyBytes`.
  The "else false" half is `slhVerifyBytes_badPk/_badSig` (SlhABIProofs.lean); canonicity is VCVio Codec.lean:492/:504.
-/
import Wallet.PQ.ABI.SlhABIProofs
set_option autoImplicit false

namespace Wallet.PQ.ABI
open SLHDSA SLHDSA.External SLHDSA.Concrete

/-- The M' framing: empty-context pure verify is `verifyInternal` on `0x00 :: 0x00 :: msg`. -/
theorem verifyPure_nil_eq (msg : List UInt8)
    (s : GeneralScheme.SignatureCore vp128s prims128s.core) (key : PublicKeyCore prims128s.core) :
    verifyPure vp128s prims128s msg s [] key =
      GeneralScheme.verifyInternal vp128s prims128s (0x00 :: 0x00 :: msg) s key := by
  unfold verifyPure
  rw [encodePureMessage_nil]
  rfl

/-- Decoded form, framing explicit. -/
theorem slhVerifyBytes_iff_verifyPure (pk sig msg : List UInt8) :
    slhVerifyBytes pk sig msg = true ↔ ∃ key s, decodePublicKey wire128s pk = .ok key ∧
      decodeSignature vp128s wire128s sig = .ok s ∧ verifyPure vp128s prims128s msg s [] key = true := by
  unfold slhVerifyBytes
  constructor
  · intro h
    cases hp : decodePublicKey wire128s pk with
    | error e => simp [hp] at h
    | ok key =>
      cases hs : decodeSignature vp128s wire128s sig with
      | error e => simp [hp, hs] at h
      | ok s => exact ⟨key, s, rfl, rfl, by simpa [hp, hs] using h⟩
  · rintro ⟨key, s, hp, hs, hv⟩
    simp [hp, hs, hv]

/-- Good-length iff: accepted bytes are exactly canonical encodings of a verifying (key, sig). -/
theorem slhVerifyBytes_iff (pk sig msg : List UInt8) :
    slhVerifyBytes pk sig msg = true ↔
      pk.length = 32 ∧ sig.length = 7856 ∧
      ∃ key s, pk = encodePublicKey wire128s key ∧ sig = encodeSignature vp128s wire128s s ∧
        GeneralScheme.verifyInternal vp128s prims128s (0x00 :: 0x00 :: msg) s key = true := by
  rw [slhVerifyBytes_iff_verifyPure]
  constructor
  · rintro ⟨key, s, hp, hs, hv⟩
    have hp' := (decodePublicKey_eq_ok_iff wire128s pk key).mp hp
    have hs' := (decodeSignature_eq_ok_iff vp128s wire128s sig s).mp hs
    refine ⟨?_, ?_, key, s, hp', hs', by rwa [verifyPure_nil_eq] at hv⟩
    · rw [hp', encodePublicKey_length]; decide
    · rw [hs', encodeSignature_length]; decide
  · rintro ⟨_, _, key, s, hp, hs, hv⟩
    exact ⟨key, s, (decodePublicKey_eq_ok_iff wire128s pk key).mpr hp,
      (decodeSignature_eq_ok_iff vp128s wire128s sig s).mpr hs, by rwa [verifyPure_nil_eq]⟩

end Wallet.PQ.ABI
