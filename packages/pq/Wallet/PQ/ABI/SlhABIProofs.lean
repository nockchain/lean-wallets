/-
  Wallet.PQ.ABI.SlhABIProofs — spec theorems of the SLH-DSA verify ABI call.
-/
import Wallet.PQ.ABI.SlhABI
set_option autoImplicit false

namespace Wallet.PQ.ABI
open SLHDSA SLHDSA.External SLHDSA.Concrete

theorem abiSlhVerify_eq (pub sig msg : ByteArray) :
    abiSlhVerify pub sig msg =
      ofList [if slhVerifyBytes pub.data.toList sig.data.toList msg.data.toList then 1 else 0] := rfl

theorem slhVerifyBytes_badPk (pk sig msg : List UInt8) (h : pk.length ≠ 32) :
    slhVerifyBytes pk sig msg = false := by
  unfold slhVerifyBytes
  cases hd : decodePublicKey wire128s pk with
  | error e => simp
  | ok key =>
    exfalso
    have := (decodePublicKey_eq_ok_iff wire128s pk key).mp hd
    apply h
    rw [this, encodePublicKey_length]
    decide

theorem slhVerifyBytes_badSig (pk sig msg : List UInt8) (h : sig.length ≠ 7856) :
    slhVerifyBytes pk sig msg = false := by
  unfold slhVerifyBytes
  cases hd : decodeSignature vp128s wire128s sig with
  | error e => cases decodePublicKey wire128s pk <;> simp
  | ok s =>
    exfalso
    have := (decodeSignature_eq_ok_iff vp128s wire128s sig s).mp hd
    apply h
    rw [this, encodeSignature_length]
    decide

theorem abiSlhVerify_badLen (pub sig msg : ByteArray) (h : pub.size ≠ 32 ∨ sig.size ≠ 7856) :
    abiSlhVerify pub sig msg = ofList [0] := by
  have hf : slhVerifyBytes pub.data.toList sig.data.toList msg.data.toList = false := by
    rcases h with h | h
    · exact slhVerifyBytes_badPk _ _ _ (by rw [Array.length_toList]; exact h)
    · exact slhVerifyBytes_badSig _ _ _ (by rw [Array.length_toList]; exact h)
  rw [abiSlhVerify_eq, hf]; simp

end Wallet.PQ.ABI
