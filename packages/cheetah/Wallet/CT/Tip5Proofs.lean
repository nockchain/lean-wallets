import Wallet.CT.Tip5
import Wallet.CT.Proofs
set_option autoImplicit false

namespace Wallet.CT
namespace Tip5
open Wallet.Fast Wallet.Fast.Tip5

theorem sboxByte_nat : ∀ n : Nat, n < 256 → sboxByte n.toUInt64 = lookupTab.getD n 0 := by
  decide +kernel

theorem sboxByte_eq (b : UInt64) (hb : b < 256) : sboxByte b = lookupTab.getD b.toNat 0 := by
  have h1 : b.toNat < 256 := by
    have := UInt64.lt_iff_toNat_lt.mp hb
    simpa using this
  have := sboxByte_nat b.toNat h1
  have e : b.toNat.toUInt64 = b := by simp [Nat.toUInt64]
  rwa [e] at this

theorem and255_lt (x s : UInt64) : (x >>> s) &&& 255 < 256 := by
  have h : ((x >>> s) &&& 255).toNat ≤ 255 := by
    rw [UInt64.toNat_and]
    have := @Nat.and_le_right (x >>> s).toNat 255
    simpa using this
  exact UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_le_of_lt h (by decide))

theorem sboxByte_and (x s : UInt64) :
    sboxByte ((x >>> s) &&& 255) = lookupTab.getD (((x >>> s) &&& 255).toNat) 0 :=
  sboxByte_eq _ (and255_lt _ _)

theorem ctLookupLane_eq (x : UInt64) : ctLookupLane x = lookupLane x := by
  unfold ctLookupLane lookupLane
  simp only [sboxByte_and]

theorem ctPow7_eq (x : UInt64) : ctPow7 x = pow7 x := by
  unfold ctPow7 pow7; simp only [Wallet.CT.Fp.mul_fun]

theorem ctLinearLayer_eq (s : State) : ctLinearLayer s = linearLayer s := by
  unfold ctLinearLayer linearLayer; simp only [Wallet.CT.Fp.mul_fun, Wallet.CT.Fp.add_fun]

theorem ctDigestOf_eq (s : State) : ctDigestOf s = digestOf s := by
  unfold ctDigestOf digestOf; simp only [Wallet.CT.Fp.mul_fun]

theorem ctMontifyN_eq (x : Nat) : ctMontifyN x = montify x := by
  unfold ctMontifyN montify Fp.ofNat; simp only [Wallet.CT.Fp.mul_fun]

theorem ctMontifyN_fun : ctMontifyN = montify := funext ctMontifyN_eq

theorem ctSboxLayer_eq (s : State) : ctSboxLayer s = sboxLayer s := by
  unfold ctSboxLayer sboxLayer
  simp only [ctLookupLane_eq, ctPow7_eq]

theorem ctRound_eq (i : Nat) (s : State) : ctRound i s = round i s := by
  unfold ctRound round
  simp only [ctSboxLayer_eq, ctLinearLayer_eq, Wallet.CT.Fp.add_fun]

theorem ctPermute_eq (s : State) : ctPermute s = permute s := by
  unfold ctPermute permute
  simp only [ctRound_eq]

theorem ctAbsorbBlock_eq (s : State) (blk : List UInt64) : ctAbsorbBlock s blk = absorbBlock s blk := by
  unfold ctAbsorbBlock absorbBlock
  rw [ctPermute_eq]

theorem ctAbsorbFuel_eq : ∀ (n : Nat) (s : State) (l : List UInt64), ctAbsorbFuel n s l = absorbFuel n s l
  | 0, s, l => rfl
  | n + 1, s, l => by
    unfold ctAbsorbFuel absorbFuel
    rw [ctAbsorbBlock_eq, ctAbsorbFuel_eq n]

theorem ctHashVarlenW_eq (inp : List Nat) : ctHashVarlenW inp = hashVarlenW inp := by
  unfold ctHashVarlenW hashVarlenW
  simp only [ctAbsorbFuel_eq, ctMontifyN_fun, ctDigestOf_eq]

theorem ctHashVarlen_eq (inp : List Nat) : ctHashVarlen inp = hashVarlen inp := by
  unfold ctHashVarlen hashVarlen
  rw [ctHashVarlenW_eq]

end Tip5
end Wallet.CT
