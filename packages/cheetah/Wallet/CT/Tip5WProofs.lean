import Wallet.CT.Tip5W
import Wallet.CT.Tip5Proofs
import Wallet.Fast.Tip5Proofs
set_option autoImplicit false

namespace Wallet.CT
namespace Tip5
open Wallet.Fast Wallet.Fast.Tip5

theorem padW_map (l : List UInt64) :
    (padW l).map UInt64.toNat = Wallet.Tip5.pad (l.map UInt64.toNat) := by
  unfold padW Wallet.Tip5.pad
  simp [List.map_append, List.map_replicate, Wallet.Tip5.RATE]

theorem montifyW_eq (x : UInt64) (hx : x.toNat < Cheetah.p) : montifyW x = montify x.toNat := by
  unfold montifyW montify Fast.Fp.ofNat
  simp only [Wallet.CT.Fp.mul_fun]
  have : x.toNat % Cheetah.p = x.toNat := Nat.mod_eq_of_lt hx
  rw [this]
  simp [Nat.toUInt64]

theorem padW_lt (l : List UInt64) (h : ∀ x ∈ l, x.toNat < Cheetah.p) :
    ∀ x ∈ padW l, x.toNat < Cheetah.p := by
  intro x hx
  unfold padW at hx
  simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hx
  rcases hx with (hx | hx) | ⟨_, hx⟩
  · exact h x hx
  · subst hx; unfold Cheetah.p; decide
  · subst hx; unfold Cheetah.p; decide

theorem ctHashW_list (inp : Array UInt64) (h : ∀ x ∈ inp.toList, x.toNat < Cheetah.p) :
    (ctHashW inp).toList = hashVarlenW (inp.toList.map UInt64.toNat) := by
  have hb : (padW inp.toList).map montifyW = (Wallet.Tip5.pad (inp.toList.map UInt64.toNat)).map montify := by
    rw [← padW_map, List.map_map]
    apply List.map_congr_left
    intro x hx
    exact montifyW_eq x (padW_lt _ h x hx)
  unfold ctHashW
  rw [← ctHashVarlenW_eq]
  unfold ctHashVarlenW
  simp only [ctMontifyN_fun]
  rw [← hb]

/-- Bridge: on canonical input words, the word-level CT hash is the spec's `hash_varlen`. -/
theorem ctHashW_eq (inp : Array UInt64) (h : ∀ x ∈ inp.toList, x.toNat < Cheetah.p) :
    (ctHashW inp).toList.map UInt64.toNat = Wallet.Tip5.hashVarlen (inp.toList.map UInt64.toNat) := by
  rw [ctHashW_list inp h, ← Wallet.Fast.Tip5.hashVarlen_eq]
  rfl

end Tip5
end Wallet.CT
