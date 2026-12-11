/-
  NockchainTx/Tip5CanonV1.lean

  WALLET-AUTHORED, not part of the vendored split.  Bridge between the core-only canonical digest
  `Tip5Canon.CDigest` and the consensus `V1.Digest` / `Tip5.hashVarlen`.  Core Lean only.
-/
import NockchainTx.Tip5Canon
import NockchainTx.Tip5Defs
set_option autoImplicit false

namespace NockchainTx
namespace Tip5Canon

open NockchainTx.V1

/-- The two prime literals agree. -/
theorem prime_eq_P : Tip5.prime = P := rfl

/-- A canonical digest as a `V1.Digest`. -/
def toV1 (d : CDigest) : Digest := Tip5.digestOfLimbs (toList d)

theorem digestOfLimbs_limbs (l : List Nat) (h : l.length = 5) : (Tip5.digestOfLimbs l).limbs = l := by
  match l, h with
  | [a, b, c, d, e], _ => rfl

theorem digestOfLimbs_limbs' (x : Digest) : Tip5.digestOfLimbs x.limbs = x := by
  cases x; rfl

theorem toV1_limbs (d : CDigest) : (toV1 d).limbs = toList d :=
  digestOfLimbs_limbs _ (toList_length d)

/-- Checked conversion from `V1.Digest`. -/
def ofV1? (x : Digest) : Option CDigest := ofList? x.limbs

theorem ofV1?_isSome_iff (x : Digest) : (ofV1? x).isSome = true ↔ x.based Tip5.prime = true := by
  unfold ofV1?
  rw [ofList?_isSome_iff]
  have hl : x.limbs.length = 5 := rfl
  simp only [Digest.based, List.all_eq_true, decide_eq_true_eq, hl, true_and]
  exact Iff.rfl

theorem ofV1?_toV1 (d : CDigest) : ofV1? (toV1 d) = some d := by
  unfold ofV1?
  rw [toV1_limbs, ofList?_toList]

theorem toV1_ofV1? {x : Digest} {d : CDigest} (h : ofV1? x = some d) : toV1 d = x := by
  unfold toV1
  rw [toList_of_ofList? h, digestOfLimbs_limbs']

theorem toV1_injective : Function.Injective toV1 := by
  intro a b h
  have := ofV1?_toV1 a
  rw [h, ofV1?_toV1 b] at this
  exact (Option.some.inj this).symm

/-! Tip5 outputs are canonical. -/

theorem listAt_lt (l : List Nat) (hl : ∀ x ∈ l, x < Tip5.prime) (i : Nat) : Tip5.listAt l i < Tip5.prime := by
  unfold Tip5.listAt
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact hl _ (List.getElem_mem _)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]; decide

theorem digestOfLimbs_based (l : List Nat) (hl : ∀ x ∈ l, x < Tip5.prime) :
    (Tip5.digestOfLimbs l).based Tip5.prime = true := by
  have h := listAt_lt l hl
  simp only [Digest.based, Digest.limbs, Tip5.digestOfLimbs, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h 0, h 1, h 2, h 3, h 4⟩

theorem demont_lt (a : Nat) : Tip5.demont a < Tip5.prime := by
  unfold Tip5.demont
  exact Nat.mod_lt _ (by decide)

theorem map_demont_lt (s : List Nat) : ∀ x ∈ (s.take Tip5.digestLength).map Tip5.demont, x < Tip5.prime := by
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨a, _, rfl⟩ := hx
  exact demont_lt a

theorem hashVarlen_based (inp : List Nat) :
    (Tip5.digestOfLimbs (Tip5.hashVarlen inp)).based Tip5.prime = true := by
  apply digestOfLimbs_based
  unfold Tip5.hashVarlen
  exact map_demont_lt _

theorem hashTen_based (inp : List Nat) :
    (Tip5.digestOfLimbs (Tip5.hashTen inp)).based Tip5.prime = true := by
  apply digestOfLimbs_based
  unfold Tip5.hashTen
  exact map_demont_lt _

/-- Checked conversion preserves the digest. -/
theorem hashVarlen?_canon {inp out : List Nat} (h : Tip5.hashVarlen? inp = some out) :
    (ofV1? (Tip5.digestOfLimbs out)).isSome = true := by
  unfold Tip5.hashVarlen? at h
  split at h
  · cases h
    exact (ofV1?_isSome_iff _).2 (hashVarlen_based inp)
  · cases h

theorem hashTenDigest_canon (l r : Digest) : (ofV1? (Tip5.hashTenDigest l r)).isSome = true :=
  (ofV1?_isSome_iff _).2 (hashTen_based _)

/-! ### Executed guards (hash outputs, `based` agreement). Cross-checks against `Wallet.Tip5` are wallet-side. -/

#guard (ofV1? (Tip5.digestOfLimbs (Tip5.hashVarlen []))).isSome
#guard (ofV1? (Tip5.digestOfLimbs (Tip5.hashVarlen [1, 2, 3]))).isSome
#guard (Tip5.hashVarlen []).length = 5
#guard (Tip5.digestOfLimbs (Tip5.hashVarlen [])).based Tip5.prime
#guard (Tip5.hashVarlen? []).isSome
#guard (ofV1? (Tip5.hashTenDigest 0 0)).isSome

-- `ofV1?` accepts exactly what `based` accepts, on the limb KAT vectors.
#guard (ofV1? (Tip5.digestOfLimbs [0, 0, 0, 0, 0])).isSome == (Tip5.digestOfLimbs [0, 0, 0, 0, 0]).based Tip5.prime
#guard (ofV1? (Tip5.digestOfLimbs [1, 2, 3, 4, 5])).isSome == (Tip5.digestOfLimbs [1, 2, 3, 4, 5]).based Tip5.prime
#guard (ofV1? (Tip5.digestOfLimbs [P - 1, P - 1, P - 1, P - 1, P - 1])).isSome
#guard (Tip5.digestOfLimbs [P - 1, P - 1, P - 1, P - 1, P - 1]).based Tip5.prime
#guard !(ofV1? (Tip5.digestOfLimbs [0, 0, P, 0, 0])).isSome
#guard !(Tip5.digestOfLimbs [0, 0, P, 0, 0]).based Tip5.prime
#guard !(ofV1? (Tip5.digestOfLimbs [2 ^ 64 - 1, 0, 0, 0, 0])).isSome
#guard !(Tip5.digestOfLimbs [2 ^ 64 - 1, 0, 0, 0, 0]).based Tip5.prime
#guard (toV1 (ofListMod [1, 2, 3, 4, 5])).limbs == [1, 2, 3, 4, 5]

end Tip5Canon
end NockchainTx
