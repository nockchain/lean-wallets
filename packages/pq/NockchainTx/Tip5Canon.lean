/-
  NockchainTx/Tip5Canon.lean

  WALLET-AUTHORED. This file is NOT part of the vendored split of the Nock Pure `NockchainTx` (see NOTICE); it is new
  work.  It has NO imports (core Lean only) so that it can be vendored verbatim.

  `CDigest` is the canonical Tip5 digest: five limbs, each `< P` (the Goldilocks prime).  It is exactly the set that
  the consensus check `Digest.based` accepts.  The type is a function type on purpose: its cardinality is symbolic
  (`P ^ 5`), and a Mathlib-side sampler is the per-limb uniform one.
-/
set_option autoImplicit false

namespace NockchainTx
namespace Tip5Canon

/-- The Goldilocks prime `2^64 - 2^32 + 1`. -/
def P : Nat := 18446744069414584321

theorem P_eq : P = 2 ^ 64 - 2 ^ 32 + 1 := by decide

theorem P_pos : 0 < P := by decide

/-- A canonical digest: five limbs, each `< P`. -/
def CDigest := Fin 5 → Fin P

/-- The limbs as naturals. -/
def toList (d : CDigest) : List Nat := List.ofFn fun i => (d i).val

/-- Checked constructor: length 5 and every limb `< P` (the consensus test). -/
def ofList? (l : List Nat) : Option CDigest :=
  if h : l.length = 5 ∧ ∀ x ∈ l, x < P then
    some (fun i => ⟨l[i.val]'(by have := i.isLt; omega), h.2 _ (List.getElem_mem _)⟩)
  else none

/-- Total constructor: limb `i` is `l[i] % P` (default 0). -/
def ofListMod (l : List Nat) : CDigest := fun i => ⟨l.getD i.val 0 % P, Nat.mod_lt _ P_pos⟩

theorem toList_length (d : CDigest) : (toList d).length = 5 := by
  simp [toList]

theorem getElem_toList (d : CDigest) (n : Nat) (h : n < (toList d).length) :
    (toList d)[n] = (d ⟨n, by have := toList_length d; omega⟩).val := by
  simp only [toList, List.getElem_ofFn]

theorem toList_lt (d : CDigest) : ∀ x ∈ toList d, x < P := by
  intro x hx
  simp only [toList, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  exact (d i).isLt

theorem ofList?_toList (d : CDigest) : ofList? (toList d) = some d := by
  have h : (toList d).length = 5 ∧ ∀ x ∈ toList d, x < P := ⟨toList_length d, toList_lt d⟩
  unfold ofList?
  split
  · congr 1
    funext i
    apply Fin.ext
    exact getElem_toList d i.val (by have := i.isLt; have := toList_length d; omega)
  · rename_i hn
    exact absurd h hn

theorem toList_of_ofList? {l : List Nat} {d : CDigest} (h : ofList? l = some d) : toList d = l := by
  unfold ofList? at h
  split at h
  · rename_i hh
    cases h
    apply List.ext_getElem
    · simp [toList, hh.1]
    · intro n h1 h2
      rw [getElem_toList _ _ h1]
  · cases h

theorem ofList?_isSome_iff (l : List Nat) :
    (ofList? l).isSome = true ↔ l.length = 5 ∧ ∀ x ∈ l, x < P := by
  unfold ofList?
  split
  · rename_i h
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h
    exact ⟨fun e => by simp at e, fun e => absurd e h⟩

theorem toList_injective : Function.Injective toList := by
  intro a b h
  have := ofList?_toList a
  rw [h, ofList?_toList b] at this
  exact (Option.some.inj this).symm

theorem ofList?_map_take (s : List Nat) (f : Nat → Nat) (hf : ∀ a, f a < P) (hs : 5 ≤ s.length) :
    (ofList? ((s.take 5).map f)).isSome = true := by
  rw [ofList?_isSome_iff]
  refine ⟨by simp; omega, ?_⟩
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨a, _, rfl⟩ := hx
  exact hf a

theorem ofListMod_eq {l : List Nat} {d : CDigest} (h : ofList? l = some d) : ofListMod l = d := by
  have e := toList_of_ofList? h
  subst e
  funext i
  apply Fin.ext
  have hl := toList_lt d
  have hi : i.val < (toList d).length := by rw [toList_length]; exact i.isLt
  have hv : (toList d).getD i.val 0 = (d i).val := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, getElem_toList d _ hi]
  simp only [ofListMod, hv]
  exact Nat.mod_eq_of_lt (d i).isLt

instance : DecidableEq CDigest := fun a b =>
  if h : toList a = toList b then isTrue (toList_injective h)
  else isFalse (fun e => h (e ▸ rfl))

instance : BEq CDigest := ⟨fun a b => toList a == toList b⟩

instance : Repr CDigest := ⟨fun d _ => repr (toList d)⟩

end Tip5Canon
end NockchainTx
