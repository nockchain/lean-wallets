import Wallet.Tip5
import Wallet.Cheetah.Field
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum

/-! # Tip5 hash faithfulness for the transport

The executable `Wallet.Tip5.hashVarlen` reads each input limb only modulo the field prime `P`
(`montify x = x·Rm % P` reduces any `Nat`), and its output limbs are each `< P`.  Since the Cheetah
base field prime equals the Tip5 prime (`Wallet.Cheetah.p = Wallet.Tip5.P = 2^64 − 2^32 + 1`),
these are exactly the field-level (`Fin p`) input/output readings that justify modelling the Tip5
sponge as a random oracle on `Fin p` limbs — the random-oracle heuristic lives only in prose, resting on
these PROVED lemmas.

The Goldilocks numeral `P = 2^64 − 2^32 + 1` (and `Rm = 2^64 % P`, `Rinv`) must NOT be evaluated by
the kernel (deep-recursion / 20 GB trap).  Numeric facts about `P` are proved first (while `P` is
reducible), then `Rm`/`P`/`Rinv` are made `local irreducible` so no later proof can unfold them.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Wallet.Tip5

/-- `P` is positive (proved while `P` is still reducible; `norm_num`, no kernel evaluation). -/
theorem P_pos : 0 < P := by unfold P; norm_num

end Wallet.Tip5

/-- The Cheetah base-field prime is the Tip5 prime (both the Goldilocks literal; proved while
reducible). -/
theorem Wallet.Cheetah.p_eq_tip5P : Wallet.Cheetah.p = Wallet.Tip5.P := rfl

-- Forbid the kernel from unfolding the Goldilocks numerals during the proofs below, so `2^64 % P`
-- and `P` are never computed.
attribute [local irreducible] Wallet.Tip5.Rm Wallet.Tip5.P Wallet.Tip5.Rinv

namespace Wallet.Tip5

/-- `montify` depends on its argument only modulo `P` (`P`, `Rm` stay opaque; explicit-arg `Nat.mul_mod`
rewrite, mirroring the green `Wallet.Fast.Tip5Proofs.montify_refines`, so the kernel never evaluates
`Rm = 2^64 % P`). -/
theorem montify_mod (x : Nat) : montify (x % P) = montify x := by
  unfold montify
  rw [Nat.mul_mod (x % P), Nat.mod_mod, ← Nat.mul_mod]

/-- Abstract helper: for ANY `f` that only depends on its argument mod `P`, per-limb reduction mod `P`
is invisible.  `f` is a free variable here, so the kernel checks this congruence WITHOUT ever unfolding
`montify`/`Rm` (that is what broke `map_montify_eq` when `montify` was inlined — the kernel whnf'd it into
`2^64 % P`).  `map_montify_eq` is then a pure application, no evaluation. -/
theorem map_mod_invariant {α : Type} {f : Nat → α} (hf : ∀ x, f (x % P) = f x) (X : List Nat) :
    X.map f = (X.map (· % P)).map f := by
  rw [List.map_map]
  exact List.map_congr_left fun x _ => (hf x).symm

/-- Per-limb reduction mod `P` is invisible to a later `montify`. -/
theorem map_montify_eq (X : List Nat) : X.map montify = (X.map (· % P)).map montify :=
  map_mod_invariant montify_mod X

/-- `pad` reduced per-limb mod `P` only depends on `l` reduced per-limb mod `P`. -/
theorem map_mod_pad (l : List Nat) :
    (pad l).map (· % P) = (pad (l.map (· % P))).map (· % P) := by
  have hl : (l.map (· % P)).map (· % P) = l.map (· % P) := by
    rw [List.map_map]
    exact List.map_congr_left fun x _ => Nat.mod_mod_of_dvd x dvd_rfl
  unfold pad
  simp only [List.length_map, List.map_append, hl]

/-- Montgomery-lifting the padded blocks is invariant under per-limb reduction mod `P`. -/
theorem map_montify_pad (l : List Nat) :
    (pad l).map montify = (pad (l.map (· % P))).map montify := by
  rw [map_montify_eq (pad l), map_montify_eq (pad (l.map (· % P))), map_mod_pad]

/-- **Input-side faithfulness.** `hashVarlen` factors through per-limb reduction mod `P`: the
field-level sponge sees each limb as its value in `Fin P`. -/
theorem hashVarlen_mod_P (l : List Nat) : hashVarlen l = hashVarlen (l.map (· % P)) := by
  unfold hashVarlen
  rw [map_montify_pad]

/-- `montRed` outputs a field element (`< P`). -/
theorem montRed_lt (a : Nat) : montRed a < P := Nat.mod_lt _ P_pos

/-- **Output-side faithfulness.** Every `digestOf` output limb is `< P`, hence a `Fin P = Fin p`. -/
theorem digestOf_lt (s : List Nat) : ∀ x ∈ digestOf s, x < P := by
  intro x hx
  unfold digestOf at hx
  rw [List.mem_map] at hx
  obtain ⟨a, _, rfl⟩ := hx
  exact montRed_lt a

/-- The digest has at most `DIGLEN = 5` limbs; exactly 5 on a full state. -/
theorem digestOf_length_le (s : List Nat) : (digestOf s).length ≤ DIGLEN := by
  unfold digestOf
  rw [List.length_map, List.length_take]
  exact Nat.min_le_left _ _

theorem digestOf_length (s : List Nat) (hs : DIGLEN ≤ s.length) : (digestOf s).length = DIGLEN := by
  unfold digestOf
  rw [List.length_map, List.length_take, Nat.min_eq_left hs]

/-- Each `hashVarlen` output limb is `< P` (the digest read as `Fin 5 → Fin p`). -/
theorem hashVarlen_lt (l : List Nat) : ∀ x ∈ hashVarlen l, x < P := by
  intro x hx
  unfold hashVarlen at hx
  exact digestOf_lt _ x hx

end Wallet.Tip5
