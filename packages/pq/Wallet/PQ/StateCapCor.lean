/-
  Wallet.PQ.StateCapCor — the corollary phrasing of the stale-disk
  restore corollaries of `StateCap.lean`.  New file; `StateCap.lean` is untouched.  Pure ℕ / List ℕ only.
-/
import Wallet.PQ.StateCap
set_option autoImplicit false

namespace Wallet.PQ

/-- Run splits over append. -/
theorem CState.runFrom_append (h K : ℕ) (s : CState) (acc : List ℕ) (xs ys : List COp) :
    CState.runFrom h K s acc (xs ++ ys) =
      CState.runFrom h K (CState.runFrom h K s acc xs).1 (CState.runFrom h K s acc xs).2 ys := by
  induction xs generalizing s acc with
  | nil => rfl
  | cons op xs ih => simp only [List.cons_append, CState.runFrom]; exact ih _ _

/-- The view hypothesis restricts to a prefix. -/
theorem CState.viewHonest_left (h K : ℕ) (s : CState) (xs ys : List COp)
    (hv : CState.ViewHonest h K s (xs ++ ys)) : CState.ViewHonest h K s xs := by
  induction xs generalizing s with
  | nil => exact trivial
  | cons op xs ih => exact ⟨hv.1, ih _ hv.2⟩

/-- **Statement form.** Released and not on chain implies below `chainNext onChain + K`. -/
theorem cap_released_not_onChain (h K : ℕ) (pre : List COp) (d : ℕ) (onChain : List ℕ) (rest : List COp)
    (hv : CState.ViewHonest h K CState.init (pre ++ COp.restoreFrom d onChain :: rest)) :
    ∀ x ∈ (CState.run h K pre).2, x ∉ onChain → x < chainNext onChain + K := fun x hx hn =>
  (cap_released_within h K pre d onChain rest hv x hx).resolve_left hn

/-- The State.lean `ReleasedWithin` shape with gap = K and an arbitrary disk value `d`, now a theorem. -/
theorem cap_releasedWithin_form (h K : ℕ) (pre : List COp) (d : ℕ) (onChain : List ℕ) (rest : List COp)
    (hv : CState.ViewHonest h K CState.init (pre ++ COp.restoreFrom d onChain :: rest)) :
    ∀ x ∈ (CState.run h K pre).2, x < d ∨ x ∈ onChain ∨ x < max d (chainNext onChain) + K := by
  intro x hx
  rcases cap_released_within h K pre d onChain rest hv x hx with h1 | h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (lt_of_lt_of_le h1 (Nat.add_le_add_right (le_max_right _ _) _)))

/-- After a restore the counter is above every leaf issued so far (for every `d`). -/
theorem cap_restore_next_fresh (h K : ℕ) (pre : List COp) (d : ℕ) (onChain : List ℕ) (rest : List COp)
    (hv : CState.ViewHonest h K CState.init (pre ++ COp.restoreFrom d onChain :: rest)) :
    ∀ x ∈ (CState.run h K (pre ++ [COp.restoreFrom d onChain])).2,
      x < (CState.run h K (pre ++ [COp.restoreFrom d onChain])).1.next := by
  have hv' : CState.ViewHonest h K CState.init ((pre ++ [COp.restoreFrom d onChain]) ++ rest) := by
    simpa using hv
  have hl := CState.viewHonest_left h K CState.init _ _ hv'
  have := cinv_run h K _ CState.init [] ⟨List.nodup_nil, by simp⟩ hl
  intro x hx
  exact (this.2 x hx).1

/-- **gap = K is sound at d = 0** (seed-only restore): no reuse over the whole run, every leaf issued before the restore is on chain or below `chainNext onChain + K`, and
the restored counter is exactly `chainNext onChain + K`. -/
theorem cap_restore_zero_sound (h K : ℕ) (pre post : List COp) (onChain : List ℕ)
    (hv : CState.ViewHonest h K CState.init (pre ++ COp.restoreFrom 0 onChain :: post)) :
    (CState.run h K (pre ++ COp.restoreFrom 0 onChain :: post)).2.Nodup ∧
    (∀ x ∈ (CState.run h K pre).2, x ∉ onChain → x < chainNext onChain + K) ∧
    (CState.run h K (pre ++ [COp.restoreFrom 0 onChain])).1.next = chainNext onChain + K := by
  refine ⟨(cap_leaves_nodup h K _ hv).1, cap_released_not_onChain h K pre 0 onChain post hv, ?_⟩
  simp only [CState.run]
  rw [CState.runFrom_append]
  simp [CState.runFrom, CState.step]

/-! ### Executed instances at the decided parameters (h = 5, K = 4) -/

private def msg : COp := .sign []

-- the 5th sign hits the cap with nothing confirmed
#guard (CState.run 5 4 [msg, msg, msg, msg, msg]).2 = [0, 1, 2, 3]
-- seed-only restore with 4 in flight: next = 4, the cap blocks
#guard (CState.run 5 4 [msg, msg, msg, msg, .restoreFrom 0 [], msg]).2 = [0, 1, 2, 3]
-- after the scan sees [0..3] the wallet continues at 4
#guard (CState.run 5 4 [msg, msg, msg, msg, .restoreFrom 0 [], .confirm [0, 1, 2, 3], msg]).2
  = [0, 1, 2, 3, 4]
-- the mutation check: view dishonest at the restore (scan omits confirmed leaves 1..3), leaf 5 issued twice
#guard (CState.run 5 4 [.confirm [0, 1, 2, 3], msg, msg, msg, msg, msg, msg, msg, msg,
    .restoreFrom 0 [0], .confirm [3], msg]).2 = [0, 1, 2, 3, 4, 5, 6, 7, 5]
#guard !((CState.run 5 4 [.confirm [0, 1, 2, 3], msg, msg, msg, msg, msg, msg, msg, msg,
    .restoreFrom 0 [0], .confirm [3], msg]).2).Nodup
example : ¬ CState.ViewHonest 5 4 CState.init [.confirm [0, 1, 2, 3], msg, msg, msg, msg, msg, msg, msg, msg,
    .restoreFrom 0 [0], .confirm [3], msg] := by
  simp [CState.ViewHonest, CState.step, CState.init, msg, chainNext]

end Wallet.PQ
