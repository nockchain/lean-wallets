/-
  Wallet.PQ.RotWitness — non-vacuity witnesses for the ROT row, and the counter-trace on the earlier key-cap
  rule (rule C) semantics (`[handout, sign k m, lose ∅, handout, sign k m']` issues (k, 0) twice).
-/
import Wallet.PQ.RotCap
set_option autoImplicit false

namespace Wallet.PQ

/-- Pick one above the maximum of the list. -/
def maxPick (l : List ℕ) (_ : ℕ → Bool) : ℕ := l.foldr max 0 + 1

theorem le_foldr_max (l : List ℕ) : ∀ x ∈ l, x ≤ l.foldr max 0 := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons a l ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih x hx) (le_max_right _ _)

theorem maxPick_fresh (l : List ℕ) (j : ℕ → Bool) : maxPick l j ∉ l := fun hm =>
  absurd (le_foldr_max l _ hm) (by unfold maxPick; omega)

def maxRRule : RRule := ⟨maxPick, maxPick_fresh⟩

def maxKRule : KRule := ⟨maxPick, maxPick_fresh⟩

def noMa : ℕ → Bool := fun _ => false

/-- handout, two signs, lose all, handout, sign, restore, sign. -/
def rotTrace : List KOp :=
  [.handout noMa, .sign 1 [], .sign 1 [], .lose (fun _ => false), .handout noMa, .sign 2 [],
   .restore (fun _ => 0) (fun _ => []) noMa, .sign 2 []]

def rotTracePre : List KOp := rotTrace.take 7

#guard (rrun 4 4 maxPick rotTrace).issued = [(1, 0), (1, 1), (2, 0)]
#guard (rrun 4 4 maxPick rotTrace).issued.Nodup
#guard (rrun 4 4 maxPick rotTrace).issued = (rrun 4 4 maxPick rotTracePre).issued
#guard (rrun 4 4 maxPick rotTrace).locked

theorem rotTrace_issued : (rrun 4 4 maxPick rotTrace).issued = [(1, 0), (1, 1), (2, 0)] := by decide

/-- Non-vacuous: the trace issues something, and all of it before the restore. -/
theorem rotTrace_nonvacuous :
    (rrun 4 4 maxPick rotTrace).issued ≠ [] ∧
    (rrun 4 4 maxPick rotTrace).issued = (rrun 4 4 maxPick rotTracePre).issued := by
  refine ⟨by rw [rotTrace_issued]; simp, by decide⟩

example : (rrun 4 4 maxRRule.pick rotTrace).issued.Nodup := rot_key_leaves_nodup 4 4 maxRRule rotTrace

/-- Counter-trace ops. -/
def reopenTrace : List KOp :=
  [.handout noMa, .sign 1 [], .lose (fun _ => false), .handout noMa, .sign 1 [1]]

#guard (krun 4 4 maxKRule.pick reopenTrace).issued = [(1, 0), (1, 0)]
#guard !(krun 4 4 maxKRule.pick reopenTrace).issued.Nodup

/-- On the earlier key-cap rule (rule C) `krun` (freshness against `seen`, no `listed`), losing a journal lets the same key reopen
at next = 0 and issue (1, 0) twice.  The trace signs key 1 without funding it, so it is OUTSIDE `SignDeep`: it refutes
only the "freshness alone" wording of `key_leaves_nodup`. -/
theorem keycap_reopen_dup : ¬ (krun 4 4 maxKRule.pick reopenTrace).issued.Nodup := by decide

end Wallet.PQ
