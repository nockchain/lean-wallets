/-
  Wallet.PQ.RotCap — the ROT kernel row.

  MODELLED.  Rule ROT over the KeyCap op language `KOp`: after any `restore` of the seed the LMS signer never signs
  again for that seed (`locked`); a restore picks and opens no key; fresh keys are opened only by `handout`, and the
  handed-out key is picked fresh w.r.t. a `listed` set that `lose` does NOT clear (so a key whose journal was lost is
  never reopened at next = 0).  Per-key runs use the existing `CState.step` / `CInv`.

  ROWS.
  1. `rot_no_sign_after_restore`: after a restore, the issued list no longer changes.  Label: model of the rule;
     host conformance executed only.  True by construction.
  2. `rot_key_leaves_nodup`: the issued (key, leaf) list is Nodup under ONLY the handout freshness hypothesis
     (`RRule.fresh`): no SignDeep, no view honesty, no chain hypothesis.  This is the kernel form of
     (a listed idx is never re-created).

  OUTSIDE the theorem (named, not kernel facts here): host-generated entropy, no rollback or copy of a live
  directory (no hand edit of wallet.state, one process per directory), fail-closed (a missing or corrupt state file
  reads as locked), persist-before-release.  `listed` is modelled as local, never-cleared state; that the host
  persists it is a host obligation (it rests on the no-rollback assumption and fail-closed).  Restoring only into an empty directory
  (refuse on an existing state file, never weaken a lock) is HOST-ONLY: the model's `restore` locks the state in place,
  which is a sound abstraction (the old directory carrying on is a trace with no restore).  Simplifications versus KeyCap: no `seen`/chain view at all;
  `sign`/`confirm` on a journal-less key are no-ops.  ℕ and List only.
-/
import Wallet.PQ.KeyCap
set_option autoImplicit false

namespace Wallet.PQ

/-- ROT state: per-key journals, the never-cleared listed set, the restore lock, issued (key, leaf) pairs. -/
structure RState where
  jr : ℕ → Option CState
  listed : List ℕ
  locked : Bool
  issued : List (ℕ × ℕ)

def RState.init : RState := ⟨fun _ => none, [], false, []⟩

/-- Handout rule: the picked key is never listed. -/
structure RRule where
  pick : List ℕ → (ℕ → Bool) → ℕ
  fresh : ∀ l j, pick l j ∉ l

/-- One ROT step. -/
def RState.step (h K : ℕ) (pick : List ℕ → (ℕ → Bool) → ℕ) (s : RState) : KOp → RState
  | .fund _ => s
  | .sign k m =>
      if s.locked then s else
      match s.jr k with
      | none => s
      | some c =>
          { s with jr := Function.update s.jr k (some (c.step h K (.sign m)).2),
                   issued := s.issued ++ ((c.step h K (.sign m)).1.toList.map fun l => (k, l)) }
  | .confirm k l =>
      match s.jr k with
      | none => s
      | some c => { s with jr := Function.update s.jr k (some (c.step h K (.confirm l)).2) }
  | .lose keep => { s with jr := fun k => if keep k then s.jr k else none }
  | .restore _ _ _ => { s with locked := true }
  | .handout ma =>
      if s.locked then s else
      let f := pick s.listed ma
      { s with jr := Function.update s.jr f (some CState.init), listed := f :: s.listed }

def rrunFrom (h K : ℕ) (pick : List ℕ → (ℕ → Bool) → ℕ) : RState → List KOp → RState
  | s, [] => s
  | s, op :: ops => rrunFrom h K pick (s.step h K pick op) ops

/-- Run from the empty state. -/
def rrun (h K : ℕ) (pick : List ℕ → (ℕ → Bool) → ℕ) (ops : List KOp) : RState :=
  rrunFrom h K pick RState.init ops

/-- The ROT invariant. -/
structure RInv (h K : ℕ) (s : RState) : Prop where
  nodup : s.issued.Nodup
  unlisted : ∀ k, k ∉ s.listed → leavesOf k s.issued = []
  key : ∀ k c, s.jr k = some c → k ∈ s.listed ∧ CInv h K c (leavesOf k s.issued)

theorem RInv.init (h K : ℕ) : RInv h K RState.init :=
  ⟨List.nodup_nil, fun _ _ => rfl, fun k c hc => by simp [RState.init] at hc⟩

theorem rinv_step (h K : ℕ) (pick : List ℕ → (ℕ → Bool) → ℕ) (hR : ∀ l j, pick l j ∉ l)
    (s : RState) (op : KOp) (hI : RInv h K s) : RInv h K (s.step h K pick op) := by
  cases op with
  | fund k => exact hI
  | restore d oc ma => exact ⟨hI.nodup, hI.unlisted, hI.key⟩
  | lose keep =>
    refine ⟨hI.nodup, hI.unlisted, fun k c hc => ?_⟩
    simp only [RState.step] at hc
    by_cases hk : keep k
    · rw [if_pos hk] at hc; exact hI.key k c hc
    · rw [if_neg hk] at hc; cases hc
  | confirm k l =>
    cases hj : s.jr k with
    | none => simpa [RState.step, hj] using hI
    | some c =>
      have hk0 := hI.key k c hj
      have hci := cinv_step h K c (leavesOf k s.issued) (.confirm l) hk0.2 trivial
      simp only [CState.step, Option.toList_none, List.append_nil] at hci
      have e : s.step h K pick (.confirm k l) =
          { s with jr := Function.update s.jr k (some (c.step h K (.confirm l)).2) } := by
        simp [RState.step, hj]
      rw [e]
      refine ⟨hI.nodup, hI.unlisted, fun k' c' hc' => ?_⟩
      by_cases hk : k' = k
      · subst hk
        have hc'' : c' = (c.step h K (.confirm l)).2 := by
          simp only [Function.update_self] at hc'; exact (Option.some.inj hc').symm
        subst hc''
        exact ⟨hk0.1, by simpa [CState.step] using hci⟩
      · have hc2 : s.jr k' = some c' := by
          have := hc'; simp only [] at this
          rwa [Function.update_of_ne hk] at this
        exact hI.key k' c' hc2
  | sign k m =>
    by_cases hl : s.locked = true
    · simpa [RState.step, hl] using hI
    cases hj : s.jr k with
    | none => simpa [RState.step, hj, hl] using hI
    | some c =>
      have hk0 := hI.key k c hj
      have hci := cinv_step h K c (leavesOf k s.issued) (.sign m) hk0.2 trivial
      have e : s.step h K pick (.sign k m) =
          { s with jr := Function.update s.jr k (some (c.step h K (.sign m)).2),
                   issued := s.issued ++ ((c.step h K (.sign m)).1.toList.map fun l => (k, l)) } := by
        simp [RState.step, hj, hl]
      rw [e]
      refine ⟨?_, ?_, ?_⟩
      · by_cases hc : c.next < 2 ^ h ∧ c.next < chainNext c.conf + K
        · simp only [CState.step, hc, and_self, if_true, Option.toList_some, List.map_cons, List.map_nil]
          rw [List.nodup_append]
          refine ⟨hI.nodup, List.nodup_singleton _, ?_⟩
          intro a ha b hb hab
          simp only [List.mem_singleton] at hb
          subst hb; subst hab
          exact absurd (hk0.2.2 c.next (mem_leavesOf ha)).1 (lt_irrefl _)
        · simp only [CState.step, hc, if_false, Option.toList_none, List.map_nil, List.append_nil]
          exact hI.nodup
      · intro k' hk'
        have hne : k' ≠ k := fun e => hk' (e ▸ hk0.1)
        simp only [leavesOf_append_map, if_neg hne, List.append_nil]
        exact hI.unlisted k' hk'
      · intro k' c' hc'
        simp only [leavesOf_append_map]
        by_cases hk : k' = k
        · subst hk
          have hc'' : c' = (c.step h K (.sign m)).2 := by
            simp only [Function.update_self] at hc'; exact (Option.some.inj hc').symm
          subst hc''
          exact ⟨hk0.1, by simpa using hci⟩
        · have hc2 : s.jr k' = some c' := by
            have := hc'; simp only [] at this
            rwa [Function.update_of_ne hk] at this
          simp only [if_neg hk, List.append_nil]
          exact hI.key k' c' hc2
  | handout ma =>
    by_cases hl : s.locked = true
    · simpa [RState.step, hl] using hI
    have e : s.step h K pick (.handout ma) =
        { s with jr := Function.update s.jr (pick s.listed ma) (some CState.init),
                 listed := pick s.listed ma :: s.listed } := by
      simp [RState.step, hl]
    rw [e]
    have hf : leavesOf (pick s.listed ma) s.issued = [] := hI.unlisted _ (hR s.listed ma)
    refine ⟨hI.nodup, fun k hk => hI.unlisted k (fun hm => hk (List.mem_cons_of_mem _ hm)), ?_⟩
    intro k c hc
    by_cases hk : k = pick s.listed ma
    · subst hk
      simp only [Function.update_self] at hc
      cases hc
      exact ⟨List.mem_cons_self .., by rw [hf]; exact ⟨List.nodup_nil, by simp⟩⟩
    · have hc2 : s.jr k = some c := by
        have := hc; simp only [] at this
        rwa [Function.update_of_ne hk] at this
      exact ⟨List.mem_cons_of_mem _ (hI.key k c hc2).1, (hI.key k c hc2).2⟩

theorem rinv_run (h K : ℕ) (pick : List ℕ → (ℕ → Bool) → ℕ) (hR : ∀ l j, pick l j ∉ l) (ops : List KOp) :
    ∀ s : RState, RInv h K s → RInv h K (rrunFrom h K pick s ops) := by
  induction ops with
  | nil => intro s hI; exact hI
  | cons op ops ih => intro s hI; exact ih _ (rinv_step h K pick hR s op hI)

/-- **Row 2.**  The issued (key, leaf) list is Nodup with only the handout freshness hypothesis. -/
theorem rot_key_leaves_nodup (h K : ℕ) (R : RRule) (ops : List KOp) :
    (rrun h K R.pick ops).issued.Nodup :=
  (rinv_run h K R.pick R.fresh ops RState.init (RInv.init h K)).nodup

theorem rrunFrom_append (h K : ℕ) (pick : List ℕ → (ℕ → Bool) → ℕ) (xs ys : List KOp) (s : RState) :
    rrunFrom h K pick s (xs ++ ys) = rrunFrom h K pick (rrunFrom h K pick s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih _

/-- After a restore the state is locked and stays locked. -/
theorem rrunFrom_locked (h K : ℕ) (pick : List ℕ → (ℕ → Bool) → ℕ) (ops : List KOp) :
    ∀ s : RState, s.locked = true →
      (rrunFrom h K pick s ops).locked = true ∧ (rrunFrom h K pick s ops).issued = s.issued := by
  induction ops with
  | nil => intro s hs; exact ⟨hs, rfl⟩
  | cons op ops ih =>
    intro s hs
    have hstep : (s.step h K pick op).locked = true ∧ (s.step h K pick op).issued = s.issued := by
      cases op with
      | fund k => exact ⟨hs, rfl⟩
      | sign k m => simp [RState.step, hs]
      | confirm k l => simp only [RState.step]; cases s.jr k <;> exact ⟨hs, rfl⟩
      | lose keep => exact ⟨hs, rfl⟩
      | restore d oc ma => exact ⟨rfl, rfl⟩
      | handout ma => simp [RState.step, hs]
    have := ih _ hstep.1
    exact ⟨this.1, this.2.trans hstep.2⟩

/-- **Row 1.**  Model of the rule; host conformance executed only.  After a restore nothing more is issued. -/
theorem rot_no_sign_after_restore (h K : ℕ) (pick : List ℕ → (ℕ → Bool) → ℕ) (pre post : List KOp)
    (d : ℕ → ℕ) (oc : ℕ → List ℕ) (ma : ℕ → Bool) :
    (rrun h K pick (pre ++ KOp.restore d oc ma :: post)).issued = (rrun h K pick pre).issued := by
  unfold rrun
  rw [rrunFrom_append]
  exact (rrunFrom_locked h K pick post _ rfl).2

end Wallet.PQ
