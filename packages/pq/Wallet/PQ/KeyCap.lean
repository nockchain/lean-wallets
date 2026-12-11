/-
  Wallet.PQ.KeyCap — the KEY-level no-leaf-reuse theorem.

  `StateCap` proves distinct leaves inside ONE key's run (`cap_leaves_nodup`).  The remaining case is one
  level up: after a restore the host may open a SECOND run of a key (a fresh `CState.init`, next = 0) whose first run
  already released leaves.  This file models many keys, each with a journal `ℕ → Option CState` stepped by the
  existing `CState.step`, a list `seen` of keys with chain use, and the restore/handout rule that opens fresh keys.

  HEADLINE.  `key_leaves_nodup`: rule C gives INV, given E.  In words: if the key a restore (or handout) opens
  is never one with chain use (`KRule.fresh_unseen`, rule C), and E holds (E = `seen` is monotone, and every `sign k`
  happens when `k ∈ seen`, i.e. rule S as a trace hypothesis `SignDeep`), and each key's own run is `ViewHonest`
  (`KViewHonest`), then no (key, leaf) pair is issued twice, across all restores and all lose events.

  OUTSIDE the theorem (named hypotheses, labelled, not kernel facts here): (a) (the wallet's own chain view
  is honest, no reorg ≥ D; it enters through `seen` monotone and `KViewHonest`), (b) (one LMS signer per seed), (c)
  (the journal is honest: fsync, no VM rollback other than `lose`), (d) (the scan is complete on reached idx), (e)
  (the restore view extends every earlier signing view, same network).

  Staleness.  A stale backup of a key's journal is not a separate op here.  It is an earlier state of the same
  key's run, and `restore d` continues it from an ARBITRARY disk value `d k` (that is `COp.restoreFrom (d k) _`, whose
  kernel rows hold for every `d`).  `lose keep` drops journals (absent entries, i.e. a seed-only restore sees none).

  Simplifications of the model: (1) `KViewHonest` is the stepwise form (at every restore, every
  journalled key's `conf ⊆ onChain k`), which is `CState.ViewHonest` of each key's projected run, written over the
  global state so no state-dependent projection is needed; it takes the rule `R` because journal presence depends on
  it.  (2) `retired` is not modelled: retiring only removes keys from signing, it never adds leaves.  (3) the
  per-key Nodup step is not reached through `cap_leaves_nodup` itself but through `CInv` / `cinv_step`, the
  invariant that theorem is built from.  (4) `sign`/`confirm` on a journal-less key are no-ops (the wallet cannot
  sign without a journal).  (5) The MA-1 predicate is a function argument of `pick`.  ℕ and List only.
-/
import Wallet.PQ.StateCap
set_option autoImplicit false

namespace Wallet.PQ

/-- Key-level operations.  Keys are ℕ idx; `ma : ℕ → Bool` is the MA-1 reject predicate (`true` = rejected). -/
inductive KOp
  | fund (k : ℕ)
  | sign (k : ℕ) (m : List UInt8)
  | confirm (k : ℕ) (l : List ℕ)
  | lose (keep : ℕ → Bool)
  | restore (d : ℕ → ℕ) (onChain : ℕ → List ℕ) (ma : ℕ → Bool)
  | handout (ma : ℕ → Bool)

/-- Key-level state: per-key journals, keys with chain use, issued (key, leaf) pairs. -/
structure KState where
  jr : ℕ → Option CState
  seen : List ℕ
  issued : List (ℕ × ℕ)

def KState.init : KState := ⟨fun _ => none, [], []⟩

/-- Rule C, abstracted: the key picked for a fresh open is never one with chain use.  A handout at slot (e, i) is
reachable by encoding `i` in the per-op `ma` predicate (`ma` rejects the slots before `i`, so `pick` lands on it). -/
abbrev KPick := List ℕ → (ℕ → Bool) → ℕ

structure KRule where
  pick : KPick
  fresh_unseen : ∀ s j, pick s j ∉ s

/-- Open `f` at `next = 0` only if it has no journal. -/
def freshOpen (jr : ℕ → Option CState) (f : ℕ) : ℕ → Option CState :=
  if (jr f).isNone then Function.update jr f (some CState.init) else jr

/-- One key-level step. -/
def KState.step (h K : ℕ) (pick : KPick) (s : KState) : KOp → KState
  | .fund k => { s with seen := k :: s.seen }
  | .sign k m =>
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
  | .restore d oc ma =>
      let jr' : ℕ → Option CState := fun k => (s.jr k).map fun c => (c.step h K (.restoreFrom (d k) (oc k))).2
      { s with jr := freshOpen jr' (pick s.seen ma) }
  | .handout ma => { s with jr := freshOpen s.jr (pick s.seen ma) }

def krunFrom (h K : ℕ) (pick : KPick) : KState → List KOp → KState
  | s, [] => s
  | s, op :: ops => krunFrom h K pick (s.step h K pick op) ops

/-- Run from the empty state. -/
def krun (h K : ℕ) (pick : KPick) (ops : List KOp) : KState := krunFrom h K pick KState.init ops

/-- Rule S as a trace hypothesis: every `sign k` happens when `k ∈ seen`. -/
def KOp.SignOk (seen : List ℕ) : KOp → Prop
  | .sign k _ => k ∈ seen
  | _ => True

/-- `seen` after an op (only `fund` changes it). -/
def KOp.seen' (seen : List ℕ) : KOp → List ℕ
  | .fund k => k :: seen
  | _ => seen

def SignDeepFrom : List ℕ → List KOp → Prop
  | _, [] => True
  | seen, op :: ops => op.SignOk seen ∧ SignDeepFrom (op.seen' seen) ops

/-- E: `seen` is monotone (it only grows, by `fund`) and every `sign k` occurs when `k ∈ seen`. -/
def SignDeep (ops : List KOp) : Prop := SignDeepFrom [] ops

/-- Honesty at a restore: every journalled key's confirmed set is in its scan. -/
def KOp.HonestAt (s : KState) : KOp → Prop
  | .restore _ oc _ => ∀ k c, s.jr k = some c → ∀ x ∈ c.conf, x ∈ oc k
  | _ => True

/-- Per key, `CState.ViewHonest` of its projected run, in stepwise form over the global state. -/
def KViewHonest (h K : ℕ) (pick : KPick) : KState → List KOp → Prop
  | _, [] => True
  | s, op :: ops => op.HonestAt s ∧ KViewHonest h K pick (s.step h K pick op) ops

/-- Leaves issued under key `k`. -/
def leavesOf (k : ℕ) (iss : List (ℕ × ℕ)) : List ℕ :=
  iss.filterMap fun p => if p.1 = k then some p.2 else none

theorem leavesOf_append_map (k' k : ℕ) (iss : List (ℕ × ℕ)) (l : List ℕ) :
    leavesOf k' (iss ++ l.map fun x => (k, x)) = leavesOf k' iss ++ (if k' = k then l else []) := by
  induction l using List.reverseRecOn with
  | nil => simp [leavesOf]
  | append_singleton l a _ =>
    by_cases hk : k' = k <;> simp [leavesOf, List.filterMap_append, hk, eq_comm] at *

theorem mem_leavesOf {k n : ℕ} {iss : List (ℕ × ℕ)} (hm : (k, n) ∈ iss) : n ∈ leavesOf k iss := by
  simp only [leavesOf, List.mem_filterMap]
  exact ⟨(k, n), hm, by simp⟩

/-- The key-level invariant. -/
structure KInv (h K : ℕ) (s : KState) : Prop where
  unseen : ∀ k, k ∉ s.seen → leavesOf k s.issued = []
  nodup : s.issued.Nodup
  key : ∀ k c, s.jr k = some c → CInv h K c (leavesOf k s.issued)

theorem KInv.init (h K : ℕ) : KInv h K KState.init :=
  ⟨fun _ _ => rfl, List.nodup_nil, fun k c hc => by simp [KState.init] at hc⟩

theorem freshOpen_key (h K : ℕ) (jr : ℕ → Option CState) (f : ℕ)
    (L : ℕ → List ℕ) (hj : ∀ k c, jr k = some c → CInv h K c (L k)) (hf : L f = []) :
    ∀ k c, freshOpen jr f k = some c → CInv h K c (L k) := by
  intro k c hc
  unfold freshOpen at hc
  by_cases hn : (jr f).isNone
  · rw [if_pos hn] at hc
    by_cases hk : k = f
    · subst hk
      rw [Function.update_self] at hc
      cases hc
      rw [hf]; exact ⟨List.nodup_nil, by simp⟩
    · rw [Function.update_of_ne hk] at hc
      exact hj k c hc
  · rw [if_neg hn] at hc
    exact hj k c hc

theorem KState.step_seen (h K : ℕ) (pick : KPick) (s : KState) (op : KOp) :
    (s.step h K pick op).seen = op.seen' s.seen := by
  cases op with
  | sign k m => simp only [KState.step, KOp.seen']; cases s.jr k <;> rfl
  | confirm k l => simp only [KState.step, KOp.seen']; cases s.jr k <;> rfl
  | fund k => rfl
  | lose keep => rfl
  | restore d oc ma => rfl
  | handout ma => rfl

theorem kinv_step (h K : ℕ) (pick : KPick) (hR : ∀ s j, pick s j ∉ s) (s : KState) (op : KOp) (hI : KInv h K s)
    (hs : op.SignOk s.seen) (hv : op.HonestAt s) : KInv h K (s.step h K pick op) := by
  cases op with
  | fund k =>
    refine ⟨fun k' hk' => hI.unseen k' (fun hm => hk' (List.mem_cons_of_mem _ hm)), hI.nodup, hI.key⟩
  | lose keep =>
    refine ⟨hI.unseen, hI.nodup, fun k c hc => ?_⟩
    simp only [KState.step] at hc
    by_cases hk : keep k
    · rw [if_pos hk] at hc; exact hI.key k c hc
    · rw [if_neg hk] at hc; cases hc
  | confirm k l =>
    cases hj : s.jr k with
    | none => simpa [KState.step, hj] using hI
    | some c =>
      have hci := cinv_step h K c (leavesOf k s.issued) (.confirm l) (hI.key k c hj) trivial
      simp only [CState.step, Option.toList_none, List.append_nil] at hci
      have e : s.step h K pick (.confirm k l) =
          { s with jr := Function.update s.jr k (some (c.step h K (.confirm l)).2) } := by
        simp [KState.step, hj]
      rw [e]
      refine ⟨hI.unseen, hI.nodup, fun k' c' hc' => ?_⟩
      by_cases hk : k' = k
      · subst hk
        have hc'' : c' = (c.step h K (.confirm l)).2 := by
          simp only [Function.update_self] at hc'; exact (Option.some.inj hc').symm
        subst hc''
        simpa [CState.step] using hci
      · have hc2 : s.jr k' = some c' := by
          have := hc'; simp only [] at this
          rwa [Function.update_of_ne hk] at this
        exact hI.key k' c' hc2
  | sign k m =>
    cases hj : s.jr k with
    | none => simpa [KState.step, hj] using hI
    | some c =>
      have hks : k ∈ s.seen := hs
      have hci := cinv_step h K c (leavesOf k s.issued) (.sign m) (hI.key k c hj) trivial
      have hk0 := hI.key k c hj
      have e : s.step h K pick (.sign k m) =
          { s with jr := Function.update s.jr k (some (c.step h K (.sign m)).2),
                   issued := s.issued ++ ((c.step h K (.sign m)).1.toList.map fun l => (k, l)) } := by
        simp [KState.step, hj]
      rw [e]
      refine ⟨?_, ?_, ?_⟩
      · intro k' hk'
        have hne : k' ≠ k := fun e => hk' (e ▸ hks)
        simp only [leavesOf_append_map, if_neg hne, List.append_nil]
        exact hI.unseen k' hk'
      · by_cases hc : c.next < 2 ^ h ∧ c.next < chainNext c.conf + K
        · simp only [CState.step, hc, and_self, if_true, Option.toList_some, List.map_cons, List.map_nil]
          rw [List.nodup_append]
          refine ⟨hI.nodup, List.nodup_singleton _, ?_⟩
          intro a ha b hb hab
          simp only [List.mem_singleton] at hb
          subst hb; subst hab
          exact absurd (hk0.2 c.next (mem_leavesOf ha)).1 (lt_irrefl _)
        · simp only [CState.step, hc, if_false, Option.toList_none, List.map_nil, List.append_nil]
          exact hI.nodup
      · intro k' c' hc'
        simp only [leavesOf_append_map]
        by_cases hk : k' = k
        · subst hk
          have hc'' : c' = (c.step h K (.sign m)).2 := by
            simp only [Function.update_self] at hc'; exact (Option.some.inj hc').symm
          subst hc''
          simpa using hci
        · have hc2 : s.jr k' = some c' := by
            have := hc'; simp only [] at this
            rwa [Function.update_of_ne hk] at this
          simp only [if_neg hk, List.append_nil]
          exact hI.key k' c' hc2
  | handout ma =>
    refine ⟨hI.unseen, hI.nodup, ?_⟩
    simp only [KState.step]
    exact freshOpen_key h K _ _ (fun k => leavesOf k s.issued) hI.key
      (hI.unseen _ (hR s.seen ma))
  | restore d oc ma =>
    refine ⟨hI.unseen, hI.nodup, ?_⟩
    simp only [KState.step]
    refine freshOpen_key h K _ _ (fun k => leavesOf k s.issued) ?_
      (hI.unseen _ (hR s.seen ma))
    intro k c hc
    cases hj : s.jr k with
    | none => simp [hj] at hc
    | some c0 =>
      simp only [hj, Option.map_some] at hc
      cases hc
      have := cinv_step h K c0 (leavesOf k s.issued) (.restoreFrom (d k) (oc k)) (hI.key k c0 hj)
        (hv k c0 hj)
      simpa [CState.step] using this

theorem kinv_run (h K : ℕ) (pick : KPick) (hR : ∀ s j, pick s j ∉ s) (ops : List KOp) :
    ∀ s : KState, KInv h K s → SignDeepFrom s.seen ops → KViewHonest h K pick s ops →
      KInv h K (krunFrom h K pick s ops) := by
  induction ops with
  | nil => intro s hI _ _; exact hI
  | cons op ops ih =>
    intro s hI hS hv
    refine ih _ (kinv_step h K pick hR s op hI hS.1 hv.1) ?_ hv.2
    rw [KState.step_seen]; exact hS.2

/-- **Key-level no-leaf-reuse.**  Rule C (`R.fresh_unseen`) gives INV, given E (`seen` monotone and
`SignDeep`, rule S as a trace hypothesis) and per-key `KViewHonest`: no (key, leaf) pair is issued twice, over every
sequence of funds, signs, confirms, lose events, restores (arbitrary disk values) and handouts.  The hypotheses (a) to (e) named in the file header
are outside this theorem. -/
theorem key_leaves_nodup (h K : ℕ) (R : KRule) (ops : List KOp) (hS : SignDeep ops)
    (hv : KViewHonest h K R.pick KState.init ops) : (krun h K R.pick ops).issued.Nodup :=
  (kinv_run h K R.pick R.fresh_unseen ops KState.init (KInv.init h K) hS hv).nodup

/-- Projection form: the leaves issued under each key `k` are the leaves of a single `CState` journal, and are
pairwise distinct (the per-key statement, `CInv` of that journal). -/
theorem key_projection (h K : ℕ) (R : KRule) (ops : List KOp) (hS : SignDeep ops)
    (hv : KViewHonest h K R.pick KState.init ops) (k : ℕ) (c : CState)
    (hc : (krun h K R.pick ops).jr k = some c) :
    (leavesOf k (krun h K R.pick ops).issued).Nodup ∧
      ∀ x ∈ leavesOf k (krun h K R.pick ops).issued, x < c.next ∧ x < 2 ^ h :=
  let I := kinv_run h K R.pick R.fresh_unseen ops KState.init (KInv.init h K) hS hv
  ⟨(I.key k c hc).1, fun x hx => ⟨((I.key k c hc).2 x hx).1, ((I.key k c hc).2 x hx).2.2⟩⟩

/-! ## The epoch rule -/

/-- Epoch block size (idx = e * B + i). -/
def epochB : ℕ := 2 ^ 16

/-- First block `e ≤ seen.length` with no seen key in it (the search bound suffices: pigeonhole). -/
def epochBlock (B : ℕ) (s : List ℕ) : ℕ :=
  ((List.range (s.length + 1)).find? fun e => s.all fun x => x / B != e).getD 0

theorem epochBlock_free (B : ℕ) (s : List ℕ) : ∀ x ∈ s, x / B ≠ epochBlock B s := by
  unfold epochBlock
  cases hf : (List.range (s.length + 1)).find? (fun e => s.all fun x => x / B != e) with
  | some e =>
    have hp := List.find?_some hf
    intro x hx
    simp only [Option.getD_some]
    simp only [List.all_eq_true, bne_iff_ne, ne_eq] at hp
    exact hp x hx
  | none =>
    exfalso
    rw [List.find?_eq_none] at hf
    have hsub : Finset.range (s.length + 1) ⊆ (s.toFinset).image (· / B) := by
      intro e he
      have := hf e (List.mem_range.mpr (Finset.mem_range.mp he))
      simp only [List.all_eq_true, bne_iff_ne, ne_eq, not_forall, not_not] at this
      obtain ⟨x, hx, hxe⟩ := this
      exact Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hx, hxe⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (s := s.toFinset) (f := (· / B))
    have h3 := List.toFinset_card_le s
    simp only [Finset.card_range] at h1
    omega

/-- Epoch rule with block size `B > 0`: the first non-MA-1-rejected slot of the first block with no seen key.
If every slot of that block is rejected, slot 0 is used (the block is still seen-free, so freshness holds). -/
def epochRuleB (B : ℕ) (hB : 0 < B) : KRule where
  pick s j :=
    epochBlock B s * B + ((List.range B).find? fun i => !j (epochBlock B s * B + i)).getD 0
  fresh_unseen s j := by
    intro hm
    have hlt : ((List.range B).find? fun i => !j (epochBlock B s * B + i)).getD 0 < B := by
      cases hf : (List.range B).find? fun i => !j (epochBlock B s * B + i) with
      | none => simpa using hB
      | some i => simpa using List.mem_range.mp (List.mem_of_find?_eq_some hf)
    apply epochBlock_free B s _ hm
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hlt, zero_add]

/-- The epoch rule at B = 2^16.  This is the FULL-VIEW ideal: it picks from the whole `seen` list.  It is NOT what the
host runs: the host is tied to the abstract `KRule` through rule C's queried-candidate check [executed, host], not to
`epochRule` (the host scans with gap 20). -/
def epochRule : KRule := epochRuleB epochB (by unfold epochB; positivity)

/-- **Row 2.**  The epoch rule opens only keys with no chain use. -/
theorem epochRule_fresh_unseen : ∀ s j, epochRule.pick s j ∉ s := epochRule.fresh_unseen

end Wallet.PQ
