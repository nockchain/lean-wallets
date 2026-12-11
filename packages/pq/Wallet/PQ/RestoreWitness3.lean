/-
  Wallet.PQ.RestoreWitness3 — witness for `KeyCap`.

  GOOD trace: the epoch rule with block size 4 (h = 3, K = 2), 3 restores, 1 `lose`, a handout-free run with signs
  and a confirm.  `SignDeep` and `KViewHonest` hold (proved), so `key_leaves_nodup` applies.  3 blocks (0, 1, 2) are
  visited, not 2: each fresh key lands in the first block with no seen key.

  MUTATION CHECK: the rule `pick = W + 21` (W = the largest seen key within the gap-20 scan reach, i.e. ≤ 20) on the
  following trace (fund 0, seed-only restore, sign on fresh key 21, lose all, seed-only restore) issues (21, 0) twice, AND
  on that same trace `SignDeep` and `KViewHonest` hold, so `fresh_unseen` is the only failing premise.
-/
import Wallet.PQ.KeyCap
set_option autoImplicit false

namespace Wallet.PQ.RestoreWitness3

open Wallet.PQ

def ma : ℕ → Bool := fun _ => false
def m : List UInt8 := []

def R4 : KRule := epochRuleB 4 (by decide)

/-- restore 1 (seed-only) opens key 0; sign twice; confirm leaf 0; restore 2 (journal kept, scan sees [0]) opens
key 4 (block 1); sign on 4; lose everything; restore 3 (seed-only) opens key 8 (block 2); sign twice. -/
def goodOps : List KOp :=
  [.restore (fun _ => 0) (fun _ => []) ma, .fund 0, .sign 0 m, .sign 0 m, .confirm 0 [0],
   .restore (fun _ => 0) (fun k => if k = 0 then [0] else []) ma,
   .fund 4, .sign 4 m, .lose (fun _ => false),
   .restore (fun _ => 0) (fun _ => []) ma, .fund 8, .sign 8 m, .sign 8 m]

theorem good_signDeep : SignDeep goodOps := by
  simp [SignDeep, SignDeepFrom, goodOps, KOp.SignOk, KOp.seen']

theorem good_viewHonest : KViewHonest 3 2 R4.pick KState.init goodOps := by
  simp [goodOps, KViewHonest, KOp.HonestAt, KState.step, KState.init, freshOpen, CState.step, CState.init,
    Function.update_apply, R4, epochRuleB, epochBlock, m, ma, chainNext, List.range_succ, List.find?_append,
    List.find?_cons, List.all_cons, List.all_nil]

example : (krun 3 2 R4.pick goodOps).issued.Nodup :=
  key_leaves_nodup 3 2 R4 goodOps good_signDeep good_viewHonest

#guard (krun 3 2 R4.pick goodOps).issued = [(0, 0), (0, 1), (4, 0), (8, 0), (8, 1)]

/-! ## Second good trace: a sign after a stale restore of the same key, and a handout -/

/-- MA-1 predicate rejecting only slot (block 2, i = 0): the handout slot `i` is chosen through `ma`. -/
def maSlot : ℕ → Bool := fun x => x == 8

/-- restore 1 opens key 0; sign twice (leaves 0, 1); STALE restore of key 0 (`d 0 = 0` < the journal's next 2, scan
empty) which also opens key 4; fund 4, sign 4; confirm [0, 1]; sign on key 0 AFTER the stale restore (leaf 2); a
`handout` with `maSlot` opens key 9 (block 2, slot 0 rejected so slot 1); fund 9, sign 9. -/
def good2Ops : List KOp :=
  [.restore (fun _ => 0) (fun _ => []) ma, .fund 0, .sign 0 m, .sign 0 m,
   .restore (fun _ => 0) (fun _ => []) ma,
   .fund 4, .sign 4 m, .confirm 0 [0, 1], .sign 0 m,
   .handout maSlot, .fund 9, .sign 9 m]

theorem good2_signDeep : SignDeep good2Ops := by
  simp [SignDeep, SignDeepFrom, good2Ops, KOp.SignOk, KOp.seen']

theorem good2_viewHonest : KViewHonest 3 2 R4.pick KState.init good2Ops := by
  simp [good2Ops, KViewHonest, KOp.HonestAt, KState.step, KState.init, freshOpen, CState.step, CState.init,
    Function.update_apply, R4, epochRuleB, epochBlock, m, ma, maSlot, chainNext, List.range_succ,
    List.find?_append, List.find?_cons, List.all_cons, List.all_nil]

example : (krun 3 2 R4.pick good2Ops).issued.Nodup :=
  key_leaves_nodup 3 2 R4 good2Ops good2_signDeep good2_viewHonest

#guard (krun 3 2 R4.pick good2Ops).issued = [(0, 0), (0, 1), (4, 0), (0, 2), (9, 0)]
#guard (krun 3 2 R4.pick good2Ops).issued.Nodup

/-! ## The mutation check: the `W + 21` rule -/

/-- `W + 21` where `W` is the largest seen key inside the scan reach (idx ≤ 20): a key beyond the reach is
invisible to a seed-only restore, so the rule re-picks it. -/
def badPick : KPick := fun s _ => (s.filter (· ≤ 20)).foldr max 0 + 21

theorem badPick_not_fresh : ¬ ∀ s j, badPick s j ∉ s := by
  intro h
  exact h [21, 0] ma (by simp [badPick])

/-- Fund 0, seed-only restore (opens 21), fund + sign on 21, lose all, seed-only restore (opens 21 again), sign. -/
def x1Ops : List KOp :=
  [.fund 0, .restore (fun _ => 0) (fun _ => []) ma, .fund 21, .sign 21 m, .lose (fun _ => false),
   .restore (fun _ => 0) (fun _ => []) ma, .sign 21 m]

theorem x1_signDeep : SignDeep x1Ops := by
  simp [SignDeep, SignDeepFrom, x1Ops, KOp.SignOk, KOp.seen']

theorem x1_viewHonest : KViewHonest 3 2 badPick KState.init x1Ops := by
  simp [x1Ops, KViewHonest, KOp.HonestAt, KState.step, KState.init, freshOpen, CState.step, CState.init,
    badPick, m, chainNext]

#guard (krun 3 2 badPick x1Ops).issued = [(21, 0), (21, 0)]
#guard !(krun 3 2 badPick x1Ops).issued.Nodup

end Wallet.PQ.RestoreWitness3
