/-
  Wallet.PQ.State — the wallet leaf-state machine and the query-discipline
  predicate `LeafDistinct` for `lmsAlg`, plus `counterWrap` (a wallet that picks the leaf by its counter).

  Part A (pure): `WState`, `WOp`, `WState.step`, `runFrom`, `wallet_leaves_nodup`, `wallet_leaves_nodup_restore`.
  Part B (VCVio): `leafFresh`, `leafCons`, `LeafDistinct`, `CounterAdversary`, `counterWrap`,
  `counterWrap_leafDistinct`.
  Lean cannot prove the storage discipline (fsync before release, the gap on restore); `ReleasedWithin` states
  it as the single explicit hypothesis of the restore theorem.
-/
import Wallet.PQ.Alg
set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg

namespace Wallet.PQ

/-! ## Part A: the wallet state machine -/

/-- Wallet leaf state. `next` is the counter used by `sign`; `disk` is the last value flushed to storage;
`used` records the leaves handed out (and, after a restore, those seen on chain). -/
structure WState where
  next : ℕ
  disk : ℕ
  used : List ℕ

/-- Wallet operations: sign a message, flush the counter to storage, or restore from a backup + chain scan. -/
inductive WOp
  | sign (m : List UInt8)
  | flush
  | restore (onChain : List ℕ) (gap : ℕ)

/-- Fresh wallet. -/
def WState.init : WState := ⟨0, 0, []⟩

/-- `max onChain + 1` (0 for an empty list). -/
def chainNext (onChain : List ℕ) : ℕ := onChain.foldr (fun x a => max (x + 1) a) 0

/-- One step at tree height `h`. `sign` records the leaf in the state (counter incremented) BEFORE it is
returned; it refuses (`none`) when `next ≥ 2^h`. `restore` sets `next := max disk (maxOnChain+1) + gap`. -/
def WState.step (h : ℕ) (s : WState) : WOp → Option ℕ × WState
  | .sign _ =>
      if s.next < 2 ^ h then (some s.next, ⟨s.next + 1, s.disk, s.next :: s.used⟩) else (none, s)
  | .flush => (none, { s with disk := s.next })
  | .restore onChain gap =>
      let n := max s.disk (chainNext onChain) + gap
      (none, ⟨n, n, onChain ++ s.used⟩)

/-- Run from state `s` with `acc` the leaves issued so far (oldest first); returns the final state and all
issued leaves. -/
def WState.runFrom (h : ℕ) : WState → List ℕ → List WOp → WState × List ℕ
  | s, acc, [] => (s, acc)
  | s, acc, op :: ops =>
      let r := s.step h op
      WState.runFrom h r.2 (acc ++ r.1.toList) ops

/-- Run from a fresh wallet. -/
def WState.run (h : ℕ) (ops : List WOp) : WState × List ℕ := WState.runFrom h WState.init [] ops

/-- The leaves handed out by a run, in order. -/
def issuedLeaves (r : WState × List ℕ) : List ℕ := r.2

/-- The storage discipline, as an explicit hypothesis on a run: at every `restore`, every leaf released so
far is either persisted (`< disk`), on chain, or among the fewer-than-`gap` leaves released after the last
persist (`< disk + gap`). Lean cannot prove this; it is the fsync/gap engineering claim. -/
def WState.ReleasedWithin (h : ℕ) : WState → List ℕ → List WOp → Prop
  | _, _, [] => True
  | s, acc, op :: ops =>
      (match op with
        | .restore onChain gap => ∀ x ∈ acc, x < s.disk ∨ x ∈ onChain ∨ x < s.disk + gap
        | _ => True) ∧
      WState.ReleasedWithin h (s.step h op).2 (acc ++ (s.step h op).1.toList) ops

/-- The operation is a restore. -/
def WOp.IsRestore : WOp → Prop
  | .restore _ _ => True
  | _ => False

theorem chainNext_gt {x : ℕ} {l : List ℕ} (hx : x ∈ l) : x < chainNext l := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [chainNext, List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    · exact lt_of_lt_of_le (ih hx) (le_max_right _ _)

/-- Invariant: issued leaves are distinct, below the counter and below `2^h`. -/
def Inv (h : ℕ) (s : WState) (acc : List ℕ) : Prop :=
  acc.Nodup ∧ ∀ x ∈ acc, x < s.next ∧ x < 2 ^ h

theorem inv_step (h : ℕ) (s : WState) (acc : List ℕ) (op : WOp) (hI : Inv h s acc)
    (hr : (match op with
        | .restore onChain gap => ∀ x ∈ acc, x < s.disk ∨ x ∈ onChain ∨ x < s.disk + gap
        | _ => True)) :
    Inv h (s.step h op).2 (acc ++ (s.step h op).1.toList) := by
  obtain ⟨hn, hb⟩ := hI
  cases op with
  | sign m =>
    by_cases hc : s.next < 2 ^ h
    · simp only [WState.step, hc, if_true, Option.toList_some]
      refine ⟨?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hn, List.nodup_singleton _, ?_⟩
        intro a ha b hb' hab
        simp only [List.mem_singleton] at hb'
        subst hb'; subst hab
        exact absurd (hb _ ha).1 (lt_irrefl _)
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ⟨Nat.lt_succ_of_lt (hb x hx).1, (hb x hx).2⟩
        · simp only [List.mem_singleton] at hx; subst hx
          exact ⟨Nat.lt_succ_self _, hc⟩
    · simp only [WState.step, hc, if_false, Option.toList_none, List.append_nil]
      exact ⟨hn, hb⟩
  | flush =>
    simp only [WState.step, Option.toList_none, List.append_nil]
    exact ⟨hn, hb⟩
  | restore onChain gap =>
    simp only [WState.step, Option.toList_none, List.append_nil]
    refine ⟨hn, fun x hx => ⟨?_, (hb x hx).2⟩⟩
    rcases hr x hx with h1 | h1 | h1
    · exact lt_of_lt_of_le h1 (le_trans (le_max_left _ _) (Nat.le_add_right _ _))
    · exact lt_of_lt_of_le (chainNext_gt h1) (le_trans (le_max_right _ _) (Nat.le_add_right _ _))
    · exact lt_of_lt_of_le h1 (Nat.add_le_add_right (le_max_left _ _) _)

private theorem inv_run (h : ℕ) (ops : List WOp) :
    ∀ (s : WState) (acc : List ℕ), Inv h s acc → WState.ReleasedWithin h s acc ops →
      (WState.runFrom h s acc ops).2.Nodup ∧ ∀ x ∈ (WState.runFrom h s acc ops).2, x < 2 ^ h := by
  induction ops with
  | nil => intro s acc hI _; exact ⟨hI.1, fun x hx => (hI.2 x hx).2⟩
  | cons op ops ih =>
    intro s acc hI hR
    exact ih _ _ (inv_step h s acc op hI hR.1) hR.2

/-- **Restore version.** Under the explicit storage hypothesis `ReleasedWithin`, the issued leaves are pairwise
distinct (and all `< 2^h`). -/
theorem wallet_leaves_nodup_restore (h : ℕ) (ops : List WOp)
    (hrel : WState.ReleasedWithin h WState.init [] ops) :
    (issuedLeaves (WState.run h ops)).Nodup ∧ ∀ x ∈ issuedLeaves (WState.run h ops), x < 2 ^ h :=
  inv_run h ops WState.init [] ⟨List.nodup_nil, by simp⟩ hrel

private theorem released_of_no_restore (h : ℕ) (ops : List WOp) (hno : ∀ op ∈ ops, ¬ op.IsRestore) :
    ∀ (s : WState) (acc : List ℕ), WState.ReleasedWithin h s acc ops := by
  induction ops with
  | nil => intros; trivial
  | cons op ops ih =>
    intro s acc
    refine ⟨?_, ih (fun o ho => hno o (List.mem_cons_of_mem _ ho)) _ _⟩
    cases op with
    | restore oc g => exact absurd trivial (hno _ (List.mem_cons_self ..))
    | sign m => trivial
    | flush => trivial

/-- **No restore.** With no restore operation, the issued leaves are pairwise distinct and all `< 2^h`
(no hypothesis). -/
theorem wallet_leaves_nodup (h : ℕ) (ops : List WOp) (hno : ∀ op ∈ ops, ¬ op.IsRestore) :
    (issuedLeaves (WState.run h ops)).Nodup ∧ ∀ x ∈ issuedLeaves (WState.run h ops), x < 2 ^ h :=
  wallet_leaves_nodup_restore h ops (released_of_no_restore h ops hno _ _)





/-! ## Part B: the leaf-distinct predicate and the counter wrapper -/

section game

variable {n : ℕ} (P : LmsParams n) {M S : Type}

/-- A signing query `(q, m)` is allowed when leaf `q` was not used before; ambient queries are free. -/
def leafFresh : (ℕ ⊕ (Leaf P × M)) → List (Leaf P) → Prop
  | .inl _, _ => True
  | .inr (q, _), l => q ∉ l

/-- A signing query records its leaf. -/
def leafCons : (ℕ ⊕ (Leaf P × M)) → List (Leaf P) → List (Leaf P)
  | .inl _, l => l
  | .inr (q, _), l => q :: l

/-- **Distinct leaves**: along every path the adversary never asks for a signature at a leaf already used. -/
def LeafDistinct {α : Type} (oa : OracleComp (unifSpec + ((Leaf P × M) →ₒ S)) α) : Prop :=
  IsQueryBound oa ([] : List (Leaf P)) (leafFresh P) (leafCons P)

end game

section wrap

variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

/-- A counter adversary only supplies messages; the wallet chooses the leaf by its counter. The signing
oracle answers `none` once the wallet is exhausted. -/
structure CounterAdversary where
  main (pk : LmsPub n) :
    OracleComp (unifSpec + (List UInt8 →ₒ Option (LmsSig n))) (List UInt8 × LmsSig n)

/-- The wallet: handles a message query by issuing leaf `counter` and incrementing, refusing when
`counter ≥ 2^h`. -/
noncomputable def counterImpl :
    QueryImpl (unifSpec + (List UInt8 →ₒ Option (LmsSig n)))
      (StateT ℕ (OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)))) :=
  fun t => match t with
  | .inl t => fun c => do
      let u ← liftM ((unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)).query (.inl t))
      pure (u, c)
  | .inr m => fun c =>
      if hc : c < 2 ^ P.h then do
        let σ ← liftM ((unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)).query (.inr (⟨c, hc⟩, m)))
        pure (some σ, c + 1)
      else pure (none, c)

/-- Forged leaf: the signature's index if in range, else leaf 0. -/
def forgedLeaf (σ : LmsSig n) : Leaf P :=
  if hq : σ.q < 2 ^ P.h then ⟨σ.q, hq⟩ else ⟨0, Nat.two_pow_pos _⟩

/-- The `UnforgeableAdversary` of `lmsAlg` obtained from a counter adversary by letting the wallet pick leaves. -/
noncomputable def counterWrap (A : CounterAdversary (n := n)) : UnforgeableAdversary (lmsAlg h P) where
  main pk := do
    let r ← (simulateQ (counterImpl P) (A.main pk)).run 0
    pure ((forgedLeaf P r.1.2, r.1.1), r.1.2)

private theorem counterImpl_bound {α : Type} (oa : OracleComp (unifSpec + (List UInt8 →ₒ Option (LmsSig n))) α)
    (c : ℕ) (l : List (Leaf P)) (hl : ∀ q ∈ l, q.val < c) :
    IsQueryBound ((simulateQ (counterImpl P) oa).run c) l (leafFresh P) (leafCons P) := by
  induction oa using OracleComp.inductionOn generalizing c l with
  | pure x => simp
  | query_bind t k ih =>
    rw [simulateQ_query_bind, StateT.run_bind]
    rcases t with t | m
    · show IsQueryBound ((do
        let u ← liftM ((unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)).query (.inl t))
        pure (u, c)) >>= fun p => (simulateQ (counterImpl P) (k p.1)).run p.2) _ _ _
      rw [bind_assoc]
      simp only [pure_bind]
      rw [isQueryBound_query_bind_iff]
      exact ⟨trivial, fun u => ih u c l hl⟩
    · show IsQueryBound ((if hc : c < 2 ^ P.h then do
          let σ ← liftM ((unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)).query (.inr (⟨c, hc⟩, m)))
          pure (some σ, c + 1)
        else pure (none, c)) >>= fun p => (simulateQ (counterImpl P) (k p.1)).run p.2) _ _ _
      by_cases hc : c < 2 ^ P.h
      · simp only [hc, dite_cond_eq_true, bind_assoc, pure_bind]
        rw [isQueryBound_query_bind_iff]
        refine ⟨?_, fun u => ih _ _ _ ?_⟩
        · show (⟨c, hc⟩ : Leaf P) ∉ l
          intro hm; exact absurd (hl _ hm) (lt_irrefl _)
        · intro q hq
          simp only [leafCons, List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (hl q hq)
      · simp only [hc, dite_cond_eq_false, not_false_eq_true, pure_bind]
        exact ih _ _ _ hl

/-- **The wallet's counter makes every wrapped adversary leaf-distinct**: for every public key, the adversary
`counterWrap A` never queries a leaf twice. -/
theorem counterWrap_leafDistinct (A : CounterAdversary (n := n)) (pk : LmsPub n) :
    LeafDistinct P ((counterWrap h P A).main pk) := by
  have e : (counterWrap h P A).main pk =
      (fun r : (List UInt8 × LmsSig n) × ℕ => ((forgedLeaf P r.1.2, r.1.1), r.1.2)) <$>
        (simulateQ (counterImpl P) (A.main pk)).run 0 := by
    simp [counterWrap, map_eq_bind_pure_comp]
  unfold LeafDistinct
  rw [e, isQueryBound_map_iff]
  exact counterImpl_bound P _ 0 [] (by simp)

end wrap

end Wallet.PQ
