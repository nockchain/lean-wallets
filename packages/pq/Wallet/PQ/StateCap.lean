/-
  Wallet.PQ.StateCap — the stale-disk restore.

  The wallet does not trust a disk value.  It signs leaf `next` only if `next < 2^h` and
  `next < chainNext conf + K`, where `conf` is the leaf set the wallet has seen confirmed (in-flight cap `K`).
  A restore from an ARBITRARY (stale, lost, even `0`) disk value `d` and a chain scan `onChain` continues at
  `max d (chainNext onChain) + K`.

  Part A (pure): `CState`, `COp`, `CState.step`, `runFrom`, `ViewHonest`, `cap_released_within`, `cap_leaves_nodup`.
  Part B (VCVio): `CapAdversary`, `capImpl`, `capWrap`, `CapViewHonest`, `capWrap_leafDistinct`,
  `lms_euf_cma_cap`, `lms_euf_cma_det_cap`.
-/
import Wallet.PQ.Sec.DetWallet
import Wallet.PQ.Sec.Corollaries2
set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg TweakableHash PRFScheme
open scoped ENNReal

namespace Wallet.PQ

/-! ## Part A: the capped wallet state machine -/

/-- Capped wallet state: `next` the counter, `conf` the leaves the wallet has seen confirmed at depth `≥ D`,
`used` the leaves handed out (and, after a restore, those seen on chain). -/
structure CState where
  next : ℕ
  conf : List ℕ
  used : List ℕ

/-- Operations: sign, the chain view advancing (`confirm l`), and restore from an arbitrary disk value `d` plus
a chain scan. -/
inductive COp
  | sign (m : List UInt8)
  | confirm (l : List ℕ)
  | restoreFrom (d : ℕ) (onChain : List ℕ)

/-- Fresh capped wallet. -/
def CState.init : CState := ⟨0, [], []⟩

/-- One step at tree height `h` with in-flight cap `K`.  `sign` issues `next` iff `next < 2^h` and
`next < chainNext conf + K`, recording it before release; otherwise it refuses. `restoreFrom d onChain` sets
`next := max d (chainNext onChain) + K`; `d` is arbitrary. -/
def CState.step (h K : ℕ) (s : CState) : COp → Option ℕ × CState
  | .sign _ =>
      if s.next < 2 ^ h ∧ s.next < chainNext s.conf + K then
        (some s.next, ⟨s.next + 1, s.conf, s.next :: s.used⟩)
      else (none, s)
  | .confirm l => (none, { s with conf := l ++ s.conf })
  | .restoreFrom d onChain =>
      (none, ⟨max d (chainNext onChain) + K, onChain, onChain ++ s.used⟩)

/-- Run from state `s` with `acc` the leaves issued so far. -/
def CState.runFrom (h K : ℕ) : CState → List ℕ → List COp → CState × List ℕ
  | s, acc, [] => (s, acc)
  | s, acc, op :: ops =>
      let r := s.step h K op
      CState.runFrom h K r.2 (acc ++ r.1.toList) ops

/-- Run from a fresh wallet. -/
def CState.run (h K : ℕ) (ops : List COp) : CState × List ℕ := CState.runFrom h K CState.init [] ops

/-- The view hypothesis (explicit, not provable in Lean): at every `restoreFrom d onChain`, every leaf in the
current `conf` is in `onChain`.  It bundles three assumptions: (1) the chain view is trusted at sign time
and at restore time; (2) there is no reorg deeper than `D`; (3) witnesses stay retrievable (the restore scan
finds every leaf the wallet saw confirmed). -/
def CState.ViewHonest (h K : ℕ) : CState → List COp → Prop
  | _, [] => True
  | s, op :: ops =>
      (match op with
        | .restoreFrom _ onChain => ∀ x ∈ s.conf, x ∈ onChain
        | _ => True) ∧
      CState.ViewHonest h K (s.step h K op).2 ops

theorem chainNext_mono_subset {l1 l2 : List ℕ} (hs : ∀ x ∈ l1, x ∈ l2) : chainNext l1 ≤ chainNext l2 := by
  induction l1 with
  | nil => simp [chainNext]
  | cons a l ih =>
    simp only [chainNext, List.foldr_cons]
    refine max_le (chainNext_gt (hs a (List.mem_cons_self ..))) ?_
    exact ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))

theorem chainNext_append_right (l c : List ℕ) : chainNext c ≤ chainNext (l ++ c) :=
  chainNext_mono_subset (fun x hx => List.mem_append_right _ hx)

/-- Invariant: issued leaves are distinct, below the counter, below `chainNext conf + K`, and below `2^h`. -/
def CInv (h K : ℕ) (s : CState) (acc : List ℕ) : Prop :=
  acc.Nodup ∧ ∀ x ∈ acc, x < s.next ∧ x < chainNext s.conf + K ∧ x < 2 ^ h

/-- Restore-step side condition. -/
def COp.Ok (s : CState) : COp → Prop
  | .restoreFrom _ onChain => ∀ x ∈ s.conf, x ∈ onChain
  | _ => True

theorem cinv_step (h K : ℕ) (s : CState) (acc : List ℕ) (op : COp) (hI : CInv h K s acc) (hr : op.Ok s) :
    CInv h K (s.step h K op).2 (acc ++ (s.step h K op).1.toList) := by
  obtain ⟨hn, hb⟩ := hI
  cases op with
  | sign m =>
    by_cases hc : s.next < 2 ^ h ∧ s.next < chainNext s.conf + K
    · simp only [CState.step, hc, and_self, if_true, Option.toList_some]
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
          exact ⟨Nat.lt_succ_self _, hc.2, hc.1⟩
    · simp only [CState.step, hc, if_false, Option.toList_none, List.append_nil]
      exact ⟨hn, hb⟩
  | confirm l =>
    simp only [CState.step, Option.toList_none, List.append_nil]
    refine ⟨hn, fun x hx => ⟨(hb x hx).1, ?_, (hb x hx).2.2⟩⟩
    exact lt_of_lt_of_le (hb x hx).2.1 (Nat.add_le_add_right (chainNext_append_right l s.conf) _)
  | restoreFrom d oc =>
    simp only [CState.step, Option.toList_none, List.append_nil]
    refine ⟨hn, fun x hx => ⟨?_, ?_, (hb x hx).2.2⟩⟩
    · have h1 : x < chainNext oc + K :=
        lt_of_lt_of_le (hb x hx).2.1 (Nat.add_le_add_right (chainNext_mono_subset hr) _)
      exact lt_of_lt_of_le h1 (Nat.add_le_add_right (le_max_right _ _) _)
    · exact lt_of_lt_of_le (hb x hx).2.1 (Nat.add_le_add_right (chainNext_mono_subset hr) _)

theorem cinv_run (h K : ℕ) (ops : List COp) :
    ∀ (s : CState) (acc : List ℕ), CInv h K s acc → CState.ViewHonest h K s ops →
      CInv h K (CState.runFrom h K s acc ops).1 (CState.runFrom h K s acc ops).2 := by
  induction ops with
  | nil => intro s acc hI _; exact hI
  | cons op ops ih =>
    intro s acc hI hR
    exact ih _ _ (cinv_step h K s acc op hI hR.1) hR.2

/-- **Distinct leaves under a stale restore.**  Under `ViewHonest`, the issued leaves of any run from a fresh
wallet are pairwise distinct (and `< 2^h`), for every disk value `d` at every restore. -/
theorem cap_leaves_nodup (h K : ℕ) (ops : List COp) (hv : CState.ViewHonest h K CState.init ops) :
    (CState.run h K ops).2.Nodup ∧ ∀ x ∈ (CState.run h K ops).2, x < 2 ^ h := by
  have := cinv_run h K ops CState.init [] ⟨List.nodup_nil, by simp⟩ hv
  exact ⟨this.1, fun x hx => (this.2 x hx).2.2⟩

/-- **The cap bound at every restore.**  Under `ViewHonest`, at every `restoreFrom d onChain` reached from state
`s` with `acc` issued so far (a run prefix from a fresh wallet), every issued leaf is on chain or below
`chainNext onChain + K`. -/
theorem cap_released_within (h K : ℕ) (pre : List COp) (d : ℕ) (onChain : List ℕ)
    (rest : List COp)
    (hv : CState.ViewHonest h K CState.init (pre ++ COp.restoreFrom d onChain :: rest)) :
    ∀ x ∈ (CState.run h K pre).2, x ∈ onChain ∨ x < chainNext onChain + K := by
  have key : ∀ (ops : List COp) (s : CState) (acc : List ℕ), CInv h K s acc →
      CState.ViewHonest h K s (ops ++ COp.restoreFrom d onChain :: rest) →
      ∀ x ∈ (CState.runFrom h K s acc ops).2,
        x < chainNext (CState.runFrom h K s acc ops).1.conf + K ∧
        ∀ y ∈ (CState.runFrom h K s acc ops).1.conf, y ∈ onChain := by
    intro ops
    induction ops with
    | nil =>
      intro s acc hI hv
      exact fun x hx => ⟨(hI.2 x hx).2.1, hv.1⟩
    | cons op ops ih =>
      intro s acc hI hv
      exact ih _ _ (cinv_step h K s acc op hI hv.1) hv.2
  intro x hx
  right
  obtain ⟨h1, h2⟩ := key pre CState.init [] ⟨List.nodup_nil, by simp⟩ hv x hx
  exact lt_of_lt_of_le h1 (Nat.add_le_add_right (chainNext_mono_subset h2) _)

/-! ### Executed traces (h = 3, K = 2) -/

private def msg : COp := .sign []

-- a sign beyond the cap is refused: with nothing confirmed, only K = 2 leaves are in flight
#guard (CState.run 3 2 [msg, msg, msg, msg]).2 = [0, 1]
-- the cap lifts when the chain view advances
#guard (CState.run 3 2 [msg, msg, msg, .confirm [0, 1], msg, msg]).2 = [0, 1, 2, 3]
-- seed-only restore (d = 0, empty chain scan) after K = 2 in-flight signs: next = 2, cap blocks until the
-- chain view advances; after the scan sees [0, 1] the wallet continues at 2 (no reuse)
#guard (CState.run 3 2 [msg, msg, .restoreFrom 0 [], msg]).2 = [0, 1]
#guard (CState.run 3 2 [msg, msg, .restoreFrom 0 [], .confirm [0, 1], msg, msg]).2 = [0, 1, 2, 3]
-- confirm leaf 0, 3 signs in flight, seed-only restore whose scan finds [0]: next = 3, no reuse
#guard (CState.run 3 2 [.confirm [0], msg, msg, msg, .restoreFrom 0 [0], .confirm [2], msg]).2 = [0, 1, 2, 3]
#guard ((CState.run 3 2 [.confirm [0], msg, msg, msg, .restoreFrom 0 [0], .confirm [2], msg]).2).Nodup
example : CState.ViewHonest 3 2 CState.init
    [.confirm [0], msg, msg, msg, .restoreFrom 0 [0], .confirm [2], msg] := by
  simp [CState.ViewHonest, CState.step, CState.init, msg, chainNext]
-- the mutation check: confirm [0,1], 4 signs, restore whose scan omits leaf 1 (view not honest), then the view returns:
-- leaf 3 is reused
#guard (CState.run 3 2 [.confirm [0, 1], msg, msg, msg, msg, .restoreFrom 0 [0], .confirm [1], msg]).2
  = [0, 1, 2, 3, 3]
#guard !((CState.run 3 2 [.confirm [0, 1], msg, msg, msg, msg, .restoreFrom 0 [0], .confirm [1], msg]).2).Nodup
example : ¬ CState.ViewHonest 3 2 CState.init
    [.confirm [0, 1], msg, msg, msg, msg, .restoreFrom 0 [0], .confirm [1], msg] := by
  simp [CState.ViewHonest, CState.step, CState.init, msg, chainNext]

/-! ## Part B: the capped wallet in the leaf-distinct game -/

section capgame

variable {n : ℕ} (h : LmsHash n) (P : LmsParams n) (K : ℕ)

/-- A capped-wallet adversary: operations `COp`, answered with `some σ` on a signature and `none` otherwise. -/
structure CapAdversary where
  main (pk : LmsPub n) :
    OracleComp (unifSpec + (COp →ₒ Option (LmsSig n))) (List UInt8 × LmsSig n)

/-- The capped wallet oracle driven by `CState.step`. -/
noncomputable def capImpl :
    QueryImpl (unifSpec + (COp →ₒ Option (LmsSig n)))
      (StateT CState (OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)))) :=
  fun t => match t with
  | .inl t => fun s => do
      let u ← liftM ((unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)).query (.inl t))
      pure (u, s)
  | .inr (.sign m) => fun s =>
      if hc : s.next < 2 ^ P.h ∧ s.next < chainNext s.conf + K then do
        let σ ← liftM ((unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)).query (.inr (⟨s.next, hc.1⟩, m)))
        pure (some σ, (s.step P.h K (.sign m)).2)
      else pure (none, s)
  | .inr (.confirm l) => fun s =>
      (pure ((none : Option (LmsSig n)), (s.step P.h K (.confirm l)).2) :
        OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)) _)
  | .inr (.restoreFrom d oc) => fun s =>
      (pure ((none : Option (LmsSig n)), (s.step P.h K (.restoreFrom d oc)).2) :
        OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)) _)

/-- Admissibility of a query at the wallet state: a `restoreFrom` must see every confirmed leaf on chain. -/
def capCheck : (ℕ ⊕ COp) → CState → Prop
  | .inl _, _ => True
  | .inr op, s => op.Ok s

/-- The wallet state after a query. -/
def capUpd (H K : ℕ) : (ℕ ⊕ COp) → CState → CState
  | .inl _, s => s
  | .inr op, s => (s.step H K op).2

/-- **The view hypothesis on the adversary** (explicit, not provable in Lean; three assumptions: trusted
chain view at sign and restore time, no reorg deeper than `D`, witnesses retrievable): along every path of its
query tree, every `restoreFrom d onChain` has every currently confirmed leaf in `onChain`. -/
def CapViewHonest (A : CapAdversary (n := n)) : Prop :=
  ∀ pk, IsQueryBound (A.main pk) CState.init capCheck (capUpd P.h K)

/-- The leaf-distinct adversary of `lmsAlg` obtained from a capped-wallet adversary. -/
noncomputable def capWrap (A : CapAdversary (n := n)) : UnforgeableAdversary (lmsAlg h P) where
  main pk := do
    let r ← (simulateQ (capImpl P K) (A.main pk)).run CState.init
    pure ((forgedLeaf P r.1.2, r.1.1), r.1.2)

/-- Leaf-list invariant relative to a state. -/
def LInv (_H K : ℕ) (s : CState) (l : List ℕ) : Prop :=
  ∀ x ∈ l, x < s.next ∧ x < chainNext s.conf + K

private theorem capImpl_bound {α : Type} (oa : OracleComp (unifSpec + (COp →ₒ Option (LmsSig n))) α)
    (s : CState) (l : List (Leaf P)) (hl : LInv P.h K s (l.map Fin.val))
    (hb : IsQueryBound oa s capCheck (capUpd P.h K)) :
    IsQueryBound ((simulateQ (capImpl P K) oa).run s) l (leafFresh P) (leafCons P) := by
  induction oa using OracleComp.inductionOn generalizing s l with
  | pure x => simp
  | query_bind t k ih =>
    rw [simulateQ_query_bind, StateT.run_bind]
    rw [isQueryBound_query_bind_iff] at hb
    rcases t with t | op
    · show IsQueryBound ((do
        let u ← liftM ((unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)).query (.inl t))
        pure (u, s)) >>= fun p => (simulateQ (capImpl P K) (k p.1)).run p.2) _ _ _
      rw [bind_assoc]
      simp only [pure_bind]
      rw [isQueryBound_query_bind_iff]
      exact ⟨trivial, fun u => ih u s l hl (hb.2 u)⟩
    · rcases op with m | l' | ⟨d, oc⟩
      · show IsQueryBound ((if hc : s.next < 2 ^ P.h ∧ s.next < chainNext s.conf + K then do
            let σ ← liftM ((unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)).query
              (.inr (⟨s.next, hc.1⟩, m)))
            pure (some σ, (s.step P.h K (.sign m)).2)
          else pure (none, s)) >>= fun p => (simulateQ (capImpl P K) (k p.1)).run p.2) _ _ _
        have hn := hb.2
        by_cases hc : s.next < 2 ^ P.h ∧ s.next < chainNext s.conf + K
        · simp only [hc, and_self, dite_eq_left_of_eq_true, bind_assoc, pure_bind]
          rw [isQueryBound_query_bind_iff]
          refine ⟨?_, fun u => ih _ _ _ ?_ (hn _)⟩
          · show (⟨s.next, hc.1⟩ : Leaf P) ∉ l
            intro hm
            exact absurd (hl _ (List.mem_map_of_mem hm)).1 (lt_irrefl _)
          · intro x hx
            simp only [leafCons, List.map_cons, List.mem_cons] at hx
            simp only [CState.step, hc, and_self, if_true]
            rcases hx with rfl | hx
            · exact ⟨Nat.lt_succ_self _, hc.2⟩
            · exact ⟨Nat.lt_succ_of_lt (hl x hx).1, (hl x hx).2⟩
        · simp only [hc, dite_eq_right_of_eq_false, pure_bind]
          refine ih none s l hl ?_
          simpa [capUpd, CState.step, hc] using hn none
      · show IsQueryBound ((pure (none, (s.step P.h K (.confirm l')).2) :
            OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)) _) >>=
            fun p => (simulateQ (capImpl P K) (k p.1)).run p.2) _ _ _
        rw [pure_bind]
        refine ih none _ l ?_ (hb.2 _)
        intro x hx
        refine ⟨(hl x hx).1, ?_⟩
        simp only [CState.step]
        exact lt_of_lt_of_le (hl x hx).2 (Nat.add_le_add_right (chainNext_append_right l' s.conf) _)
      · show IsQueryBound ((pure (none, (s.step P.h K (.restoreFrom d oc)).2) :
            OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)) _) >>=
            fun p => (simulateQ (capImpl P K) (k p.1)).run p.2) _ _ _
        rw [pure_bind]
        refine ih none _ l ?_ (hb.2 _)
        intro x hx
        have h1 : x < chainNext oc + K :=
          lt_of_lt_of_le (hl x hx).2 (Nat.add_le_add_right (chainNext_mono_subset hb.1) _)
        simp only [CState.step]
        exact ⟨lt_of_lt_of_le h1 (Nat.add_le_add_right (le_max_right _ _) _), h1⟩

/-- **The capped wallet makes every wrapped adversary leaf-distinct**, given the explicit view hypothesis
`CapViewHonest` (for every disk value `d` the adversary supplies at a restore). -/
theorem capWrap_leafDistinct (A : CapAdversary (n := n)) (hA : CapViewHonest P K A) (pk : LmsPub n) :
    LeafDistinct P ((capWrap h P K A).main pk) := by
  have e : (capWrap h P K A).main pk =
      (fun r : (List UInt8 × LmsSig n) × CState => ((forgedLeaf P r.1.2, r.1.1), r.1.2)) <$>
        (simulateQ (capImpl P K) (A.main pk)).run CState.init := by
    simp [capWrap, map_eq_bind_pure_comp]
  unfold LeafDistinct
  rw [e, isQueryBound_map_iff]
  exact capImpl_bound P K _ CState.init [] (by simp [LInv]) (hA pk)

/-- `lms_euf_cma` for the capped wallet (random `C`); only `CapViewHonest` (plus `Valid`, `p ≤ 2^16`). -/
theorem lms_euf_cma_cap (hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16) (A : CapAdversary (n := n))
    (hR : CapViewHonest P K A) :
    unforgeableAdvantage ProbCompRuntime.probComp (capWrap h P K A) ≤
      prfAdvantage (seedPrf h) (Bprf h P (capWrap h P K A)) +
      SM_DT_RTCR_Advantage (Bmsg h P (capWrap h P K A)) +
      SM_DT_TCR_Advantage (Bchain h P (capWrap h P K A)) +
      SM_DT_TCR_Advantage (Bpk h P (capWrap h P K A)) +
      SM_DT_TCR_Advantage (Bleaf h P (capWrap h P K A)) +
      SM_DT_TCR_Advantage (Bintr h P (capWrap h P K A)) +
      ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p,
        (∑ α ∈ Finset.range (P.ots.w - 1), SM_DT_PRE_Advantage (Bpre h P (capWrap h P K A) q i α) +
         ∑ k ∈ Finset.range (P.ots.w - 2), SM_DT_UD_Advantage (Bud h P (capWrap h P K A) q i k)) :=
  lms_euf_cma h P (capWrap h P K A) hP hp16 (capWrap_leafDistinct h P K A hR)

/-- The capped-wallet adversary for `lmsAlgDet` (`toDet` of `capWrap`). -/
noncomputable def capWrapDet (A : CapAdversary (n := n)) : UnforgeableAdversary (lmsAlgDet h P) :=
  toDet h P (capWrap h P K A)

theorem capWrapDet_leafDistinct (A : CapAdversary (n := n)) (hA : CapViewHonest P K A) (pk : LmsPub n) :
    LeafDistinct P ((capWrapDet h P K A).main pk) :=
  capWrap_leafDistinct h P K A hA pk

/-- `lms_euf_cma_det` for the capped wallet (deterministic `C`); only `CapViewHonest` (plus `Valid`, `p ≤ cTag`). -/
theorem lms_euf_cma_det_cap (hP : P.Valid) (hpC : P.ots.p ≤ cTag) (A : CapAdversary (n := n))
    (hR : CapViewHonest P K A) :
    unforgeableAdvantage ProbCompRuntime.probComp (capWrapDet h P K A) ≤
      prfAdvantage (seedPrf h) (BprfDet h P (capWrapDet h P K A)) +
      prfAdvantage (seedPrf h) (BprfWin h P (toRand h P (capWrapDet h P K A))) +
      (prfAdvantage (seedPrf h) (Bprf h P (toRand h P (capWrapDet h P K A))) +
      SM_DT_RTCR_Advantage (Bmsg h P (toRand h P (capWrapDet h P K A))) +
      SM_DT_TCR_Advantage (Bchain h P (toRand h P (capWrapDet h P K A))) +
      SM_DT_TCR_Advantage (Bpk h P (toRand h P (capWrapDet h P K A))) +
      SM_DT_TCR_Advantage (Bleaf h P (toRand h P (capWrapDet h P K A))) +
      SM_DT_TCR_Advantage (Bintr h P (toRand h P (capWrapDet h P K A))) +
      ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p,
        (∑ α ∈ Finset.range (P.ots.w - 1),
            SM_DT_PRE_Advantage (Bpre h P (toRand h P (capWrapDet h P K A)) q i α) +
         ∑ k ∈ Finset.range (P.ots.w - 2),
            SM_DT_UD_Advantage (Bud h P (toRand h P (capWrapDet h P K A)) q i k))) :=
  lms_euf_cma_det h P hP hpC (capWrapDet h P K A) (capWrapDet_leafDistinct h P K A hR)

end capgame

end Wallet.PQ
