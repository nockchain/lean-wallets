import Wallet.PQ.State
set_option autoImplicit false

/-!
# the wallet state machine wired into the leaf-distinct game

(a) `counterImpl` (a bare `StateT ℕ` counter) is the `WState` machine restricted to `sign` operations.
(b) A restore-aware adversary (`WalletAdversary`: it interleaves `flush`, `restore onChain gap` and signing requests) is
answered by `walletImpl`, driven by `WState.step`.  The storage discipline is an explicit hypothesis on the adversary,
`WalletReleased`: along every path of its query tree, every `restore` satisfies the `ReleasedWithin` clause for the
state and the leaves issued so far.  Under it the wrapped adversary is `LeafDistinct`.
-/

open OracleComp OracleSpec SignatureAlg

namespace Wallet.PQ

section stategame

variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

/-- A restore-aware adversary: operations `WOp` (the message of `sign` is chosen by the adversary), answered with
`some σ` for a successful signature and `none` otherwise. -/
structure WalletAdversary where
  main (pk : LmsPub n) :
    OracleComp (unifSpec + (WOp →ₒ Option (LmsSig n))) (List UInt8 × LmsSig n)

/-- The wallet oracle driven by `WState.step`. -/
noncomputable def walletImpl :
    QueryImpl (unifSpec + (WOp →ₒ Option (LmsSig n)))
      (StateT WState (OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)))) :=
  fun t => match t with
  | .inl t => fun s => do
      let u ← liftM ((unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)).query (.inl t))
      pure (u, s)
  | .inr (.sign m) => fun s =>
      if hc : s.next < 2 ^ P.h then do
        let σ ← liftM ((unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)).query (.inr (⟨s.next, hc⟩, m)))
        pure (some σ, (s.step P.h (.sign m)).2)
      else pure (none, s)
  | .inr .flush => fun s =>
      (pure ((none : Option (LmsSig n)), (s.step P.h .flush).2) :
        OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)) _)
  | .inr (.restore oc g) => fun s =>
      (pure ((none : Option (LmsSig n)), (s.step P.h (.restore oc g)).2) :
        OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)) _)

/-- (a) The counter is the wallet state machine on signing requests: running `walletImpl` on a `sign` request
from a state `s` and forgetting everything but the counter is the bare counter step from `s.next`. -/
theorem counterImpl_eq_walletImpl_sign (m : List UInt8) (s : WState) :
    (fun p : Option (LmsSig n) × WState => (p.1, p.2.next)) <$> (walletImpl P (.inr (.sign m))).run s =
      (counterImpl P (.inr m)).run s.next := by
  by_cases hc : s.next < 2 ^ P.h
  · simp [walletImpl, counterImpl, StateT.run, hc, WState.step]
  · simp [walletImpl, counterImpl, StateT.run, hc]

/-- (a) The leaves issued by `k` consecutive signing requests from a wallet with counter `c` are exactly the
counter values `c, c+1, …`, capped at `2^h`: this is what the bare counter hands out. -/
theorem runFrom_replicate_sign (H : ℕ) (m : List UInt8) (k : ℕ) :
    ∀ (c d : ℕ) (u acc : List ℕ),
      (WState.runFrom H ⟨c, d, u⟩ acc (List.replicate k (.sign m))).2 =
        acc ++ List.range' c (min k (2 ^ H - c)) := by
  induction k with
  | zero => intro c d u acc; simp [WState.runFrom]
  | succ k ih =>
    intro c d u acc
    by_cases hc : c < 2 ^ H
    · rw [List.replicate_succ]
      simp only [WState.runFrom, WState.step, hc, if_true, Option.toList_some]
      rw [ih]
      have : min (k + 1) (2 ^ H - c) = min k (2 ^ H - (c + 1)) + 1 := by omega
      rw [this, List.range'_succ]
      simp
    · have h0 : 2 ^ H - c = 0 := by omega
      rw [List.replicate_succ]
      simp only [WState.runFrom, WState.step, hc, if_false, Option.toList_none, List.append_nil]
      rw [ih]
      simp [h0]

/-- (a) Issued leaves of a signs-only run from a fresh wallet: `range (min k 2^h)`, the sequence the bare counter
issues from `0`. -/
theorem issuedLeaves_replicate_sign (H : ℕ) (m : List UInt8) (k : ℕ) :
    issuedLeaves (WState.run H (List.replicate k (.sign m))) = List.range (min k (2 ^ H)) := by
  unfold issuedLeaves WState.run WState.init
  rw [runFrom_replicate_sign]
  simp [List.range_eq_range']

/-! ### (b) the restore-aware game -/

/-- Admissibility of a query at the (state, issued leaves) summary: a `restore` must satisfy the `ReleasedWithin`
clause. -/
def relCheck : (ℕ ⊕ WOp) → WState × List ℕ → Prop
  | .inl _, _ => True
  | .inr (.restore oc g), p => ∀ x ∈ p.2, x < p.1.disk ∨ x ∈ oc ∨ x < p.1.disk + g
  | .inr (.sign _), _ => True
  | .inr .flush, _ => True

/-- The (state, issued leaves) summary after a query. -/
def relUpd (H : ℕ) : (ℕ ⊕ WOp) → WState × List ℕ → WState × List ℕ
  | .inl _, p => p
  | .inr op, p => ((p.1.step H op).2, p.2 ++ (p.1.step H op).1.toList)

/-- **The storage hypothesis on the adversary** (explicit, not provable in Lean): for every public key and every
path of the adversary's query tree, every `restore` it issues satisfies `ReleasedWithin`'s clause for the wallet
state and the leaves issued so far on that path. -/
def WalletReleased (A : WalletAdversary (n := n)) : Prop :=
  ∀ pk, IsQueryBound (A.main pk) (WState.init, ([] : List ℕ)) relCheck (relUpd P.h)

/-- The leaf-distinct adversary of `lmsAlg` obtained from a restore-aware adversary. -/
noncomputable def walletWrap (A : WalletAdversary (n := n)) : UnforgeableAdversary (lmsAlg h P) where
  main pk := do
    let r ← (simulateQ (walletImpl P) (A.main pk)).run WState.init
    pure ((forgedLeaf P r.1.2, r.1.1), r.1.2)

private theorem walletImpl_bound {α : Type} (oa : OracleComp (unifSpec + (WOp →ₒ Option (LmsSig n))) α)
    (s : WState) (acc : List ℕ) (l : List (Leaf P)) (hI : Inv P.h s acc) (hl : ∀ q ∈ l, q.val ∈ acc)
    (hb : IsQueryBound oa (s, acc) relCheck (relUpd P.h)) :
    IsQueryBound ((simulateQ (walletImpl P) oa).run s) l (leafFresh P) (leafCons P) := by
  induction oa using OracleComp.inductionOn generalizing s acc l with
  | pure x => simp
  | query_bind t k ih =>
    rw [simulateQ_query_bind, StateT.run_bind]
    rw [isQueryBound_query_bind_iff] at hb
    rcases t with t | op
    · show IsQueryBound ((do
        let u ← liftM ((unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)).query (.inl t))
        pure (u, s)) >>= fun p => (simulateQ (walletImpl P) (k p.1)).run p.2) _ _ _
      rw [bind_assoc]
      simp only [pure_bind]
      rw [isQueryBound_query_bind_iff]
      exact ⟨trivial, fun u => ih u s acc l hI hl (hb.2 u)⟩
    · rcases op with m | _ | ⟨oc, g⟩
      · show IsQueryBound ((if hc : s.next < 2 ^ P.h then do
            let σ ← liftM ((unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)).query
              (.inr (⟨s.next, hc⟩, m)))
            pure (some σ, (s.step P.h (.sign m)).2)
          else pure (none, s)) >>= fun p => (simulateQ (walletImpl P) (k p.1)).run p.2) _ _ _
        have hn := hb.2
        by_cases hc : s.next < 2 ^ P.h
        · simp only [hc, dite_cond_eq_true, bind_assoc, pure_bind]
          rw [isQueryBound_query_bind_iff]
          refine ⟨?_, fun u => ih _ _ _ _ ?_ ?_ (hn _)⟩
          · show (⟨s.next, hc⟩ : Leaf P) ∉ l
            intro hm
            exact absurd (hI.2 _ (hl _ hm)).1 (lt_irrefl _)
          · exact inv_step P.h s acc (.sign m) hI trivial
          · intro q hq
            simp only [leafCons, List.mem_cons] at hq
            rcases hq with rfl | hq
            · simp [WState.step, hc]
            · simp [WState.step, hc, hl q hq]
        · simp only [hc, dite_cond_eq_false, not_false_eq_true, pure_bind]
          refine ih none s acc l hI hl ?_
          simpa [relUpd, WState.step, hc] using hn none
      · show IsQueryBound ((pure (none, (s.step P.h .flush).2) :
            OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)) _) >>=
            fun p => (simulateQ (walletImpl P) (k p.1)).run p.2) _ _ _
        rw [pure_bind]
        exact ih none _ _ _ (inv_step P.h s acc .flush hI trivial)
          (by intro q hq; simpa [WState.step] using hl q hq) (hb.2 _)
      · show IsQueryBound ((pure (none, (s.step P.h (.restore oc g)).2) :
            OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)) _) >>=
            fun p => (simulateQ (walletImpl P) (k p.1)).run p.2) _ _ _
        rw [pure_bind]
        exact ih none _ _ _ (inv_step P.h s acc (.restore oc g) hI hb.1)
          (by intro q hq; simpa [WState.step] using hl q hq) (hb.2 _)

/-- **(b) The wallet state machine makes every wrapped restore-aware adversary leaf-distinct**, provided the
adversary satisfies the explicit storage hypothesis `WalletReleased` (every restore it issues is covered by the
`ReleasedWithin` clause). -/
theorem walletWrap_leafDistinct (A : WalletAdversary (n := n)) (hA : WalletReleased P A)
    (pk : LmsPub n) :
    LeafDistinct P ((walletWrap h P A).main pk) := by
  have e : (walletWrap h P A).main pk =
      (fun r : (List UInt8 × LmsSig n) × WState => ((forgedLeaf P r.1.2, r.1.1), r.1.2)) <$>
        (simulateQ (walletImpl P) (A.main pk)).run WState.init := by
    simp [walletWrap, map_eq_bind_pure_comp]
  unfold LeafDistinct
  rw [e, isQueryBound_map_iff]
  exact walletImpl_bound P _ WState.init [] [] ⟨List.nodup_nil, by simp⟩ (by simp) (hA pk)

end stategame

end Wallet.PQ
