import Wallet.Tx.AuthHeadline

/-! # Query bounds through the hybrid (A-level `RomQueryBound`)

The headline `multiKey_cheetahStdRO_le` takes its query hypotheses `hQ` on the per-key
reductions `redMain (Tier3.single cheetahStdRO A i)`.  This file carries an **`A`-level** query
bound through the hybrid:

* `MultiKeyAdversary.RomQueryBound A qH qS`: on every path, for every key vector, `A` makes at most
  `qH` direct hash queries and at most `qS j` signing queries to key `j`, for every `j`.
* `redMain_single_romQueryBound`: then for every `i`, the reduction
  `redMain (Tier3.single cheetahStdRO A i)` meets
  `RomQueryBound (qH + 2 * ∑ j ∈ univ.erase i, qS j) (qS i)`.

The `2` is the hash cost of one simulated `cheetahStdRO.sign` (= `signWith H_RO`: nonce hash, then
challenge hash; `signWith_HRO_isQueryBoundP`); key generation (`keygenN` of the lifted uniform
sampler) issues no hash or signing query (`keygenN_isQueryBoundP_zero`, stated generically over the
scheme so the `ZMod n` sampler is never unfolded); `reduceU` maps signing queries one-to-one and adds
no hash query (`romQueryBound_redMain`).

The generic pieces (`isQueryBoundP_simulateQ_two`, `isQueryBoundP_signIn`,
`hyb_hash_isQueryBoundP`, `hyb_sign_isQueryBoundP`, `single_hash_isQueryBoundP`, `single_sign_isQueryBoundP`)
hold for any scheme over any ambient spec with a per-signature hash cost `c`.
-/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg
open scoped BigOperators

namespace Wallet.Tx.Auth

open Wallet.Tx.Auth.Tier3

/-- Decidability of a predicate on a sum type given componentwise. -/
instance instDecidablePredSumElim {α β : Type} (q : α → Prop) (r : β → Prop) [DecidablePred q]
    [DecidablePred r] : DecidablePred (Sum.elim q r)
  | .inl a => inferInstanceAs (Decidable (q a))
  | .inr b => inferInstanceAs (Decidable (r b))

/-! ## A two-predicate step lemma through `simulateQ` -/

/-- **Two-budget simulation bound.**  If `oa` makes at most `a` `ph`-queries and at most `b`
`po`-queries, and the handler answers a `ph`-query with at most one `q`-query, a `po`-query with at
most `c` `q`-queries and any other query with none, then the simulation makes at most `a + c * b`
`q`-queries. -/
theorem isQueryBoundP_simulateQ_two {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    {ph po : ι → Prop} [DecidablePred ph] [DecidablePred po] {q : ι' → Prop} [DecidablePred q]
    {impl : QueryImpl spec (OracleComp spec')} {α : Type} {oa : OracleComp spec α} {a b c : ℕ}
    (hh : IsQueryBoundP oa ph a) (ho : IsQueryBoundP oa po b)
    (hstep_h : ∀ t, ph t → IsQueryBoundP (impl t) q 1)
    (hstep_o : ∀ t, po t → IsQueryBoundP (impl t) q c)
    (hstep_n : ∀ t, ¬ ph t → ¬ po t → IsQueryBoundP (impl t) q 0) :
    IsQueryBoundP (simulateQ impl oa) q (a + c * b) := by
  induction oa using OracleComp.inductionOn generalizing a b with
  | pure x => simp [simulateQ_pure]
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at hh ho
    simp only [simulateQ_query_bind, OracleQuery.input_query, monadLift_self]
    by_cases h1 : ph t
    · have ha : 0 < a := hh.1.resolve_left (not_not.mpr h1)
      have hrest := fun u => ih u (hh.2 u) (ho.2 u)
      simp only [h1, if_true] at hrest
      refine (isQueryBoundP_bind (hstep_h t h1) fun u _ => hrest u).mono ?_
      have hcb : c * (if po t then b - 1 else b) ≤ c * b :=
        Nat.mul_le_mul_left _ (by split <;> omega)
      omega
    · by_cases h2 : po t
      · have hb : 0 < b := ho.1.resolve_left (not_not.mpr h2)
        have hrest := fun u => ih u (hh.2 u) (ho.2 u)
        simp only [h1, h2, if_true, if_false] at hrest
        refine (isQueryBoundP_bind (hstep_o t h2) fun u _ => hrest u).mono ?_
        have hcb : c * (b - 1) + c = c * b := by
          rw [Nat.mul_sub_one]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right c hb)
        omega
      · have hrest := fun u => ih u (hh.2 u) (ho.2 u)
        simp only [h1, h2, if_false] at hrest
        exact (isQueryBoundP_bind (hstep_n t h1 h2) fun u _ => hrest u).mono (by omega)

/-! ## Multi-key query predicates and the A-level bound -/

section Preds

variable {ι : Type} {spec : OracleSpec ι} {M S : Type} {N : ℕ}

/-- A multi-key adversary's signing query to a key in `s`. -/
def signIn (s : Finset (Fin N)) : (spec + MKSpec N M S).Domain → Prop
  | .inr x => x.1 ∈ s
  | .inl _ => False

instance (s : Finset (Fin N)) : DecidablePred (signIn (spec := spec) (M := M) (S := S) s) := by
  rintro (_ | _) <;> simp only [signIn] <;> infer_instance

/-- A multi-key adversary's signing query to key `j`. -/
def signTo (j : Fin N) : (spec + MKSpec N M S).Domain → Prop
  | .inr x => x.1 = j
  | .inl _ => False

instance (j : Fin N) : DecidablePred (signTo (spec := spec) (M := M) (S := S) j) := by
  rintro (_ | _) <;> simp only [signTo] <;> infer_instance

/-- Per-key signing budgets add up over a set of keys. -/
theorem isQueryBoundP_signIn {α : Type} (oa : OracleComp (spec + MKSpec N M S) α)
    (qS : Fin N → ℕ)
    (h : ∀ j, IsQueryBoundP oa (signTo (spec := spec) (M := M) (S := S) j) (qS j))
    (s : Finset (Fin N)) :
    IsQueryBoundP oa (signIn (spec := spec) (M := M) (S := S) s) (∑ j ∈ s, qS j) := by
  induction s using Finset.induction_on with
  | empty =>
    refine (isQueryBoundP_false oa 0).of_imp ?_
    rintro (_ | _) ht <;> simp [signIn] at ht
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    refine ((h j).or ih).of_imp ?_
    rintro (_ | ⟨k, m⟩) ht
    · exact ht.elim
    · simp only [signIn, Finset.mem_insert] at ht
      rcases ht with ht | ht
      · exact Or.inl ht
      · exact Or.inr ht

end Preds

/-- A multi-key adversary's direct hash query in the random oracle model. -/
def MKHashQuery {ιh : Type} {hs : OracleSpec ιh} {M S : Type} {N : ℕ} :
    ((unifSpec + hs) + MKSpec N M S).Domain → Prop
  | .inl (.inr _) => True
  | _ => False

instance {ιh : Type} {hs : OracleSpec ιh} {M S : Type} {N : ℕ} :
    DecidablePred (MKHashQuery (hs := hs) (M := M) (S := S) (N := N)) := by
  rintro ((_ | _) | _) <;> simp only [MKHashQuery] <;> infer_instance

/-- **A-level query bound** of a multi-key adversary in the random oracle model: for every key
vector, on every path, at most `qH` direct hash queries and, for every key `j`, at most `qS j`
signing queries to key `j`. -/
def MultiKeyAdversary.RomQueryBound {ιh : Type} {hs : OracleSpec ιh} {M PK SK S : Type} {N : ℕ}
    {alg : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S}
    (A : MultiKeyAdversary alg N) (qH : ℕ) (qS : Fin N → ℕ) : Prop :=
  ∀ pks, IsQueryBoundP (A.main pks) (MKHashQuery (hs := hs) (M := M) (S := S)) qH ∧
    ∀ j, IsQueryBoundP (A.main pks) (signTo (spec := unifSpec + hs) (M := M) (S := S) j) (qS j)

/-! ## Generic hybrid bounds -/

section Generic

variable {ι : Type} {spec : OracleSpec ι} {M PK SK S : Type}

/-- Lifting an ambient computation into `spec + T` keeps its left-summand query bound. -/
theorem isQueryBoundP_liftM_inl {τ : Type} {T : OracleSpec τ} (q : ι → Prop) [DecidablePred q]
    (r : τ → Prop) [DecidablePred r] {α : Type} (x : OracleComp spec α) (n : ℕ)
    (h : IsQueryBoundP x q n) :
    IsQueryBoundP (liftM x : OracleComp (spec + T) α) (Sum.elim q r) n := by
  induction x using OracleComp.inductionOn generalizing n with
  | pure a => simp
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    simp only [liftM_bind]
    exact (isQueryBoundP_query_bind_iff (spec := spec + T) (Sum.elim q r) (.inl t) _ _).2
      ⟨h.1, fun u => ih u _ (h.2 u)⟩

/-- `keygenN` makes no `q`-query when one key generation makes none (generic in the scheme: the
key sampler is never unfolded). -/
theorem keygenN_isQueryBoundP_zero (alg : SignatureAlg (OracleComp spec) M PK SK S)
    (q : ι → Prop) [DecidablePred q] (hkg : IsQueryBoundP alg.keygen q 0) :
    ∀ n, IsQueryBoundP (keygenN alg n) q 0
  | 0 => by simp [keygenN]
  | n + 1 => by
    rw [keygenN]
    exact isQueryBoundP_bind_zero _ _ hkg fun _ =>
      isQueryBoundP_bind_zero _ _ (keygenN_isQueryBoundP_zero alg q hkg n) fun _ => by simp

/-- **Hash queries of the hybrid simulation**: direct hash queries are forwarded one-to-one, and a
signing query to a key the simulation signs itself (`sko j = some _`, all such `j ∈ s`) costs at most
`c` hash queries. -/
theorem hyb_hash_isQueryBoundP (alg : SignatureAlg (OracleComp spec) M PK SK S)
    (q : ι → Prop) [DecidablePred q] (c : ℕ)
    (hsign : ∀ pk sk m, IsQueryBoundP (alg.sign pk sk m) q c) {N : ℕ} (pks : Fin N → PK)
    (sko : Fin N → Option SK) (s : Finset (Fin N)) (hs : ∀ j, sko j ≠ none → j ∈ s)
    {α : Type} (oa : OracleComp (spec + MKSpec N M S) α) (a b : ℕ)
    (ha : IsQueryBoundP oa (Sum.elim q fun _ => False) a)
    (hb : IsQueryBoundP oa (signIn (spec := spec) (M := M) (S := S) s) b) :
    IsQueryBoundP (simulateQ (hybImpl alg pks sko) oa)
      (Sum.elim q fun _ => False : (spec + (M →ₒ S)).Domain → Prop) (a + c * b) := by
  refine isQueryBoundP_simulateQ_two ha hb ?_ ?_ ?_
  · rintro (t | x) ht
    · exact (isQueryBoundP_query_iff (spec := spec + (M →ₒ S)) _ (.inl t) 1).2 fun _ => Nat.one_pos
    · exact ht.elim
  · rintro (t | ⟨j, m⟩) ht
    · exact ht.elim
    · rcases hj : sko j with _ | sk
      · simp only [hybImpl, hj]
        exact (isQueryBoundP_query_iff (spec := spec + (M →ₒ S)) _ (.inr m) c).2 fun h => h.elim
      · simp only [hybImpl, hj]
        exact isQueryBoundP_liftM_inl q _ _ c (hsign _ _ _)
  · rintro (t | ⟨j, m⟩) h1 h2
    · exact (isQueryBoundP_query_iff (spec := spec + (M →ₒ S)) _ (.inl t) 0).2 fun h => (h1 h).elim
    · have hj : sko j = none := by
        by_contra hne
        exact h2 (hs j hne)
      simp only [hybImpl, hj]
      exact (isQueryBoundP_query_iff (spec := spec + (M →ₒ S)) _ (.inr m) 0).2 fun h => h.elim

/-- **Signing queries of the hybrid simulation**: only the queries to keys with `sko j = none`
reach the reduction's signing oracle, one-to-one. -/
theorem hyb_sign_isQueryBoundP (alg : SignatureAlg (OracleComp spec) M PK SK S) {N : ℕ}
    (pks : Fin N → PK) (sko : Fin N → Option SK) (i : Fin N) (hi : ∀ j, sko j = none → j = i)
    {α : Type} (oa : OracleComp (spec + MKSpec N M S) α) (n : ℕ)
    (h : IsQueryBoundP oa (signTo (spec := spec) (M := M) (S := S) i) n) :
    IsQueryBoundP (simulateQ (hybImpl alg pks sko) oa)
      (Sum.elim (fun _ => False) fun _ => True : (spec + (M →ₒ S)).Domain → Prop) n := by
  refine h.simulateQ_of_step ?_ ?_
  · rintro (t | ⟨j, m⟩) ht
    · exact ht.elim
    · rcases hj : sko j with _ | sk
      · simp only [hybImpl, hj]
        exact (isQueryBoundP_query_iff (spec := spec + (M →ₒ S)) _ (.inr m) 1).2
          fun _ => Nat.one_pos
      · simp only [hybImpl, hj]
        exact (isQueryBoundP_liftM_inl _ _ _ 0 (isQueryBoundP_false _ 0)).mono (Nat.zero_le _)
  · rintro (t | ⟨j, m⟩) ht
    · exact (isQueryBoundP_query_iff (spec := spec + (M →ₒ S)) _ (.inl t) 0).2 fun h => h.elim
    · rcases hj : sko j with _ | sk
      · exact (ht (hi j hj)).elim
      · simp only [hybImpl, hj]
        exact isQueryBoundP_liftM_inl _ _ _ 0 (isQueryBoundP_false _ 0)

/-- **Hash queries of `single alg A i`**: `A`'s direct hash queries plus at most `c` per signing
query to a key `j ≠ i` (simulated with the secret key); key generation issues none. -/
theorem single_hash_isQueryBoundP (alg : SignatureAlg (OracleComp spec) M PK SK S)
    (q : ι → Prop) [DecidablePred q] (c : ℕ) (hkg : IsQueryBoundP alg.keygen q 0)
    (hsign : ∀ pk sk m, IsQueryBoundP (alg.sign pk sk m) q c) {n : ℕ}
    (A : MultiKeyAdversary alg (n + 1)) (i : Fin (n + 1)) (qH : ℕ) (qS : Fin (n + 1) → ℕ)
    (hH : ∀ pks, IsQueryBoundP (A.main pks) (Sum.elim q fun _ => False) qH)
    (hS : ∀ pks j, IsQueryBoundP (A.main pks) (signTo (spec := spec) (M := M) (S := S) j) (qS j))
    (pk : PK) :
    IsQueryBoundP ((single alg A i).main pk)
      (Sum.elim q fun _ => False : (spec + (M →ₒ S)).Domain → Prop)
      (qH + c * ∑ j ∈ Finset.univ.erase i, qS j) := by
  unfold single
  dsimp only
  rw [← Nat.zero_add (qH + c * ∑ j ∈ Finset.univ.erase i, qS j)]
  refine isQueryBoundP_bind (isQueryBoundP_liftM_inl q _ _ 0
    (keygenN_isQueryBoundP_zero alg q hkg n)) fun ks _ => ?_
  rw [← Nat.add_zero (qH + c * ∑ j ∈ Finset.univ.erase i, qS j)]
  refine isQueryBoundP_bind (hyb_hash_isQueryBoundP alg q c hsign _ _ (Finset.univ.erase i) ?_ _
    _ _ (hH _) (isQueryBoundP_signIn _ qS (hS _) _)) fun _ _ => isQueryBoundP_pure _ _ 0
  intro j hj
  rw [Finset.mem_erase]
  refine ⟨fun h => hj ?_, Finset.mem_univ _⟩
  subst h
  simp

/-- **Signing queries of `single alg A i`**: exactly `A`'s signing queries to key `i`. -/
theorem single_sign_isQueryBoundP (alg : SignatureAlg (OracleComp spec) M PK SK S) {n : ℕ}
    (A : MultiKeyAdversary alg (n + 1)) (i : Fin (n + 1)) (qSi : ℕ)
    (hS : ∀ pks, IsQueryBoundP (A.main pks) (signTo (spec := spec) (M := M) (S := S) i) qSi)
    (pk : PK) :
    IsQueryBoundP ((single alg A i).main pk)
      (Sum.elim (fun _ => False) fun _ => True : (spec + (M →ₒ S)).Domain → Prop) qSi := by
  unfold single
  dsimp only
  rw [← Nat.zero_add qSi]
  refine isQueryBoundP_bind (isQueryBoundP_liftM_inl _ _ _ 0
    (keygenN_isQueryBoundP_zero alg _ (isQueryBoundP_false _ 0) n)) fun ks _ => ?_
  rw [← Nat.add_zero qSi]
  refine isQueryBoundP_bind (hyb_sign_isQueryBoundP alg _ _ i ?_ _ _ (hS _))
    fun _ _ => isQueryBoundP_pure _ _ 0
  intro j hj
  by_contra h
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
  simp [Fin.insertNth_apply_succAbove] at hj

end Generic

/-! ## The executable random-oracle scheme -/

section Cheetah

variable [SampleableType Wallet.Refine.Dig]

/-- The random-oracle hash slot makes one hash query. -/
theorem H_RO_isQueryBoundP (l : List Nat) :
    IsQueryBoundP (H_RO l) (fun t => t.isRight = true) 1 := by
  unfold H_RO
  exact (isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 1).2 fun _ => Nat.one_pos)
    fun _ _ => isQueryBoundP_pure _ _ 0)

/-- `signWith H_RO` makes at most two hash queries (nonce, then challenge). -/
theorem signWith_HRO_isQueryBoundP (sk msg : List Nat) :
    IsQueryBoundP (Wallet.Cheetah.Schnorr.signWith H_RO sk msg) (fun t => t.isRight = true) 2 := by
  unfold Wallet.Cheetah.Schnorr.signWith
  split
  · exact isQueryBoundP_pure _ _ _
  · refine isQueryBoundP_bind (n := 1) (m := 1) (H_RO_isQueryBoundP _) fun d1 _ => ?_
    dsimp only
    split
    · exact isQueryBoundP_pure _ _ _
    · refine (isQueryBoundP_bind (n := 1) (m := 0) (H_RO_isQueryBoundP _) fun d2 _ => ?_)
      split
      · exact isQueryBoundP_pure _ _ _
      · split <;> exact isQueryBoundP_pure _ _ _

/-- One `cheetahStdRO` signature costs at most two hash queries. -/
theorem cheetahStdRO_sign_isQueryBoundP (pk : Wallet.Cheetah.Pt) (sk msg : List Nat) :
    IsQueryBoundP (cheetahStdRO.sign pk sk msg) (fun t => t.isRight = true) 2 := by
  simp only [cheetahStdRO, cheetahStdH, isQueryBoundP_map_iff]
  exact signWith_HRO_isQueryBoundP sk msg

/-- `cheetahStdRO`'s key generation (lifted uniform sampling) makes no hash query. -/
theorem cheetahStdRO_keygen_isQueryBoundP :
    IsQueryBoundP cheetahStdRO.keygen (fun t => t.isRight = true) 0 := by
  simp only [cheetahStdRO, cheetahStdH]
  exact isQueryBoundP_liftM_isRight _

/-- **Per-key bound for `single` (before `reduceU`).**  If `A` meets the A-level bound
`(qH, qS)`, then `single cheetahStdRO A i` makes at most `qH + 2 * ∑_{j ≠ i} qS j` hash queries and
at most `qS i` signing queries. -/
theorem single_romQueryBound {m : ℕ} (A : MultiKeyAdversary cheetahStdRO (m + 1)) (qH : ℕ)
    (qS : Fin (m + 1) → ℕ) (hA : A.RomQueryBound qH qS) (i : Fin (m + 1)) :
    (single cheetahStdRO A i).RomQueryBound (qH + 2 * ∑ j ∈ Finset.univ.erase i, qS j) (qS i) := by
  intro pk
  constructor
  · refine (isQueryBoundP_congr_pred ?_).2 (single_hash_isQueryBoundP cheetahStdRO
      (fun t => t.isRight = true) 2 cheetahStdRO_keygen_isQueryBoundP
      cheetahStdRO_sign_isQueryBoundP A i qH qS
      (fun pks => (isQueryBoundP_congr_pred ?_).1 (hA pks).1) (fun pks j => (hA pks).2 j) pk)
    all_goals rintro ((_ | _) | _) <;> simp [IsHashQuery, MKHashQuery]
  · refine (isQueryBoundP_congr_pred ?_).2
      (single_sign_isQueryBoundP cheetahStdRO A i (qS i) (fun pks => (hA pks).2 i) pk)
    rintro ((_ | _) | _) <;> simp [IsSignQuery]

/-- `redMain` (= `reduceU deployedDetI msgOf pkEnc sigEnc`) preserves both ROM budgets. -/
theorem romQueryBound_redMain (adv : UnforgeableAdversary cheetahStdRO) {qh qs : ℕ}
    (h : adv.RomQueryBound qh qs) :
    (⟨redMain adv⟩ : UnforgeableAdversary deployedDetI).RomQueryBound qh qs := by
  intro key
  obtain ⟨hh, hs⟩ := h (pkEnc.encode key)
  constructor
  · simp only [redMain, SignatureAlg.Wire.reduceU, isQueryBoundP_map_iff]
    apply hh.simulateQ_of_step
    · rintro ((_ | _) | _) ht <;> simp_all [IsHashQuery, SignatureAlg.Wire.signingImpl]
    · rintro ((_ | _) | _) ht <;> simp_all [IsHashQuery, SignatureAlg.Wire.signingImpl]
  · simp only [redMain, SignatureAlg.Wire.reduceU, isQueryBoundP_map_iff]
    apply hs.simulateQ_of_step
    · rintro ((_ | _) | _) ht <;> simp_all [IsSignQuery, SignatureAlg.Wire.signingImpl]
    · rintro ((_ | _) | _) ht <;> simp_all [IsSignQuery, SignatureAlg.Wire.signingImpl]

/-- **A-level query bound through the hybrid.**  If the multi-key adversary `A` makes at
most `qH` direct hash queries and at most `qS j` signing queries to each key `j`, then for every
forgery index `i` the structured reduction `redMain (Tier3.single cheetahStdRO A i)` — the object of
the headline's `hQ` — makes at most `qH + 2 * ∑_{j ≠ i} qS j` hash queries and at most `qS i`
signing queries. -/
theorem redMain_single_romQueryBound {m : ℕ} (A : MultiKeyAdversary cheetahStdRO (m + 1))
    (qH : ℕ) (qS : Fin (m + 1) → ℕ) (hA : A.RomQueryBound qH qS) (i : Fin (m + 1)) :
    (⟨redMain (Tier3.single cheetahStdRO A i)⟩ : UnforgeableAdversary deployedDetI).RomQueryBound
      (qH + 2 * ∑ j ∈ Finset.univ.erase i, qS j) (qS i) :=
  romQueryBound_redMain _ (single_romQueryBound A qH qS hA i)

/-- Uniform form of `redMain_single_romQueryBound`: the hash budget `qH + 2 * ∑_j qS j` serves
every `i` (the shape of the headline's `hQ`, whose `qH` does not depend on `i`). -/
theorem redMain_single_romQueryBound_uniform {m : ℕ} (A : MultiKeyAdversary cheetahStdRO (m + 1))
    (qH : ℕ) (qS : Fin (m + 1) → ℕ) (hA : A.RomQueryBound qH qS) (i : Fin (m + 1)) :
    (⟨redMain (Tier3.single cheetahStdRO A i)⟩ : UnforgeableAdversary deployedDetI).RomQueryBound
      (qH + 2 * ∑ j, qS j) (qS i) := by
  intro pk
  obtain ⟨h1, h2⟩ := redMain_single_romQueryBound A qH qS hA i pk
  refine ⟨h1.mono ?_, h2⟩
  have := Finset.sum_le_sum_of_subset (f := qS) (Finset.erase_subset i Finset.univ)
  omega

end Cheetah

/-! The corollary is stated at the uniform digest sampler found by instance search, as the
headline is. -/

/-- **Headline under the A-level query bound** (first conjunct of `multiKey_cheetahStdRO_le`,
with `hQ` discharged by `redMain_single_romQueryBound_uniform` at `qH' = qH + 2 * ∑_j qS j`). -/
theorem multiKey_cheetahStdRO_le_of_A {m : ℕ} (A : MultiKeyAdversary cheetahStdRO (m + 1))
    (qH : ℕ) (qS : Fin (m + 1) → ℕ) (hA : A.RomQueryBound qH qS)
    (hforge : ∀ i k, ∀ x ∈ support ((Tier3.single cheetahStdRO A i).main k), Canon x.1)
    (hquery : ∀ i k, AllQueriesSatisfy ((Tier3.single cheetahStdRO A i).main k)
      (Sum.elim (fun _ => True) Canon))
    (hD : ∀ i pk, Wallet.Refine.NonceShared.SignDistinct (redMain (Tier3.single cheetahStdRO A i) pk)) :
    multiKeyAdvantage (ProbCompRuntime.rom (List (Fin Wallet.Cheetah.p) →ₒ Wallet.Refine.Dig)) A ≤
      ∑ i, tier1Term (redMain (Tier3.single cheetahStdRO A i)) (qS i) +
        ((m : ENNReal) + 1) / (Wallet.Cheetah.Curve.n : ENNReal) +
        (9 * (∑ i, (qS i : ENNReal)) + 6 * (m + 1) * ((qH + 2 * ∑ j, qS j : ℕ) : ENNReal)) /
          (Wallet.Cheetah.p : ENNReal) ^ 4 :=
  (multiKey_cheetahStdRO_le A (qH + 2 * ∑ j, qS j) qS hforge hquery
    (redMain_single_romQueryBound_uniform A qH qS hA) hD).1

end Wallet.Tx.Auth

#print axioms Wallet.Tx.Auth.single_romQueryBound
#print axioms Wallet.Tx.Auth.redMain_single_romQueryBound
#print axioms Wallet.Tx.Auth.redMain_single_romQueryBound_uniform
#print axioms Wallet.Tx.Auth.multiKey_cheetahStdRO_le_of_A
