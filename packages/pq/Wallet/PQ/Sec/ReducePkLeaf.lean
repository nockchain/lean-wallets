/-
  Wallet.PQ.Sec.ReducePkLeaf — `Bpk` (SM-DT-TCR at the OTS public-key hash `pkTH`) and `Bleaf` (at the
  leaf hash `leafTH`).  Choose phase: sample `SEED`, obtain every honest chain top (and for `Bleaf` every OTS public key)
  through the COLLECTION oracle (chain steps and `pblc` tweaks), then commit the honest value as the CHALLENGE target at
  `(.pblc q)` resp. `(.leaf (2^h+q))`.  Forge phase: run `A` once, output the extracted witness.
-/
import Wallet.PQ.Sec.ReduceGen
set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg TweakableHash
open scoped ENNReal

namespace Wallet.PQ

section pk
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

/-- Honest chain tops of leaf `q`. -/
def pkTops (I : Ident) (seed : Dig n) (q : ℕ) : List (Dig n) :=
  (List.range P.ots.p).map fun i => h.chain I q i 0 (P.ots.w - 1) (h.prf I seed q i)

def pkTgt (I : Ident) (seed : Dig n) (q : ℕ) : LmsTweak × List (Dig n) := (.pblc q, pkTops h P I seed q)

def pkTgts (I : Ident) (seed : Dig n) : List (LmsTweak × List (Dig n)) :=
  (List.range (2 ^ P.h)).map (pkTgt h P I seed)

/-- Per-leaf step of `Bpk`. -/
noncomputable def pkStep (seed : Dig n) (q : ℕ) : OracleComp (GSpec h h.pkTH (2 ^ P.h)) Unit := do
  let tops ← cTopsL h h.pkTH (2 ^ P.h) P seed q (List.range P.ots.p)
  let _ ← gChal h h.pkTH (2 ^ P.h) (.pblc q) tops
  pure ()

private def ChPk : LmsTweak → Prop := fun t => ∃ r, t = .pblc r

theorem pkStep_ok (I : Ident) (seed : Dig n) (q : ℕ) (done : List ℕ) (tws : List LmsTweak) (hn : q ∉ done)
    (hl : done.length < 2 ^ P.h) (htws : ∀ t ∈ tws, ¬ ChPk t) :
    ∃ extra : List LmsTweak, (∀ t ∈ extra, ¬ ChPk t) ∧
      (simulateQ (SM_DT_TCR_oracles (mkProb h h.pkTH (2 ^ P.h)) I) (pkStep h P seed q)).run
          (done.map (pkTgt h P I seed), tws) =
        pure ((), (done.map (pkTgt h P I seed) ++ [pkTgt h P I seed q], tws ++ extra)) := by
  have hc : ∀ q i j, ¬ ChPk (.chain q i j) := by
    rintro q i j ⟨r, hr⟩; cases hr
  have hCh : ∀ e ∈ done.map (pkTgt h P I seed), ChPk e.1 := by
    intro e he
    obtain ⟨q', _, rfl⟩ := List.mem_map.1 he
    exact ⟨q', rfl⟩
  obtain ⟨e1, he1, hr1⟩ := cTopsL_run h h.pkTH (2 ^ P.h) P ChPk hc I seed q (List.range P.ots.p)
    (done.map (pkTgt h P I seed)) tws hCh
  have hf : TweakFresh Prod.fst (done.map (pkTgt h P I seed)) (tws ++ e1) (LmsTweak.pblc q) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨e, he, he'⟩
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 he
      have : q' = q := by simpa [pkTgt] using he'
      exact hn (this ▸ hq')
    · intro hm
      rcases List.mem_append.1 hm with hm | hm
      · exact htws _ hm ⟨q, rfl⟩
      · exact he1 _ hm ⟨q, rfl⟩
  simp only [pkStep, simulateQ_bind, StateT.run_bind]
  rw [hr1]
  simp only [pure_bind]
  rw [gChal_run h h.pkTH (2 ^ P.h) I _ _ _ _ (by simpa using hl) hf]
  refine ⟨e1, he1, ?_⟩
  simp [pkTgt, pkTops]

theorem pk_choose (I : Ident) (seed : Dig n) :
    ∃ ex : List LmsTweak,
      (simulateQ (SM_DT_TCR_oracles (mkProb h h.pkTH (2 ^ P.h)) I)
        (qLoop h h.pkTH (2 ^ P.h) (pkStep h P seed) (List.range (2 ^ P.h)))).run ([], []) =
        pure ((), (pkTgts h P I seed, ex)) := by
  obtain ⟨ex, _, hr⟩ := qLoop_run h h.pkTH (2 ^ P.h) ChPk I (pkTgt h P I seed) (pkStep h P seed)
    (fun q done tws hn hl ht => pkStep_ok h P I seed q done tws hn hl ht)
    (List.range (2 ^ P.h)) [] [] (by simpa using List.nodup_range) (by simp) (by simp)
  exact ⟨ex, by simpa [pkTgts] using hr⟩

/-- Output of `Bpk`. -/
def pkOut (sk : LmsSec n) (r : Run n P) : ℕ × List (Dig n) :=
  match fwOf h P sk r with
  | some (.pkTcr q ys) => (q, ys)
  | _ => (0, [])

/-- **`Bpk`**. -/
noncomputable def Bpk (A : UnforgeableAdversary (lmsAlg h P)) :
    SM_DT_TCR_Adversary (mkProb h h.pkTH (2 ^ P.h)) :=
  Bgen h P (th := h.pkTH) (N := 2 ^ P.h)
    (fun seed => qLoop h h.pkTH (2 ^ P.h) (pkStep h P seed) (List.range (2 ^ P.h))) (pkOut h P) A

theorem pk_exp_eq (A : UnforgeableAdversary (lmsAlg h P)) :
    SM_DT_TCR_Experiment (Bpk h P A) =
      genBit P (th := h.pkTH) (pkTgts h P) (pkOut h P) <$> G0 h P A :=
  gen_exp_eq h P (th := h.pkTH) (N := 2 ^ P.h) rfl _ (pkOut h P) (pkTgts h P) (pk_choose h P) A

theorem pkTcrWinPr_le (hP : P.Valid) (A : UnforgeableAdversary (lmsAlg h P))
    (hA : ∀ pk, LeafDistinct P (A.main pk)) :
    pkTcrWinPr h P A ≤ SM_DT_TCR_Advantage (Bpk h P A) := by
  have e : SM_DT_TCR_Advantage (Bpk h P A) =
      Pr{let z ← G0 h P A}[genBit P (th := h.pkTH) (pkTgts h P) (pkOut h P) z = true] := by
    rw [SM_DT_TCR_Advantage, pk_exp_eq h P A, prEvent_eq_evalDist_decide]
    simp [map_eq_bind_pure_comp]
  rw [e]
  unfold pkTcrWinPr
  refine prEvent_mono_of_support _ _ _ fun z hz hzz => ?_
  obtain ⟨⟨q, ys, hf⟩, hwin⟩ := hzz
  have hv := findWitness_sound h P z.sk _ _ _ _ hf
  obtain ⟨hne, hK⟩ := hv
  have hq : q = z.run.1.2.q :=
    fwCands_pkTcr_q h P z.sk _ _ _ q ys (List.mem_of_find?_eq_some hf)
  have hq2 : q < 2 ^ P.h := by rw [hq]; exact win_q_lt h P hP A hA z hz hwin
  unfold genBit
  rw [show pkOut h P z.sk z.run = (q, ys) by
    unfold pkOut; rw [show fwOf h P z.sk z.run = some (LmsWitness.pkTcr q ys) from hf]]
  have hg : (pkTgts h P z.sk.I z.sk.seed)[q]? = some (pkTgt h P z.sk.I z.sk.seed q) := by
    simp [pkTgts, List.getElem?_map, hq2]
  rw [hg]
  exact decide_eq_true ⟨hne, hK⟩

end pk

section leaf
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

def leafTgt (I : Ident) (seed : Dig n) (q : ℕ) : LmsTweak × Dig n :=
  (.leaf (2 ^ P.h + q), P.ots.pubKey h I seed q)

def leafTgts (I : Ident) (seed : Dig n) : List (LmsTweak × Dig n) :=
  (List.range (2 ^ P.h)).map (leafTgt h P I seed)

noncomputable def leafStep (seed : Dig n) (q : ℕ) : OracleComp (GSpec h h.leafTH (2 ^ P.h)) Unit := do
  let K ← cKpk h h.leafTH (2 ^ P.h) P seed q
  let _ ← gChal h h.leafTH (2 ^ P.h) (.leaf (2 ^ P.h + q)) K
  pure ()

private def ChLeaf : LmsTweak → Prop := fun t => ∃ r, t = .leaf r

theorem leafStep_ok (I : Ident) (seed : Dig n) (q : ℕ) (done : List ℕ) (tws : List LmsTweak) (hn : q ∉ done)
    (hl : done.length < 2 ^ P.h) (htws : ∀ t ∈ tws, ¬ ChLeaf t) :
    ∃ extra : List LmsTweak, (∀ t ∈ extra, ¬ ChLeaf t) ∧
      (simulateQ (SM_DT_TCR_oracles (mkProb h h.leafTH (2 ^ P.h)) I) (leafStep h P seed q)).run
          (done.map (leafTgt h P I seed), tws) =
        pure ((), (done.map (leafTgt h P I seed) ++ [leafTgt h P I seed q], tws ++ extra)) := by
  have hc : ∀ q i j, ¬ ChLeaf (.chain q i j) := by
    rintro q i j ⟨r, hr⟩; cases hr
  have hp : ∀ q, ¬ ChLeaf (.pblc q) := by
    rintro q ⟨r, hr⟩; cases hr
  have hCh : ∀ e ∈ done.map (leafTgt h P I seed), ChLeaf e.1 := by
    intro e he
    obtain ⟨q', _, rfl⟩ := List.mem_map.1 he
    exact ⟨_, rfl⟩
  obtain ⟨e1, he1, hr1⟩ := cKpk_run h h.leafTH (2 ^ P.h) P ChLeaf hc hp I seed q
    (done.map (leafTgt h P I seed)) tws hCh
  have hf : TweakFresh Prod.fst (done.map (leafTgt h P I seed)) (tws ++ e1) (LmsTweak.leaf (2 ^ P.h + q)) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨e, he, he'⟩
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 he
      have : q' = q := by simpa [leafTgt] using he'
      exact hn (this ▸ hq')
    · intro hm
      rcases List.mem_append.1 hm with hm | hm
      · exact htws _ hm ⟨_, rfl⟩
      · exact he1 _ hm ⟨_, rfl⟩
  simp only [leafStep, simulateQ_bind, StateT.run_bind]
  rw [hr1]
  simp only [pure_bind]
  rw [gChal_run h h.leafTH (2 ^ P.h) I _ _ _ _ (by simpa using hl) hf]
  refine ⟨e1, he1, ?_⟩
  simp [leafTgt]

theorem leaf_choose (I : Ident) (seed : Dig n) :
    ∃ ex : List LmsTweak,
      (simulateQ (SM_DT_TCR_oracles (mkProb h h.leafTH (2 ^ P.h)) I)
        (qLoop h h.leafTH (2 ^ P.h) (leafStep h P seed) (List.range (2 ^ P.h)))).run ([], []) =
        pure ((), (leafTgts h P I seed, ex)) := by
  obtain ⟨ex, _, hr⟩ := qLoop_run h h.leafTH (2 ^ P.h) ChLeaf I (leafTgt h P I seed) (leafStep h P seed)
    (fun q done tws hn hl ht => leafStep_ok h P I seed q done tws hn hl ht)
    (List.range (2 ^ P.h)) [] [] (by simpa using List.nodup_range) (by simp) (by simp)
  exact ⟨ex, by simpa [leafTgts] using hr⟩

def leafOut (sk : LmsSec n) (r : Run n P) : ℕ × Dig n :=
  match fwOf h P sk r with
  | some (.leafTcr q K) => (q, K)
  | _ => (0, Dig.zero n)

/-- **`Bleaf`**. -/
noncomputable def Bleaf (A : UnforgeableAdversary (lmsAlg h P)) :
    SM_DT_TCR_Adversary (mkProb h h.leafTH (2 ^ P.h)) :=
  Bgen h P (th := h.leafTH) (N := 2 ^ P.h)
    (fun seed => qLoop h h.leafTH (2 ^ P.h) (leafStep h P seed) (List.range (2 ^ P.h))) (leafOut h P) A

theorem leaf_exp_eq (A : UnforgeableAdversary (lmsAlg h P)) :
    SM_DT_TCR_Experiment (Bleaf h P A) =
      genBit P (th := h.leafTH) (leafTgts h P) (leafOut h P) <$> G0 h P A :=
  gen_exp_eq h P (th := h.leafTH) (N := 2 ^ P.h) rfl _ (leafOut h P) (leafTgts h P) (leaf_choose h P) A

theorem leafTcrWinPr_le (hP : P.Valid) (A : UnforgeableAdversary (lmsAlg h P))
    (hA : ∀ pk, LeafDistinct P (A.main pk)) :
    leafTcrWinPr h P A ≤ SM_DT_TCR_Advantage (Bleaf h P A) := by
  have e : SM_DT_TCR_Advantage (Bleaf h P A) =
      Pr{let z ← G0 h P A}[genBit P (th := h.leafTH) (leafTgts h P) (leafOut h P) z = true] := by
    rw [SM_DT_TCR_Advantage, leaf_exp_eq h P A, prEvent_eq_evalDist_decide]
    simp [map_eq_bind_pure_comp]
  rw [e]
  unfold leafTcrWinPr
  refine prEvent_mono_of_support _ _ _ fun z hz hzz => ?_
  obtain ⟨⟨q, K, hf⟩, hwin⟩ := hzz
  have hv := findWitness_sound h P z.sk _ _ _ _ hf
  obtain ⟨hne, hK⟩ := hv
  have hq : q = z.run.1.2.q :=
    fwCands_leafTcr_q h P z.sk _ _ _ q K (List.mem_of_find?_eq_some hf)
  have hq2 : q < 2 ^ P.h := by rw [hq]; exact win_q_lt h P hP A hA z hz hwin
  unfold genBit
  rw [show leafOut h P z.sk z.run = (q, K) by
    unfold leafOut; rw [show fwOf h P z.sk z.run = some (LmsWitness.leafTcr q K) from hf]]
  have hg : (leafTgts h P z.sk.I z.sk.seed)[q]? = some (leafTgt h P z.sk.I z.sk.seed q) := by
    simp [leafTgts, List.getElem?_map, hq2]
  rw [hg]
  exact decide_eq_true ⟨hne, hK⟩

end leaf
end Wallet.PQ
