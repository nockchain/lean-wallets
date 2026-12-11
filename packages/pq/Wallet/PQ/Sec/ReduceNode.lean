/-
  Wallet.PQ.Sec.ReduceNode — `Bintr` (SM-DT-TCR at the interior-node hash `intrTH`).  Choose phase: sample
  `SEED`; every leaf value through the COLLECTION oracle (chain steps, `pblc`, `leaf` tweaks); then climb the tree level by
  level, committing every interior node `(z, t)` as a CHALLENGE target at tweak `.intr (2^(h-z)+t)` with message the two
  honest children (answers of the previous level).  Forge phase: run `A` once, output the extracted `nodeTcr` witness.
-/
import Wallet.PQ.Sec.ReducePkLeaf
set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg TweakableHash PerfectMerkleTree
open scoped ENNReal

namespace Wallet.PQ

section node
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

abbrev NS := GSpec h h.intrTH (2 ^ P.h)

noncomputable def cLeafV (seed : Dig n) (q : ℕ) : OracleComp (NS h P) (Dig n) := do
  let K ← cKpk h h.intrTH (2 ^ P.h) P seed q
  let y ← gColl h h.intrTH (2 ^ P.h) .leaf (.leaf (2 ^ P.h + q)) K
  pure (y.getD (Dig.zero n))

noncomputable def cLeaves (seed : Dig n) : List ℕ → OracleComp (NS h P) (List (Dig n))
  | [] => pure []
  | q :: L => do
      let v ← cLeafV h P seed q
      let vs ← cLeaves seed L
      pure (v :: vs)

/-- One level: children two at a time, node index `t`, level `z`. -/
noncomputable def lvlStep (z : ℕ) : ℕ → List (Dig n) → OracleComp (NS h P) (List (Dig n))
  | t, l :: r :: rest => do
      let y ← gChal h h.intrTH (2 ^ P.h) (.intr (2 ^ (P.h - z) + t)) (l, r)
      let ys ← lvlStep z (t + 1) rest
      pure (y.getD (Dig.zero n) :: ys)
  | _, _ => pure []

noncomputable def climb : ℕ → ℕ → List (Dig n) → OracleComp (NS h P) Unit
  | 0, _, _ => pure ()
  | k + 1, z, vs => do
      let ys ← lvlStep h P (z + 1) 0 vs
      climb k (z + 1) ys

noncomputable def nodeProg (seed : Dig n) : OracleComp (NS h P) Unit := do
  let leaves ← cLeaves h P seed (List.range (2 ^ P.h))
  climb h P P.h 0 leaves

def ChIn : LmsTweak → Prop := fun t => ∃ r, t = .intr r

/-! ### Pure side -/

def mr (I : Ident) (seed : Dig n) (z t : ℕ) : Dig n :=
  merkleRoot (P.leafVal h I seed) (P.nodeFn h I) z t

def lvlVals (I : Ident) (seed : Dig n) (z : ℕ) : List (Dig n) :=
  (List.range (2 ^ (P.h - z))).map (mr h P I seed z)

def nodeTg (I : Ident) (seed : Dig n) (z t : ℕ) : LmsTweak × (Dig n × Dig n) :=
  (.intr (2 ^ (P.h - z) + t), (mr h P I seed (z - 1) (2 * t), mr h P I seed (z - 1) (2 * t + 1)))

def levelTgts (I : Ident) (seed : Dig n) (z : ℕ) : List (LmsTweak × (Dig n × Dig n)) :=
  (List.range (2 ^ (P.h - z))).map (nodeTg h P I seed z)

def tgtsFrom (I : Ident) (seed : Dig n) : ℕ → ℕ → List (LmsTweak × (Dig n × Dig n))
  | _, 0 => []
  | z, k + 1 => levelTgts h P I seed (z + 1) ++ tgtsFrom I seed (z + 1) k

def nodeTgts (I : Ident) (seed : Dig n) : List (LmsTweak × (Dig n × Dig n)) :=
  tgtsFrom h P I seed 0 P.h

/-! ### One level -/

theorem lvlStep_run (I : Ident) (z : ℕ) (f : ℕ → Dig n) :
    ∀ (m s t0 : ℕ) (hist : List (LmsTweak × (Dig n × Dig n))) (tws : List LmsTweak),
      (∀ e ∈ hist, ∃ r, e.1 = LmsTweak.intr r ∧
        (2 * 2 ^ (P.h - z) ≤ r ∨ (2 ^ (P.h - z) ≤ r ∧ r < 2 ^ (P.h - z) + t0))) →
      hist.length + 2 * 2 ^ (P.h - z) = 2 ^ P.h + t0 → t0 + m ≤ 2 ^ (P.h - z) →
      (∀ t ∈ tws, ¬ ChIn t) →
      (simulateQ (SM_DT_TCR_oracles (mkProb h h.intrTH (2 ^ P.h)) I)
          (lvlStep h P z t0 ((List.range' s (2 * m)).map f))).run (hist, tws) =
        pure ((List.range m).map (fun j => h.node I (2 ^ (P.h - z) + t0 + j) (f (s + 2 * j)) (f (s + 2 * j + 1))),
          (hist ++ (List.range m).map (fun j => (LmsTweak.intr (2 ^ (P.h - z) + t0 + j),
            (f (s + 2 * j), f (s + 2 * j + 1)))), tws)) := by
  intro m
  induction m with
  | zero => intro s t0 hist tws _ _ _ _; simp [lvlStep]
  | succ m ih =>
    intro s t0 hist tws hinv hlen hm htws
    have e2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [e2, List.range'_succ, List.range'_succ]
    have e3 : 2 * m + 1 + 1 - 1 - 1 = 2 * m := by omega
    simp only [List.map_cons]
    have hfresh : TweakFresh Prod.fst hist tws (LmsTweak.intr (2 ^ (P.h - z) + t0)) := by
      refine ⟨?_, ?_⟩
      · rintro ⟨e, he, he'⟩
        obtain ⟨r, hr, hr2⟩ := hinv e he
        rw [hr] at he'
        injection he' with he''
        omega
      · intro hmem
        exact htws _ hmem ⟨_, rfl⟩
    have hcap : hist.length < 2 ^ P.h := by omega
    simp only [lvlStep, simulateQ_bind, StateT.run_bind]
    rw [gChal_run h h.intrTH (2 ^ P.h) I _ _ _ _ hcap hfresh]
    simp only [pure_bind, Option.getD_some]
    have e4 : 2 * m + 1 + 1 - 1 - 1 = 2 * m := by omega
    have ih' := ih (s + 1 + 1) (t0 + 1) (hist ++ [(LmsTweak.intr (2 ^ (P.h - z) + t0), (f s, f (s + 1)))]) tws
      (by
        intro e he
        simp only [List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · obtain ⟨r, hr, hr2⟩ := hinv e he
          exact ⟨r, hr, by omega⟩
        · exact ⟨_, rfl, by omega⟩)
      (by simp; omega) (by omega) htws
    rw [show 2 * m + 1 + 1 - 1 - 1 = 2 * m from e4] at *
    rw [ih']
    simp only [pure_bind, simulateQ_pure, StateT.run_pure]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons, List.map_map]
    simp only [List.append_assoc, List.singleton_append]
    have a1 : ∀ j : ℕ, 2 ^ (P.h - z) + (t0 + 1) + j = 2 ^ (P.h - z) + t0 + (j + 1) := fun j => by ring
    have a2 : ∀ j : ℕ, s + 1 + 1 + 2 * j = s + 2 * (j + 1) := fun j => by ring
    have a3 : ∀ j : ℕ, s + 1 + 1 + 2 * j + 1 = s + 2 * (j + 1) + 1 := fun j => by ring
    apply congrArg
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · dsimp only
      refine congrArg₂ List.cons rfl (List.map_congr_left fun j _ => ?_)
      simp only [Function.comp_apply, Nat.succ_eq_add_one, a1 j, a2 j, a3 j]
    · dsimp only
      refine congrArg₂ HAppend.hAppend rfl (congrArg₂ List.cons rfl (List.map_congr_left fun j _ => ?_))
      simp only [Function.comp_apply, Nat.succ_eq_add_one, a1 j, a2 j, a3 j]

/-! ### Leaves through the collection oracle -/

theorem cLeafV_run (I : Ident) (seed : Dig n) (q : ℕ) (hist : List (LmsTweak × (Dig n × Dig n)))
    (tws : List LmsTweak) (hCh : ∀ e ∈ hist, ChIn e.1) :
    ∃ extra : List LmsTweak, (∀ t ∈ extra, ¬ ChIn t) ∧
      (simulateQ (SM_DT_TCR_oracles (mkProb h h.intrTH (2 ^ P.h)) I) (cLeafV h P seed q)).run (hist, tws) =
        pure (P.leafVal h I seed q, (hist, tws ++ extra)) := by
  have hc : ∀ q i j, ¬ ChIn (.chain q i j) := by rintro q i j ⟨r, hr⟩; cases hr
  have hp : ∀ q, ¬ ChIn (.pblc q) := by rintro q ⟨r, hr⟩; cases hr
  have hl : ∀ q, ¬ ChIn (.leaf q) := by rintro q ⟨r, hr⟩; cases hr
  unfold cLeafV
  simp only [simulateQ_bind, StateT.run_bind]
  obtain ⟨e1, he1, hr1⟩ := cKpk_run h h.intrTH (2 ^ P.h) P ChIn hc hp I seed q hist tws hCh
  rw [hr1]
  simp only [pure_bind]
  have hnew : ¬ TweakReserved Prod.fst hist (LmsTweak.leaf (2 ^ P.h + q)) := by
    rintro ⟨e, he, he'⟩
    exact hl _ (he' ▸ hCh e he)
  have hr := gColl_run h h.intrTH (2 ^ P.h) I .leaf (LmsTweak.leaf (2 ^ P.h + q))
    (P.ots.pubKey h I seed q : Dig n) hist (tws ++ e1) hnew
  rw [hr]
  simp only [pure_bind, Option.getD_some]
  refine ⟨e1 ++ [LmsTweak.leaf (2 ^ P.h + q)], ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact he1 t ht
    · rcases List.mem_singleton.1 ht
      exact hl _
  · simp only [List.append_assoc]
    rfl

theorem cLeaves_run (I : Ident) (seed : Dig n) :
    ∀ (L : List ℕ) (hist : List (LmsTweak × (Dig n × Dig n))) (tws : List LmsTweak),
      (∀ e ∈ hist, ChIn e.1) →
      ∃ extra : List LmsTweak, (∀ t ∈ extra, ¬ ChIn t) ∧
        (simulateQ (SM_DT_TCR_oracles (mkProb h h.intrTH (2 ^ P.h)) I) (cLeaves h P seed L)).run (hist, tws) =
          pure (L.map (P.leafVal h I seed), (hist, tws ++ extra)) := by
  intro L
  induction L with
  | nil => intro hist tws _; exact ⟨[], by simp, by simp [cLeaves]⟩
  | cons q L ih =>
    intro hist tws hCh
    simp only [cLeaves, simulateQ_bind, StateT.run_bind]
    obtain ⟨e1, he1, hr1⟩ := cLeafV_run h P I seed q hist tws hCh
    rw [hr1]
    simp only [pure_bind]
    obtain ⟨e2, he2, hr2⟩ := ih hist (tws ++ e1) hCh
    rw [hr2]
    refine ⟨e1 ++ e2, ?_, ?_⟩
    · intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · exact he1 t ht
      · exact he2 t ht
    · simp [List.append_assoc]

/-! ### Climbing the tree -/

theorem pow_succ_aux (z : ℕ) (hz : z + 1 ≤ P.h) :
    2 ^ (P.h - z) = 2 * 2 ^ (P.h - (z + 1)) := by
  rw [show P.h - z = (P.h - (z + 1)) + 1 by omega, pow_succ]
  ring

theorem lvlVals_eq (I : Ident) (seed : Dig n) (z : ℕ) (hz : z + 1 ≤ P.h) :
    lvlVals h P I seed z = (List.range' 0 (2 * 2 ^ (P.h - (z + 1)))).map (mr h P I seed z) := by
  unfold lvlVals
  rw [pow_succ_aux P z hz, List.range_eq_range']

theorem climb_run (I : Ident) (seed : Dig n) :
    ∀ (k z : ℕ), z + k ≤ P.h → ∀ (hist : List (LmsTweak × (Dig n × Dig n))) (tws : List LmsTweak),
      (∀ e ∈ hist, ∃ r, e.1 = LmsTweak.intr r ∧ 2 ^ (P.h - z) ≤ r) →
      hist.length + 2 ^ (P.h - z) = 2 ^ P.h → (∀ t ∈ tws, ¬ ChIn t) →
      (simulateQ (SM_DT_TCR_oracles (mkProb h h.intrTH (2 ^ P.h)) I)
          (climb h P k z (lvlVals h P I seed z))).run (hist, tws) =
        pure ((), (hist ++ tgtsFrom h P I seed z k, tws)) := by
  intro k
  induction k with
  | zero => intro z _ hist tws _ _ _; simp [climb, tgtsFrom]
  | succ k ih =>
    intro z hzk hist tws hinv hlen htws
    have hz : z + 1 ≤ P.h := by omega
    have hpow := pow_succ_aux P z hz
    simp only [climb, simulateQ_bind, StateT.run_bind]
    rw [lvlVals_eq h P I seed z hz]
    rw [lvlStep_run h P I (z + 1) (mr h P I seed z) (2 ^ (P.h - (z + 1))) 0 0 hist tws
      (by
        intro e he
        obtain ⟨r, hr, hr2⟩ := hinv e he
        exact ⟨r, hr, Or.inl (by omega)⟩)
      (by omega) (by omega) htws]
    simp only [pure_bind]
    have hys : (List.range (2 ^ (P.h - (z + 1)))).map (fun j =>
        h.node I (2 ^ (P.h - (z + 1)) + 0 + j) (mr h P I seed z (0 + 2 * j)) (mr h P I seed z (0 + 2 * j + 1))) =
        lvlVals h P I seed (z + 1) := by
      unfold lvlVals
      refine List.map_congr_left fun j _ => ?_
      simp [mr, merkleRoot_succ, LmsParams.nodeFn]
    have hh : (List.range (2 ^ (P.h - (z + 1)))).map (fun j => (LmsTweak.intr (2 ^ (P.h - (z + 1)) + 0 + j),
        (mr h P I seed z (0 + 2 * j), mr h P I seed z (0 + 2 * j + 1)))) = levelTgts h P I seed (z + 1) := by
      unfold levelTgts
      refine List.map_congr_left fun j _ => ?_
      simp [nodeTg]
    rw [hys, hh]
    have := ih (z + 1) (by omega) (hist ++ levelTgts h P I seed (z + 1)) tws
      (by
        intro e he
        rcases List.mem_append.1 he with he | he
        · obtain ⟨r, hr, hr2⟩ := hinv e he
          exact ⟨r, hr, by omega⟩
        · unfold levelTgts at he
          obtain ⟨j, _, rfl⟩ := List.mem_map.1 he
          exact ⟨_, rfl, by simp [nodeTg]⟩)
      (by simp [levelTgts]; omega) htws
    rw [this]
    simp [tgtsFrom, List.append_assoc]

theorem nodeProg_run (I : Ident) (seed : Dig n) :
    ∃ ex : List LmsTweak,
      (simulateQ (SM_DT_TCR_oracles (mkProb h h.intrTH (2 ^ P.h)) I) (nodeProg h P seed)).run ([], []) =
        pure ((), (nodeTgts h P I seed, ex)) := by
  unfold nodeProg
  simp only [simulateQ_bind, StateT.run_bind]
  obtain ⟨e1, he1, hr1⟩ := cLeaves_run h P I seed (List.range (2 ^ P.h)) [] [] (by simp)
  rw [hr1]
  simp only [pure_bind]
  have hl0 : (List.range (2 ^ P.h)).map (P.leafVal h I seed) = lvlVals h P I seed 0 := by
    simp [lvlVals, mr, merkleRoot_zero]
  rw [hl0]
  have := climb_run h P I seed P.h 0 (by omega) [] ([] ++ e1) (by simp) (by simp) (by simpa using he1)
  rw [this]
  exact ⟨e1, by simp [nodeTgts]⟩

/-- Output of `Bintr`. -/
def nodeOut (sk : LmsSec n) (r : Run n P) : ℕ × (Dig n × Dig n) :=
  match fwOf h P sk r with
  | some (.nodeTcr zz t l rr l' rr') =>
      ((nodeTgts h P sk.I sk.seed).idxOf (LmsTweak.intr (2 ^ (P.h - zz) + t), (l, rr)), (l', rr'))
  | _ => (0, (Dig.zero n, Dig.zero n))

/-- **`Bintr`**. -/
noncomputable def Bintr (A : UnforgeableAdversary (lmsAlg h P)) :
    SM_DT_TCR_Adversary (mkProb h h.intrTH (2 ^ P.h)) :=
  Bgen h P (th := h.intrTH) (N := 2 ^ P.h) (fun seed => nodeProg h P seed) (nodeOut h P) A

theorem node_exp_eq (A : UnforgeableAdversary (lmsAlg h P)) :
    SM_DT_TCR_Experiment (Bintr h P A) =
      genBit P (th := h.intrTH) (nodeTgts h P) (nodeOut h P) <$> G0 h P A :=
  gen_exp_eq h P (th := h.intrTH) (N := 2 ^ P.h) rfl _ (nodeOut h P) (nodeTgts h P)
    (fun I seed => nodeProg_run h P I seed) A

theorem mem_tgtsFrom (I : Ident) (seed : Dig n) :
    ∀ (k z zz t : ℕ), z < zz → zz ≤ z + k → t < 2 ^ (P.h - zz) →
      nodeTg h P I seed zz t ∈ tgtsFrom h P I seed z k := by
  intro k
  induction k with
  | zero => intro z zz t h1 h2 _; omega
  | succ k ih =>
    intro z zz t h1 h2 h3
    simp only [tgtsFrom, List.mem_append]
    by_cases hzz : zz = z + 1
    · left
      subst hzz
      exact List.mem_map.2 ⟨t, List.mem_range.2 h3, rfl⟩
    · right
      exact ih (z + 1) zz t (by omega) (by omega) h3

theorem nodeTcrWinPr_le (hP : P.Valid) (A : UnforgeableAdversary (lmsAlg h P))
    (hA : ∀ pk, LeafDistinct P (A.main pk)) :
    nodeTcrWinPr h P A ≤ SM_DT_TCR_Advantage (Bintr h P A) := by
  have e : SM_DT_TCR_Advantage (Bintr h P A) =
      Pr{let z ← G0 h P A}[genBit P (th := h.intrTH) (nodeTgts h P) (nodeOut h P) z = true] := by
    rw [SM_DT_TCR_Advantage, node_exp_eq h P A, prEvent_eq_evalDist_decide]
    simp [map_eq_bind_pure_comp]
  rw [e]
  unfold nodeTcrWinPr
  refine prEvent_mono_of_support _ _ _ fun z hz hzz => ?_
  obtain ⟨⟨zz, t, l, rr, l', rr', hf⟩, hwin⟩ := hzz
  have hv := findWitness_sound h P z.sk _ _ _ _ hf
  obtain ⟨hz0, hzh, ht, hl, hrr, hne, hF⟩ := hv
  have hmem : nodeTg h P z.sk.I z.sk.seed zz t ∈ nodeTgts h P z.sk.I z.sk.seed :=
    mem_tgtsFrom h P z.sk.I z.sk.seed P.h 0 zz t (by omega) (by omega) ht
  have hmem' : (LmsTweak.intr (2 ^ (P.h - zz) + t), (l, rr)) ∈ nodeTgts h P z.sk.I z.sk.seed := by
    rw [hl, hrr]; exact hmem
  have hlt := List.idxOf_lt_length_iff.2 hmem'
  have hget := List.getElem_idxOf hlt
  unfold genBit nodeOut
  rw [show fwOf h P z.sk z.run = some (LmsWitness.nodeTcr zz t l rr l' rr') from hf]
  simp only []
  rw [List.getElem?_eq_getElem hlt, hget]
  exact decide_eq_true ⟨hne, hF⟩

end node
end Wallet.PQ
