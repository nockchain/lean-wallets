/-
  Wallet/SigHash/Game.lean — spend binding, ROM half linked to the extractor: ONE theorem `spend_binding'`.

  Idealisation (labelled, NOT proved): the TIP5 sponge, on its call domain `Call` (`ten` / `varlen` inputs), is a
  random oracle `Call →ₒ (Fin 5 → Fin p)`, simulated LAZILY and CONSISTENTLY by VCVio's `cachingOracle` (a repeated
  query returns the cached answer).  `Hashable.hash` itself is NOT idealised: the oracle sig-hash `hashO` is the
  same tree recursion as `hashWith` (Extract.lean), querying the oracle exactly where the deployed hash calls the
  sponge; with the deployed sponge `hashWith Call.run (spendTree sp)` is the reference `spend1SignatureDigest?`
  (`sigHash_real`).

  Game `game c adv`: the adversary (`q` oracle queries) outputs two `%1` spends; if their trees need at most `c`
  sponge calls in total, the game computes both oracle sig-hashes.  `Win`: the two spends differ in
  `(seeds, fee)` (seeds carry `outputSource`) and their oracle sig-hashes are equal.
  `spend_binding'`: `Pr[Win] ≤ (q + c)^2 / (2 p^5)`.
  Proof: every winning run has a collision in the oracle cache — the final cache read as a function `Hof C`
  makes the computed digests `hashWith (Hof C) …` (`hashO_cache`), and `ext_sound` at `Hof C` returns two distinct
  cached calls with equal answers — then VCVio's `prEvent_cacheCollision_le_birthday_total`.
-/
import VCVio.OracleComp.QueryTracking.Birthday
import Wallet.SigHash.Binding
set_option autoImplicit false

open OracleSpec OracleComp
open scoped ENNReal OracleSpec.PrimitiveQuery

namespace Wallet.SigHash.Game
open NockchainTx NockchainTx.Tip5 Wallet.SigHash

/-- Oracle answers: five base-field limbs. -/
abbrev Dig := Fin 5 → Fin Tip5.prime

local notation "𝒮" => (Call →ₒ Dig)

instance : NeZero Tip5.prime := ⟨by unfold Tip5.prime; omega⟩
instance : Inhabited Call := ⟨.ten []⟩

noncomputable local instance romMeasure : UniformAnswerMeasure 𝒮 :=
  UniformAnswerMeasure.ofFiniteNonempty _

def digOf (u : Dig) : V1.Digest := ⟨u 0, u 1, u 2, u 3, u 4⟩

theorem digOf_inj {u v : Dig} (h : digOf u = digOf v) : u = v := by
  simp only [digOf, V1.Digest.mk.injEq, Fin.val_inj] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  funext i
  fin_cases i <;> assumption

/-- The tree hash with every sponge call answered by the oracle. -/
def hashO : Hashable → OracleComp 𝒮 V1.Digest
  | .leaf n => ((𝒮).query (.varlen (nounInput n)) : OracleComp 𝒮 Dig) >>= fun u => pure (digOf u)
  | .digest v => pure v
  | .pair l r => hashO l >>= fun a => hashO r >>= fun b =>
      ((𝒮).query (.ten (pairInput a b)) : OracleComp 𝒮 Dig) >>= fun u => pure (digOf u)

/-- Number of sponge calls (= oracle queries) of a tree. -/
def size : Hashable → ℕ
  | .leaf _ => 1
  | .digest _ => 0
  | .pair l r => size l + size r + 1

theorem hashO_bound : ∀ h : Hashable, IsTotalQueryBound (hashO h) (size h)
  | .leaf n => by
      simp only [hashO, size]
      rw [isTotalQueryBound_query_bind_iff]
      exact ⟨by omega, fun _ => trivial⟩
  | .digest v => by simp only [hashO]; trivial
  | .pair l r => by
      have hq : ∀ a b : V1.Digest, IsTotalQueryBound
          (((𝒮).query (.ten (pairInput a b)) : OracleComp 𝒮 Dig) >>= fun u => pure (digOf u)) 1 := by
        intro a b
        rw [isTotalQueryBound_query_bind_iff]
        exact ⟨by omega, fun _ => trivial⟩
      have h := isTotalQueryBound_bind (hashO_bound l)
        (fun a => isTotalQueryBound_bind (hashO_bound r) (hq a))
      simp only [hashO, size]
      exact h.mono (by omega)

/-! ### Runs of the caching oracle -/

theorem mem_run_bind {α β : Type} {oa : OracleComp 𝒮 α} {ob : α → OracleComp 𝒮 β} {c0 : QueryCache 𝒮}
    {z : β × QueryCache 𝒮} (hz : z ∈ support ((simulateQ cachingOracle (oa >>= ob)).run c0)) :
    ∃ y ∈ support ((simulateQ cachingOracle oa).run c0),
      z ∈ support ((simulateQ cachingOracle (ob y.1)).run y.2) := by
  simp only [simulateQ_bind, StateT.run_bind] at hz
  rw [mem_support_bind_iff] at hz
  exact hz

theorem mem_run_query {c : Call} {c0 : QueryCache 𝒮} {z : Dig × QueryCache 𝒮}
    (hz : z ∈ support ((simulateQ cachingOracle ((𝒮).query c : OracleComp 𝒮 Dig)).run c0)) :
    z.2 c = some z.1 := by
  rw [cachingOracle.simulateQ_query] at hz
  exact cachingOracle_query_caches c c0 z.1 z.2 hz

theorem mem_run_pure {α : Type} {a : α} {c0 : QueryCache 𝒮} {z : α × QueryCache 𝒮}
    (hz : z ∈ support ((simulateQ cachingOracle (pure a : OracleComp 𝒮 α)).run c0)) : z = (a, c0) := by
  simpa using hz

/-- The sponge read off a cache (unqueried points: an arbitrary default). -/
noncomputable def Hof (C : QueryCache 𝒮) (c : Call) : V1.Digest :=
  match C c with
  | some u => digOf u
  | none => default

/-- **Cache consistency.** A run of `hashO h` returns `hashWith (Hof C) h` for every later cache `C`, and every
call of that computation is cached in `C`. -/
theorem hashO_cache : ∀ (h : Hashable) (c0 : QueryCache 𝒮) (z : V1.Digest × QueryCache 𝒮),
    z ∈ support ((simulateQ cachingOracle (hashO h)).run c0) → ∀ C, z.2 ≤ C →
      z.1 = hashWith (Hof C) h ∧ ∀ x ∈ calls (Hof C) h, (C x).isSome
  | .leaf n, c0, z, hz, C, hC => by
      obtain ⟨y, hy, hz⟩ := mem_run_bind hz
      have e := mem_run_pure hz
      subst e
      have hc' : C (.varlen (nounInput n)) = some y.1 := hC (mem_run_query hy)
      exact ⟨by simp [hashWith, Hof, hc'], by simp [calls, hc']⟩
  | .digest v, c0, z, hz, C, _ => by
      have e := mem_run_pure hz
      subst e
      exact ⟨rfl, by simp [calls]⟩
  | .pair l r, c0, z, hz, C, hC => by
      obtain ⟨y1, hy1, hz⟩ := mem_run_bind hz
      obtain ⟨y2, hy2, hz⟩ := mem_run_bind hz
      obtain ⟨y3, hy3, hz⟩ := mem_run_bind hz
      have e := mem_run_pure hz
      subst e
      have l23 := OracleComp.simulateQ_cachingOracle_cache_le _ _ _ hy3
      have l12 := OracleComp.simulateQ_cachingOracle_cache_le _ _ _ hy2
      obtain ⟨a1, k1⟩ := hashO_cache l c0 y1 hy1 C ((l12.trans l23).trans hC)
      obtain ⟨a2, k2⟩ := hashO_cache r y1.2 y2 hy2 C (l23.trans hC)
      have hc : C (.ten (pairInput y1.1 y2.1)) = some y3.1 := hC (mem_run_query hy3)
      refine ⟨?_, ?_⟩
      · simp only [hashWith]
        rw [← a1, ← a2]
        simp only [Hof, hc]
      · intro x hx
        simp only [calls, List.mem_append, List.mem_singleton] at hx
        rcases hx with (hx | hx) | rfl
        · exact k1 x hx
        · exact k2 x hx
        · rw [← a1, ← a2, hc]; rfl

/-! ### The game -/

def sizeS (sp : Canonical.V1.Spend1) : ℕ := size (spendTree sp)

/-- Adversary outputs two spends; the game computes both oracle sig-hashes if they need `≤ c` sponge calls. -/
def game (c : ℕ) (adv : OracleComp 𝒮 (Canonical.V1.Spend1 × Canonical.V1.Spend1)) :
    OracleComp 𝒮 (Canonical.V1.Spend1 × Canonical.V1.Spend1 × Option (V1.Digest × V1.Digest)) :=
  adv >>= fun p =>
    if sizeS p.1 + sizeS p.2 ≤ c then
      hashO (spendTree p.1) >>= fun d1 => hashO (spendTree p.2) >>= fun d2 => pure (p.1, p.2, some (d1, d2))
    else pure (p.1, p.2, none)

/-- The adversary wins: different `(seeds, fee)`, equal oracle sig-hash. -/
def Win (r : Canonical.V1.Spend1 × Canonical.V1.Spend1 × Option (V1.Digest × V1.Digest)) : Prop :=
  (r.1.seeds, r.1.fee) ≠ (r.2.1.seeds, r.2.1.fee) ∧ ∃ d, r.2.2 = some (d, d)

theorem game_bound (c q : ℕ) (adv : OracleComp 𝒮 (Canonical.V1.Spend1 × Canonical.V1.Spend1))
    (hq : IsTotalQueryBound adv q) : IsTotalQueryBound (game c adv) (q + c) := by
  refine isTotalQueryBound_bind hq fun p => ?_
  by_cases hs : sizeS p.1 + sizeS p.2 ≤ c
  · simp only [hs, ↓reduceIte]
    have h0 : ∀ d1 d2 : V1.Digest,
        IsTotalQueryBound (pure (p.1, p.2, some (d1, d2)) : OracleComp 𝒮 _) 0 :=
      fun _ _ => isTotalQueryBound_zero_iff.2 ⟨_, rfl⟩
    exact (isTotalQueryBound_bind (hashO_bound _)
      (fun d1 => isTotalQueryBound_bind (hashO_bound _) (h0 d1))).mono
      (by simp only [sizeS] at hs; omega)
  · simp only [hs, ↓reduceIte]
    trivial

theorem aligned_spendTree (a b : Canonical.V1.Spend1) : Aligned (spendTree a) (spendTree b) := by
  simp only [spendTree, Aligned]
  exact ⟨aligned_seedsTree _ _, trivial⟩

/-- Every winning run leaves a collision in the oracle cache. -/
theorem win_collision (c : ℕ) (adv : OracleComp 𝒮 (Canonical.V1.Spend1 × Canonical.V1.Spend1))
    (z : (Canonical.V1.Spend1 × Canonical.V1.Spend1 × Option (V1.Digest × V1.Digest)) × QueryCache 𝒮)
    (hz : z ∈ support ((simulateQ cachingOracle (game c adv)).run ∅)) (hw : Win z.1) :
    CacheHasCollision z.2 := by
  obtain ⟨p, -, hz⟩ := mem_run_bind hz
  obtain ⟨hne, d, hd⟩ := hw
  by_cases hs : sizeS p.1.1 + sizeS p.1.2 ≤ c
  · simp only [hs, ↓reduceIte] at hz
    obtain ⟨y1, hy1, hz⟩ := mem_run_bind hz
    obtain ⟨y2, hy2, hz⟩ := mem_run_bind hz
    have e := mem_run_pure hz
    subst e
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨h1, h2⟩ := hd
    have l12 := OracleComp.simulateQ_cachingOracle_cache_le _ _ _ hy2
    obtain ⟨a1, k1⟩ := hashO_cache _ _ y1 hy1 y2.2 l12
    obtain ⟨a2, k2⟩ := hashO_cache _ _ y2 hy2 y2.2 le_rfl
    obtain ⟨x, y, -, hxy, hH, mx, my⟩ := ext_sound (Hof y2.2) _ _ (aligned_spendTree _ _)
      (by rw [← a1, ← a2, h1, h2]) (fun e => hne (spendTree_inj e))
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (k1 x mx)
    obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.1 (k2 y my)
    have huu : u = u' := digOf_inj (by simpa [Hof, hu, hu'] using hH)
    exact ⟨x, y, u, u', hxy, hu, hu', heq_of_eq huu⟩
  · simp only [hs, ↓reduceIte] at hz
    have e := mem_run_pure hz
    subst e
    simp at hd

theorem card_Dig : Fintype.card Dig = Tip5.prime ^ 5 := by simp [Dig]

/-- **spend binding, ROM shape** (ROM: the TIP5 sponge is a random oracle on its canonical call domain, lazily
simulated).  An adversary with `q` oracle queries outputs two `%1` spends needing `≤ c` sponge calls in total;
the probability that they differ in `(seeds, fee)` (seeds carry `outputSource`) yet have EQUAL oracle sig-hash is
at most `(q + c)^2 / (2 p^5)`. -/
theorem spend_binding' (c q : ℕ) (adv : OracleComp 𝒮 (Canonical.V1.Spend1 × Canonical.V1.Spend1))
    (hq : IsTotalQueryBound adv q) :
    Pr{let z ← (simulateQ cachingOracle (game c adv)).run ∅}[Win z.1] ≤
      (((q + c : ℕ) : ℝ≥0∞) ^ 2) / (2 * ((Tip5.prime ^ 5 : ℕ) : ℝ≥0∞)) := by
  have h := prEvent_cacheCollision_le_birthday_total (game c adv) (q + c) (game_bound c q adv hq)
    (fun _ => le_rfl)
  have hc : Fintype.card ((𝒮).Range default) = Tip5.prime ^ 5 := card_Dig
  rw [hc] at h
  refine le_trans (prEvent_mono_of_support _ _ _ fun z hz hw => win_collision c adv z hz hw) ?_
  simpa using h

/-- With the deployed sponge, the sig-hash of the tree the oracle game hashes is the reference digest. -/
theorem sigHash_real (sp : Canonical.V1.Spend1) (d : V1.Digest)
    (h : Tip5Tx.spend1SignatureDigest? sp = some d) : hashWith Call.run (spendTree sp) = d := by
  rw [hashWith_run]
  exact (spend_spec h).2

end Wallet.SigHash.Game
