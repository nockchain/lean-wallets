import Wallet.Refine.SkFinder
import Wallet.Refine.NonceDist
import VCVio.OracleComp.EvalDist.Sum

/-!
# The order-2 Rényi step for the nonce

The max-ratio route (`MaxRatio`) loses `ρ = 3 n / p ^ 4 ≈ 1.441` per signature. Here the same
experiment is compared through the **order-2 Rényi divergence** `R₂(P‖Q) = Σ P² / Q`, which for
the deployed truncation is `R₂ = n (9 m + 4 (n - m)) / p ^ 8 ≈ 1.0174` (`NonceDist.r2_eq`).

* `ex mx h := Σ' x, Pr[x | mx] · h x`, the expectation of a weight `h : α → ℝ≥0∞`.
* `ex_mul_sq_le` (**Cauchy–Schwarz**, from Mathlib's Hölder `ENNReal.lintegral_mul_le_Lp_mul_Lq`
  at `p = q = 2`): `(E[f g])² ≤ E[f²] · E[g²]`; `sq_ex_le` (Jensen): `(E h)² ≤ E h²`.
* `Ren2 c mx my`: `∀ h, (E_mx h)² ≤ c · E_my h²`. For finite types this is equivalent to
  `R₂(mx‖my) ≤ c` (`Ren2.of_density`: a density `w` gives `c = E_my w² = R₂`); it is the form that
  composes along binds with **no** measure-theoretic side condition:
  `Ren2.bind : Ren2 c mx my → (∀ x, Ren2 d (f x) (g x)) → Ren2 (c d) (mx >>= f) (my >>= g)`
  (the sequential / adaptive product rule, `R₂` multiplies), `Ren2.map`, `Ren2.refl`.
* `Ren2.prEvent_sq_le` (**the event inequality**): `Pr_mx[E]² ≤ c · Pr_my[E]`, i.e.
  `Pr_P[E] ≤ √(R₂ · Pr_Q[E])`.
* `experiment_ren` (generic, as `MaxRatio.experiment_dom`): two schemes that sign as `ns₁ >>= body`
  and `ns₂ >>= body` with `Ren2 c ns₁ ns₂`: for at most `qS` signing queries the transcript-and-cache
  experiments satisfy `Ren2 (c ^ qS)` (one fresh nonce per signing query).
* `ren_trunc`: at the deployed truncation, `Ren2 r2E (encode <$> $ᵗ Dig) ($ᵗ ZMod n)` with the
  **exact** `r2E = n (9 m + 4 (n - m)) / p ^ 8` (`r2_eq_nat` ties it to `NonceDist.r2`).
* `renyi_trunc`: `Pr[E | W1]² ≤ r2E ^ qS · Pr[E | deployedLimb]` for every event `E`.
* `deployed_det_euf_cma_renyi`: the deployed deterministic signer, closed:
  `ε₀² ≤ r2E ^ qS · (ε₂ + ε_F)`, with `ε₂`, `ε_F` as in `SkFinder.deployed_det_euf_cma_closed`
  (both under the forking bound, carried over unchanged).

VCVio has measure-level Rényi machinery (`ToMathlib/Probability/Divergence/Renyi.lean`:
`renyiDiv`, `measure_rpow_div_renyiDiv_le`, `renyiDiv_prod`) for product measures; the adaptive
oracle experiment needs the bind rule, which `Ren2` gives directly, so it is not used here.
-/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg MeasureTheory
open scoped ENNReal

namespace Wallet.Refine.Renyi

/-! ## Expectations of weights -/

/-- The expectation of a weight `h` under the output distribution of `mx`. -/
noncomputable def ex {α : Type} (mx : ProbComp α) (h : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x, Pr{let y ← mx}[y = x] * h x

section ex

variable {α β : Type}

theorem ex_eq_lintegral [MeasurableSpace α] [DiscreteMeasurableSpace α] (mx : ProbComp α)
    (h : α → ℝ≥0∞) : ex mx h = ∫⁻ x, h x ∂𝒟[mx] :=
  (lintegral_evalDist_eq_tsum mx h).symm

theorem ex_bind (mx : ProbComp α) (f : α → ProbComp β) (h : β → ℝ≥0∞) :
    ex (mx >>= f) h = ex mx (fun x => ex (f x) h) :=
  tsum_prEvent_bind_mul mx f h

theorem ex_map (mx : ProbComp α) (f : α → β) (h : β → ℝ≥0∞) :
    ex (f <$> mx) h = ex mx (fun x => h (f x)) :=
  tsum_prEvent_map_mul mx f h

theorem ex_pure (a : α) (h : α → ℝ≥0∞) : ex (pure a : ProbComp α) h = h a :=
  tsum_prEvent_pure_mul a h

theorem ex_mono (mx : ProbComp α) {h h' : α → ℝ≥0∞} (hh : ∀ x, h x ≤ h' x) :
    ex mx h ≤ ex mx h' :=
  ENNReal.tsum_le_tsum fun x => mul_le_mul_right (hh x) _

theorem ex_const_mul (mx : ProbComp α) (c : ℝ≥0∞) (h : α → ℝ≥0∞) :
    ex mx (fun x => c * h x) = c * ex mx h := by
  unfold ex
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun x => by ring

theorem ex_one_le (mx : ProbComp α) : ex mx (fun _ => 1) ≤ 1 := by
  unfold ex
  simp only [mul_one]
  exact tsum_prEvent_le_one mx

/-- An event probability is the expectation of its indicator. -/
theorem prEvent_eq_ex (mx : ProbComp α) (p : α → Prop) [DecidablePred p] :
    Pr{let x ← mx}[p x] = ex mx (fun x => if p x then 1 else 0) := by
  rw [prEvent_eq_tsum_ite]
  unfold ex
  exact tsum_congr fun x => by by_cases hx : p x <;> simp [hx]

/-- **Cauchy–Schwarz** for expectations: `(E[f g])² ≤ E[f²] · E[g²]` (Hölder at `p = q = 2`). -/
theorem ex_mul_sq_le (mx : ProbComp α) (f g : α → ℝ≥0∞) :
    ex mx (fun x => f x * g x) ^ 2 ≤ ex mx (fun x => f x ^ 2) * ex mx (fun x => g x ^ 2) := by
  let : MeasurableSpace α := ⊤
  rw [ex_eq_lintegral, ex_eq_lintegral, ex_eq_lintegral]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq 𝒟[mx] Real.HolderConjugate.two_two
    (f := f) (g := g) Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  simp only [Pi.mul_apply, ENNReal.rpow_two] at hH
  have hsq : ∀ y : ℝ≥0∞, (y ^ (1 / 2 : ℝ)) ^ 2 = y := fun y => by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
  calc (∫⁻ x, f x * g x ∂𝒟[mx]) ^ 2
      ≤ ((∫⁻ x, f x ^ 2 ∂𝒟[mx]) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ^ 2 ∂𝒟[mx]) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = (∫⁻ x, f x ^ 2 ∂𝒟[mx]) * ∫⁻ x, g x ^ 2 ∂𝒟[mx] := by rw [mul_pow, hsq, hsq]

/-- **Jensen** for the square: `(E h)² ≤ E h²`. -/
theorem sq_ex_le (mx : ProbComp α) (h : α → ℝ≥0∞) : ex mx h ^ 2 ≤ ex mx (fun x => h x ^ 2) := by
  have hcs := ex_mul_sq_le mx (fun _ => 1) h
  simp only [one_mul, one_pow] at hcs
  calc ex mx h ^ 2 ≤ ex mx (fun _ => 1) * ex mx (fun x => h x ^ 2) := hcs
    _ ≤ 1 * ex mx (fun x => h x ^ 2) := by gcongr; exact ex_one_le mx
    _ = ex mx (fun x => h x ^ 2) := one_mul _

end ex

/-! ## Order-2 Rényi domination -/

/-- `mx` is order-2 Rényi-dominated by `my` with constant `c`: for every weight `h`,
`(E_mx h)² ≤ c · E_my h²`. On a finite type this is `R₂(mx‖my) ≤ c`. -/
def Ren2 {α : Type} (c : ℝ≥0∞) (mx my : ProbComp α) : Prop :=
  ∀ h : α → ℝ≥0∞, ex mx h ^ 2 ≤ c * ex my (fun x => h x ^ 2)

namespace Ren2

variable {α β : Type}

theorem refl (mx : ProbComp α) : Ren2 1 mx mx := fun h => by rw [one_mul]; exact sq_ex_le mx h

theorem mono {c c' : ℝ≥0∞} {mx my : ProbComp α} (h : Ren2 c mx my) (hc : c ≤ c') :
    Ren2 c' mx my :=
  fun k => (h k).trans (by gcongr)

theorem of_eq {c : ℝ≥0∞} (hc : 1 ≤ c) {mx my : ProbComp α} (h : mx = my) : Ren2 c mx my :=
  h ▸ (refl mx).mono hc

theorem map {c : ℝ≥0∞} {mx my : ProbComp α} (h : Ren2 c mx my) (f : α → β) :
    Ren2 c (f <$> mx) (f <$> my) :=
  fun k => by rw [ex_map, ex_map]; exact h _

/-- **The product rule**: order-2 Rényi constants multiply along a bind (adaptive composition). -/
theorem bind {c d : ℝ≥0∞} {mx my : ProbComp α} {f g : α → ProbComp β} (h : Ren2 c mx my)
    (hfg : ∀ x, Ren2 d (f x) (g x)) : Ren2 (c * d) (mx >>= f) (my >>= g) := by
  intro k
  rw [ex_bind, ex_bind]
  calc ex mx (fun x => ex (f x) k) ^ 2
      ≤ c * ex my (fun x => ex (f x) k ^ 2) := h _
    _ ≤ c * ex my (fun x => d * ex (g x) (fun y => k y ^ 2)) := by
        gcongr with x; exact ex_mono _ fun x => hfg x k
    _ = c * d * ex my (fun x => ex (g x) (fun y => k y ^ 2)) := by
        rw [ex_const_mul, mul_assoc]

/-- **The event inequality**: `Pr_mx[E]² ≤ c · Pr_my[E]`, i.e. `Pr_P[E] ≤ √(R₂ · Pr_Q[E])`. -/
theorem prEvent_sq_le {c : ℝ≥0∞} {mx my : ProbComp α} (h : Ren2 c mx my) (p : α → Prop) :
    Pr{let x ← mx}[p x] ^ 2 ≤ c * Pr{let x ← my}[p x] := by
  classical
  rw [prEvent_eq_ex, prEvent_eq_ex]
  refine (h _).trans (le_of_eq ?_)
  congr 2
  funext x
  split_ifs <;> simp

/-- **A density gives the constant**: if `E_mx h = E_my (w h)` for every `h`, then
`Ren2 (E_my w²) mx my`; `E_my w² = Σ P² / Q` is the order-2 Rényi divergence. -/
theorem of_density {mx my : ProbComp α} (w : α → ℝ≥0∞)
    (hw : ∀ h, ex mx h = ex my (fun x => w x * h x)) :
    Ren2 (ex my (fun x => w x ^ 2)) mx my :=
  fun h => by rw [hw]; exact ex_mul_sq_le my w h

end Ren2

/-! ## Rényi domination through the unforgeability experiment -/

section experiment

variable {ι : Type} {hs : OracleSpec ι} [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
  {M PK SK S N : Type}

variable (alg₁ alg₂ : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S)
  (ns₁ ns₂ : ProbComp N) (body : PK → SK → M → N → OracleComp (unifSpec + hs) S)

/-- The signing step, logged and run in the random-oracle model, draws the nonce first. -/
theorem signing_step_ren {c : ℝ≥0∞} (hns : Ren2 c ns₁ ns₂)
    (h₁ : ∀ pk sk m, alg₁.sign pk sk m = (liftM ns₁ : OracleComp (unifSpec + hs) N) >>= body pk sk m)
    (h₂ : ∀ pk sk m, alg₂.sign pk sk m = (liftM ns₂ : OracleComp (unifSpec + hs) N) >>= body pk sk m)
    (pk : PK) (sk : SK) (m : M) (s : hs.QueryCache) :
    Ren2 c ((simulateQ hs.romImpl ((alg₁.signingOracle pk sk m).run)).run s)
      ((simulateQ hs.romImpl ((alg₂.signingOracle pk sk m).run)).run s) := by
  simp only [signingOracle, QueryImpl.withLogging_apply, h₁, h₂, WriterT.run_bind',
    WriterT.run_monadLift', WriterT.run_tell, WriterT.run_pure', bind_assoc, map_bind,
    simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map, simulateQ_romImpl_liftM_run,
    bind_map_left]
  exact (hns.bind fun r => Ren2.refl _).mono (by rw [mul_one])

/-- The signing run is `c ^ q`-Rényi-dominated with at most `q` signing queries. -/
theorem run_ren {c : ℝ≥0∞} (hc : 1 ≤ c) (hns : Ren2 c ns₁ ns₂)
    (h₁ : ∀ pk sk m, alg₁.sign pk sk m = (liftM ns₁ : OracleComp (unifSpec + hs) N) >>= body pk sk m)
    (h₂ : ∀ pk sk m, alg₂.sign pk sk m = (liftM ns₂ : OracleComp (unifSpec + hs) N) >>= body pk sk m)
    (pk : PK) (sk : SK) {α : Type} (oa : OracleComp ((unifSpec + hs) + (M →ₒ S)) α) (q : ℕ)
    (hq : IsQueryBoundP oa (IsSignQuery (hs := hs) (M := M) (S := S)) q) (s : hs.QueryCache) :
    Ren2 (c ^ q) ((simulateQ hs.romImpl (alg₁.runWithSigningOracle pk sk oa)).run s)
      ((simulateQ hs.romImpl (alg₂.runWithSigningOracle pk sk oa)).run s) := by
  induction oa using OracleComp.inductionOn generalizing q s with
  | pure a =>
    exact Ren2.of_eq (one_le_pow₀ hc) (by simp only [runWithSigningOracle, simulateQ_pure])
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    simp only [runWithSigningOracle] at ih ⊢
    rw [MaxRatio.run_query_bind, MaxRatio.run_query_bind]
    rcases t with u | m
    · have hstep : ((unifSpec + hs).passthrough + alg₁.signingOracle pk sk) (.inl u) =
          ((unifSpec + hs).passthrough + alg₂.signingOracle pk sk) (.inl u) := rfl
      rw [hstep]
      refine (Ren2.bind (Ren2.refl _) fun z => ?_).mono (le_of_eq (one_mul _))
      have hz : IsQueryBoundP (k z.1.1) (IsSignQuery (hs := hs) (M := M) (S := S)) q := by
        simpa [IsSignQuery] using hq.2 z.1.1
      exact Ren2.map (ih z.1.1 q hz z.2) _
    · have hq0 : 0 < q := by simpa [IsSignQuery] using hq.1
      refine (Ren2.bind (d := c ^ (q - 1))
        (signing_step_ren alg₁ alg₂ ns₁ ns₂ body hns h₁ h₂ pk sk m s)
        fun z => ?_).mono (le_of_eq (b := c ^ q) ?_)
      · have hz : IsQueryBoundP (k z.1.1) (IsSignQuery (hs := hs) (M := M) (S := S)) (q - 1) := by
          simpa [IsSignQuery] using hq.2 z.1.1
        exact Ren2.map (ih z.1.1 (q - 1) hz z.2) _
      · rw [← pow_succ']
        congr 1
        omega

/-- **Rényi domination of the experiment, generic.** Two schemes with the same key generation and
verification that sign as `ns₁ >>= body` and `ns₂ >>= body`, with `Ren2 c ns₁ ns₂`: for an
adversary with at most `qS` signing queries, the transcript-and-final-cache experiments (from any
cache) satisfy `Ren2 (c ^ qS)`. -/
theorem experiment_ren {c : ℝ≥0∞} (hc : 1 ≤ c) (hns : Ren2 c ns₁ ns₂)
    (h₁ : ∀ pk sk m, alg₁.sign pk sk m = (liftM ns₁ : OracleComp (unifSpec + hs) N) >>= body pk sk m)
    (h₂ : ∀ pk sk m, alg₂.sign pk sk m = (liftM ns₂ : OracleComp (unifSpec + hs) N) >>= body pk sk m)
    (hkey : alg₁.keygen = alg₂.keygen) (hver : alg₁.verify = alg₂.verify)
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S)) (qS : ℕ)
    (hq : ∀ pk, IsQueryBoundP (main pk) (IsSignQuery (hs := hs) (M := M) (S := S)) qS)
    (s : hs.QueryCache) :
    Ren2 (c ^ qS)
      ((simulateQ hs.romImpl (unforgeableTranscriptExperiment (sigAlg := alg₁) ⟨main⟩)).run s)
      ((simulateQ hs.romImpl (unforgeableTranscriptExperiment (sigAlg := alg₂) ⟨main⟩)).run s) := by
  simp only [unforgeableTranscriptExperiment_def, simulateQ_bind, StateT.run_bind, hkey]
  refine (Ren2.bind (Ren2.refl _) fun z => ?_).mono (by rw [one_mul])
  rcases z with ⟨⟨pk, sk⟩, s'⟩
  refine (Ren2.bind (run_ren alg₁ alg₂ ns₁ ns₂ body hc hns h₁ h₂ pk sk (main pk) qS (hq pk) s')
    fun w => ?_).mono (by rw [mul_one])
  rcases w with ⟨⟨⟨msg, σ⟩, log⟩, s''⟩
  simp only [hver]
  exact Ren2.refl _

end experiment

/-! ## The deployed truncation: the exact `R₂` -/

section trunc

open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Refine.NonceDist

attribute [local irreducible] Wallet.Cheetah.p Wallet.Cheetah.Curve.n

/-- Numerator of `R₂`: `n (9 m + 4 (n - m))`. -/
def r2Num : ℕ := n * (9 * m + 4 * (n - m))

/-- Denominator of `R₂`: `p ^ 8`. -/
def r2Den : ℕ := p ^ 8

/-- The exact order-2 Rényi divergence of the deployed nonce from uniform, in `ℝ≥0∞`. -/
noncomputable def r2E : ℝ≥0∞ := (r2Num : ℝ≥0∞) / (r2Den : ℝ≥0∞)

/-- `r2E` is `NonceDist.r2` (the rational `n Σ P(c)²`). -/
theorem r2_eq_nat : NonceDist.r2 = (r2Num : ℚ) / (r2Den : ℚ) := by
  rw [r2_eq, r2Num, r2Den]
  push_cast [m_lt.le]
  ring

theorem r2Den_pos : 0 < r2Den := pow_pos Wallet.Refine.p_pos 8

theorem r2Den_lt_r2Num : r2Den < r2Num := by
  have h := one_lt_r2
  rw [r2_eq_nat, one_lt_div (by exact_mod_cast r2Den_pos)] at h
  exact_mod_cast h

theorem one_le_r2E : 1 ≤ r2E := by
  rw [r2E, ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast r2Den_pos.ne'))
    (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
  exact_mod_cast r2Den_lt_r2Num.le

theorem nine_four_eq : 9 * m + 4 * (n - m) = 4 * n + 5 * m := by
  have h := m_lt.le
  generalize m = a at *
  generalize n = b at *
  omega

/-- `Σ_c k(c)² = 9 m + 4 (n - m)`, with `k(c) = 3` on the `m` residues below `m` and `2` elsewhere. -/
theorem sum_k_sq :
    ∑ c : ZMod n, ((if c.val < m then 3 else 2 : ℕ) : ℝ≥0∞) ^ 2 = ((9 * m + 4 * (n - m) : ℕ) : ℝ≥0∞) := by
  have e : ∀ c : ZMod n, ((if c.val < m then 3 else 2 : ℕ) : ℝ≥0∞) ^ 2 =
      4 + (if c.val < m then 5 else 0) := fun c => by
    split_ifs
    · rw [Nat.cast_ofNat]; norm_num
    · rw [Nat.cast_ofNat]; norm_num
  rw [Finset.sum_congr rfl fun c _ => e c, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const, card_val_lt, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    nsmul_eq_mul, nine_four_eq]
  push_cast
  ring

variable [SampleableType (ZMod n)] [SampleableType Wallet.Refine.Dig]

omit [SampleableType Wallet.Refine.Dig] in
theorem prEvent_unif_eq (c : ZMod n) : Pr{let y ← $ᵗ ZMod n}[y = c] = (n : ℝ≥0∞)⁻¹ := by
  classical
  rw [SampleableType.prEvent_uniformSample, Finset.filter_eq' Finset.univ c]
  simp [ZMod.card]

/-- **The deployed nonce step**: `Ren2 r2E (encode <$> $ᵗ Dig) ($ᵗ ZMod n)`, with the exact
`r2E = n (9 m + 4 (n - m)) / p ^ 8 = R₂ ≈ 1.0174`. -/
theorem ren_trunc : Ren2 r2E (Wallet.Refine.encode <$> ($ᵗ Wallet.Refine.Dig)) ($ᵗ ZMod n) := by
  classical
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast Wallet.Refine.n_pos.ne'
  have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  set k : ZMod n → ℕ := fun c => if c.val < m then 3 else 2 with hk
  have hP : ∀ c : ZMod n, Pr{let y ← Wallet.Refine.encode <$> ($ᵗ Wallet.Refine.Dig)}[y = c] =
      (k c : ℝ≥0∞) / (p : ℝ≥0∞) ^ 4 := fun c => by
    rw [prEvent_map, prEvent_encode_eq]
    simp only [hk]; split_ifs <;> norm_num
  let w : ZMod n → ℝ≥0∞ := fun c => (n : ℝ≥0∞) * ((k c : ℝ≥0∞) / (p : ℝ≥0∞) ^ 4)
  have hw : ∀ h, ex (Wallet.Refine.encode <$> ($ᵗ Wallet.Refine.Dig)) h =
      ex ($ᵗ ZMod n) (fun x => w x * h x) := fun h => by
    unfold ex
    refine tsum_congr fun c => ?_
    rw [hP, prEvent_unif_eq]
    simp only [w, ← mul_assoc, ENNReal.inv_mul_cancel hn0 hnt, one_mul]
  refine (Ren2.of_density w hw).mono (le_of_eq ?_)
  unfold ex
  rw [tsum_fintype]
  simp only [prEvent_unif_eq, w]
  have e : ∀ c : ZMod n, (n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) * ((k c : ℝ≥0∞) / (p : ℝ≥0∞) ^ 4)) ^ 2 =
      (n : ℝ≥0∞) * ((p : ℝ≥0∞) ^ 4)⁻¹ ^ 2 * (k c : ℝ≥0∞) ^ 2 := fun c => by
    have hnn : (n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) * (n : ℝ≥0∞)) = n := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hn0 hnt, one_mul]
    rw [div_eq_mul_inv, mul_pow, mul_pow, sq (n : ℝ≥0∞)]
    calc (n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) * (n : ℝ≥0∞) * ((k c : ℝ≥0∞) ^ 2 * ((p : ℝ≥0∞) ^ 4)⁻¹ ^ 2))
        = ((n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) * (n : ℝ≥0∞))) *
            ((k c : ℝ≥0∞) ^ 2 * ((p : ℝ≥0∞) ^ 4)⁻¹ ^ 2) := by ring
      _ = _ := by rw [hnn]; ring
  rw [Finset.sum_congr rfl fun c _ => e c, ← Finset.mul_sum, sum_k_sq, r2E, r2Num, r2Den]
  rw [div_eq_mul_inv, ← ENNReal.inv_pow, ← pow_mul]
  push_cast
  ring

end trunc

/-! ## The Rényi hop at the limb scheme -/

section limb

open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Refine.KeyPrefixGame Wallet.Refine.MaxRatio

attribute [local irreducible] Wallet.Cheetah.p Wallet.Cheetah.Curve.n

variable [SampleableType (ZMod n)] [SampleableType Wallet.Refine.Dig]
variable (G' : Type) [AddCommGroup G'] [Module (ZMod n) G'] [SampleableType G'] [DecidableEq G']

/-- **The Rényi hop at the deployed parameters** (replaces `MaxRatio.max_ratio_trunc`): for every
adversary with at most `qS` signing queries and every event `E` of the transcript and final cache,
`Pr[E | fresh-digest nonce signer]² ≤ r2E ^ qS · Pr[E | deployedLimb]`. -/
theorem renyi_trunc [Fact (Nat.Prime n)] (g' : G') (ptLimbs : G' → List (Fin p))
    (adv : UnforgeableAdversary (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs))
    (qH qS : ℕ) (hQ : adv.RomQueryBound qH qS)
    (E : UnforgeableTranscript (Msg (Fin p)) G' (ZMod n) (ZMod n × ZMod n) ×
      (List (Fin p) →ₒ Wallet.Refine.Dig).QueryCache → Prop) :
    Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
        (unforgeableTranscriptExperiment (sigAlg := withNonce (ZMod n) G' g' Wallet.Refine.encode
          ptLimbs (Wallet.Refine.encode <$> ($ᵗ Wallet.Refine.Dig))) ⟨adv.main⟩)).run ∅}[E z] ^ 2 ≤
      r2E ^ qS * Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
        (unforgeableTranscriptExperiment adv)).run ∅}[E z] :=
  (experiment_ren (withNonce (ZMod n) G' g' Wallet.Refine.encode ptLimbs
      (Wallet.Refine.encode <$> ($ᵗ Wallet.Refine.Dig)))
    (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs) _ _
    (limbBody (ZMod n) G' g' Wallet.Refine.encode ptLimbs) one_le_r2E ren_trunc
    (fun _ _ _ => rfl) (sign_deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs) rfl rfl
    adv.main qS (fun pk => (hQ pk).2) ∅).prEvent_sq_le E

end limb

/-! ## The deployed deterministic signer, closed, through the Rényi hop -/

section det

open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Refine.KeyPrefixGame Wallet.Refine.MaxRatio
  Wallet.Refine.Nonce Wallet.Refine.NonceShared Wallet.Refine.NonceBad Wallet.Refine.SkFinder
  DiffieHellman

attribute [local irreducible] Wallet.Cheetah.p Wallet.Cheetah.Curve.n

variable (G' : Type) [SampleableType (ZMod n)]
  [AddCommGroup G'] [Module (ZMod n) G'] [SampleableType G'] [DecidableEq G']
  [SampleableType Wallet.Refine.Dig]

/-- **EUF-CMA of the deployed deterministic-nonce scheme through order-2 Rényi**. For a
forger against `deployedDet` with at most `qS` signing and `qH` hash queries, pairwise distinct
signing messages and `qS < p ^ 5`, with `adv₂` the same program against `deployedLimb` and
`advF = skFinder adv₂`:

1. `ε₀ ^ 2 ≤ r2E ^ qS · (ε₂ + ε_F)`, i.e. `ε₀ ≤ √(R₂ ^ qS · (ε₂ + ε_F))` with the exact
   `R₂ = n (9 m + 4 (n - m)) / p ^ 8 ≈ 1.0174` (0.0249 bits per signature);
2. and 3. the forking bounds for `ε₂` and `ε_F`, exactly as in
   `SkFinder.deployed_det_euf_cma_closed`. -/
theorem deployed_det_euf_cma_renyi [Fact (Nat.Prime n)] (g' : G')
    (hg : Function.Bijective (· • g' : ZMod n → G'))
    (ptLimbs : G' → List (Fin p)) (hlen : ∀ x, (ptLimbs x).length = 12)
    (hpt : Function.Injective ptLimbs) (skLimbs : ZMod n → Fin 8 → Fin p)
    (adv : UnforgeableAdversary
      (deployedDet (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs))
    (qS qH : ℕ) (hQ : adv.RomQueryBound qH qS) (hD : ∀ pk, SignDistinct (adv.main pk))
    (hqS : qS < p ^ 5) :
    let adv₂ : UnforgeableAdversary (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs) :=
      ⟨adv.main⟩
    let advF := skFinder (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs adv₂
    let eps₂ := unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) adv₂
    let epsF := unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) advF
    let e₂ := eps₂ - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    let eF := epsF - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + 1 + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) adv ^ 2 ≤
        r2E ^ qS * (eps₂ + epsF) ∧
      e₂ * (e₂ / ((qH + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
        Pr{let x ← dlogExperiment g' (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G' g'
          Wallet.Refine.encode (G' × Msg (Fin p))
          (Deployed.reduce (ZMod n) G' g' Wallet.Refine.encode (G' × Msg (Fin p))
            ⟨(wrap (ZMod n) G' g' Wallet.Refine.encode ptLimbs adv₂).main⟩) (qH + qS))}[
              x = true] ∧
      eF * (eF / ((qH + 1 + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
        Pr{let x ← dlogExperiment g' (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G' g'
          Wallet.Refine.encode (G' × Msg (Fin p))
          (Deployed.reduce (ZMod n) G' g' Wallet.Refine.encode (G' × Msg (Fin p))
            ⟨(wrap (ZMod n) G' g' Wallet.Refine.encode ptLimbs advF).main⟩) (qH + 1 + qS))}[
              x = true] := by
  intro adv₂ advF eps₂ epsF e₂ eF
  obtain ⟨-, h2, h3⟩ := deployed_det_euf_cma_closed G' g' hg ptLimbs hlen hpt skLimbs adv qS qH
    hQ hD hqS
  refine ⟨?_, h2, h3⟩
  -- W0 → W1: the deterministic signer is the fresh-digest signer up to `BAD`.
  have h0 := det_le_fresh_or_bad (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs hlen adv hD
    (fun z => z.wins = true)
  -- W1 → W2: the Rényi hop on the event `win ∨ BAD`.
  have h1 := renyi_trunc G' g' ptLimbs adv₂ qH qS hQ
    (fun z => z.1.wins = true ∨ ∃ m, (z.2 (nonceLimbs ptLimbs z.1.pk m (skLimbs z.1.sk))).isSome)
  -- W2: `BAD` is the adversary event `ADVQ`, bounded by `skFinder`.
  have hcard : qS < Fintype.card (Msg (Fin p)) := by
    simpa [Msg, Fintype.card_fun, Fintype.card_fin] using hqS
  have hF := advq_le_skFinder (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs hlen adv₂
    (fun pk => (hQ pk).2) hcard
  have hbad : Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
      (unforgeableTranscriptExperiment adv₂)).run ∅}[
        ∃ m, (z.2 (nonceLimbs ptLimbs z.1.pk m (skLimbs z.1.sk))).isSome] ≤ epsF := by
    refine le_trans (prEvent_mono _ _ (fun z => False ∨
      ∃ m, (z.2 (nonceLimbs ptLimbs z.1.pk m (skLimbs z.1.sk))).isSome) fun z h => Or.inr h) ?_
    refine ((bad_le_adv_queried (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs hlen
      (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs) ($ᵗ ZMod n)
      (sign_deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs) rfl adv₂.main
      (fun _ => False)).trans (prEvent_mono _ _ _ fun z h => h.resolve_left id)).trans hF
  have hwin : Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
      (unforgeableTranscriptExperiment adv₂)).run ∅}[z.1.wins = true] = eps₂ :=
    (unforgeableAdvantage_rom_eq adv₂).symm
  rw [unforgeableAdvantage_rom_eq]
  calc _ ≤ _ := pow_le_pow_left₀ zero_le h0 2
    _ ≤ _ := h1
    _ ≤ r2E ^ qS * (eps₂ + epsF) := by
        gcongr
        refine (prEvent_or_le _ _ _).trans ?_
        rw [hwin]
        gcongr

end det

end Wallet.Refine.Renyi
