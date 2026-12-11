import Wallet.Refine.Deployed

/-!
# Key generation rejecting `sk = 0` costs at most `1 / |F|` (item 2)

VCVio's discrete-log key generation (`dlogGenerable`) samples `sk` uniformly in `F`; the modelled
wallet never uses `sk = 0`. `withNonzeroKey alg` is `alg` with key generation uniform on
`{sk ≠ 0}`; signing and verification are unchanged. For any scheme whose key generation is
`dlogGenerable`, in the Fiat-Shamir random-oracle runtime,
`Adv(withNonzeroKey alg, A) ≤ Adv(alg, A) + 1 / |F|` (`unforgeableAdvantage_withNonzeroKey_le`).
-/

open OracleComp OracleSpec DiffieHellman FiatShamir SignatureAlg
open scoped ENNReal

namespace Wallet.Refine.Keygen

variable {F : Type} [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
variable {G : Type} [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]
variable (g : G) (M : Type) [DecidableEq M]

instance nonzeroNonempty : Nonempty {x : F // x ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩

/-- Uniform sampling of nonzero scalars. -/
noncomputable instance nonzeroSampleable : SampleableType {x : F // x ≠ 0} :=
  SampleableType.subtype F (fun x => x ≠ 0)

/-- `alg` with key generation uniform on nonzero secret keys. -/
noncomputable def withNonzeroKey {S : Type}
    (alg : SignatureAlg (OracleComp (unifSpec + (M × G →ₒ Dig))) M G F S) :
    SignatureAlg (OracleComp (unifSpec + (M × G →ₒ Dig))) M G F S where
  keygen := monadLift ((fun sk : {x : F // x ≠ 0} => (sk.1 • g, sk.1)) <$> ($ᵗ {x : F // x ≠ 0}))
  sign := alg.sign
  verify := alg.verify

/-- The arithmetic of the bound: `S / (N - 1) ≤ S' / N + 1 / N` when `S ≤ S'` and
`S ≤ N - 1`. -/
theorem inv_mul_le_aux (N : ℕ) (hN : 2 ≤ N) (S S' : ℝ≥0∞) (hSS' : S ≤ S')
    (hS : S ≤ ((N - 1 : ℕ) : ℝ≥0∞)) :
    ((N - 1 : ℕ) : ℝ≥0∞)⁻¹ * S ≤ (N : ℝ≥0∞)⁻¹ * S' + (N : ℝ≥0∞)⁻¹ := by
  have hSt : S ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) hS
  have ha0 : ((N - 1 : ℕ) : ℝ≥0∞) ≠ 0 := by
    have : (N - 1 : ℕ) ≠ 0 := by omega
    exact_mod_cast this
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by
    have : N ≠ 0 := by omega
    exact_mod_cast this
  refine le_trans ?_ (add_le_add (by gcongr : (N : ℝ≥0∞)⁻¹ * S ≤ (N : ℝ≥0∞)⁻¹ * S') le_rfl)
  -- reduce to reals
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]
  have hs0 : 0 ≤ S.toReal := ENNReal.toReal_nonneg
  have hsle : S.toReal ≤ ((N - 1 : ℕ) : ℝ) := by
    have := (ENNReal.toReal_le_toReal hSt (ENNReal.natCast_ne_top _)).2 hS
    rwa [ENNReal.toReal_natCast] at this
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hcast] at hsle ⊢
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hpos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  rw [inv_mul_eq_div, inv_mul_eq_div, div_le_iff₀ hpos]
  have hrw : (S.toReal / N + (N : ℝ)⁻¹) * ((N : ℝ) - 1) = (S.toReal + 1) * ((N : ℝ) - 1) / N := by
    field_simp
  rw [hrw, le_div_iff₀ hNpos]
  nlinarith

omit [SampleableType F] in
/-- The average over nonzero keys exceeds the average over all keys by at most `1 / |F|`. -/
theorem sum_nonzero_le [Fintype {x : F // x ≠ 0}] (P : F → ℝ≥0∞) (hP : ∀ x, P x ≤ 1) :
    ∑ x : {x : F // x ≠ 0}, (Fintype.card {x : F // x ≠ 0} : ℝ≥0∞)⁻¹ * P x.1 ≤
      ∑ x : F, (Fintype.card F : ℝ≥0∞)⁻¹ * P x + (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  have hcard : Fintype.card {x : F // x ≠ 0} = Fintype.card F - 1 := by
    rw [Fintype.card_subtype_compl (fun x : F => x = 0), Fintype.card_subtype_eq]
  have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [← Finset.mul_sum, ← Finset.mul_sum, hcard]
  refine inv_mul_le_aux _ h2 _ _ ?_ ?_
  · rw [← Finset.sum_subtype (Finset.univ.filter fun x : F => x ≠ 0) (by simp) P]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  · calc ∑ x : {x : F // x ≠ 0}, P x.1 ≤ ∑ _x : {x : F // x ≠ 0}, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun x _ => hP x.1
      _ = ((Fintype.card F - 1 : ℕ) : ℝ≥0∞) := by simp [hcard]

variable {S : Type} (alg : SignatureAlg (OracleComp (unifSpec + (M × G →ₒ Dig))) M G F S)

omit [Fintype F] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- The advantage of an experiment that starts by a lifted key generation is an average over
keys. -/
theorem advantage_eq_bind (hdec : DecidableEq (M × G)) {alg' : SignatureAlg
      (OracleComp (unifSpec + (M × G →ₒ Dig))) M G F S}
    (adv' : UnforgeableAdversary alg') (gen : ProbComp (G × F))
    (K : G × F → OracleComp (unifSpec + (M × G →ₒ Dig)) Bool)
    (hexp : unforgeableExperiment adv' = monadLift gen >>= K) :
    unforgeableAdvantage (ProbCompRuntime.rom (M × G →ₒ Dig) ∅) adv' =
      Pr{let b ← (gen >>= fun z => (simulateQ (M × G →ₒ Dig).romImpl (K z)).run' ∅)}[
        b = true] := by
  rw [unforgeableAdvantage, ProbCompRuntime.rom_evalDist, hexp, simulateQ_bind, StateT.run'_eq,
    StateT.run_bind]
  rw [show (monadLift gen : OracleComp (unifSpec + (M × G →ₒ Dig)) (G × F)) = liftM gen from rfl,
    simulateQ_romImpl_liftM_run, bind_map_left, ← prEvent_eq_evalDist_singleton]
  simp only [StateT.run'_eq, map_bind]

@[simp] theorem withNonzeroKey_runWithSigningOracle :
    (withNonzeroKey g M alg).runWithSigningOracle = alg.runWithSigningOracle := rfl

@[simp] theorem withNonzeroKey_verify : (withNonzeroKey g M alg).verify = alg.verify := rfl

/-- **Nonzero keys cost at most `1 / |F|`.** -/
theorem unforgeableAdvantage_withNonzeroKey_le
    (hkg : alg.keygen = monadLift (dlogGenerable F g).gen) (adv : UnforgeableAdversary alg) :
    unforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := Dig) M)
        (⟨adv.main⟩ : UnforgeableAdversary (withNonzeroKey (g := g) (M := M) alg)) ≤
      unforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := Dig) M) adv +
        (Fintype.card F : ℝ≥0∞)⁻¹ := by
  simp only [FiatShamir.runtime, FiatShamir.runtimeWithCache]
  rw [advantage_eq_bind M _ adv _ _ (by rw [unforgeableExperiment, hkg]),
    advantage_eq_bind M _ (⟨adv.main⟩ : UnforgeableAdversary (withNonzeroKey (g := g) (M := M) alg)) _ _ rfl]
  simp only [dlogGenerable, bind_assoc, pure_bind, bind_map_left,
    withNonzeroKey_runWithSigningOracle, withNonzeroKey_verify]
  rw [prEvent_bind_eq_sum_fintype, prEvent_bind_eq_sum_fintype]
  simp only [SampleableType.prEvent_uniformSample_eq_singleton]
  refine le_trans ?_ (sum_nonzero_le (F := F) _ fun _ => prEvent_le_one _)
  exact le_of_eq (Finset.sum_congr rfl fun x _ => rfl)

end Wallet.Refine.Keygen
