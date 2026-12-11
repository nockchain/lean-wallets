import Wallet.Refine.KeyPrefixGame

/-!
# The deployed deterministic nonce (nonce reduction)

The modelled signer derives `r = trunc (H (xy pk ++ m ++ sk))` on the **same** random oracle on
limb lists as the challenge `c = trunc (H (xy R ++ xy pk ++ m))`.

Proved here (kernel-checked):

* `nonceLimbs_length`, `nonceLimbs_ne_limbs`: nonce preimages (12 + 5 + 8 = 25 limbs) and
  challenge preimages (29 limbs) never coincide;
* `nonceLimbs_injective`: for fixed `pk`, `sk`, distinct messages give distinct nonce preimages;
* `fibre_div_card_le`: per signature, `Pr[trunc d = c] ≤ ρ · (1 / n)` for a uniform digest `d`,
  with `ρ := 3 p · n / |Dig|`;
* `rho_eq`: `ρ = 3 n / p ^ 4`; `rho_bounds`: `1.4407 < 3 n / p ^ 4 < 1.441` (by `norm_num` from
  the kernel values of `p`, `n`).

## The rest of the nonce reduction (proved in later modules of this package)

Worlds, for one deployed adversary `A` over the limb oracle:
* W0: the deployed signer, nonce read off the shared limb oracle at `nonceLimbs pk m sk`;
* W1: the signer draws `r = trunc d` from a fresh uniform digest `d` per signing query;
* W2: the signer draws `r` uniform in `F` (this is `deployedLimb`, the uniform-nonce scheme).

1. **W1 ≤ ρ^qS · W2, every event** (the max-ratio theorem proper): proved as
   `Wallet.Refine.MaxRatio.max_ratio_trunc`. It is an induction on `A` with the signing-query bound,
   through `simulateQ romImpl` of `runWithSigningOracle`; per signing step
   `𝒟[trunc <$> $ᵗ Dig] ≤ ρ • 𝒟[$ᵗ F]` (from `fibre_div_card_le`), then
   `prEvent_bind_eq_lintegral` + `lintegral_smul_measure`.
2. **W0 vs W1** is NOT an equality in the ROM and **the statement without
   a bad-event term is false for W0.** The adversary may query the limb oracle at `nonceLimbs pk m sk'` for a guess
   `sk'`. Counterexample to `Pr[E | W0] ≤ ρ^qS · Pr[E | W2]` for all `E`, at `qS = 1`: `A` guesses
   `sk'`, queries `H (nonceLimbs pk m sk')`, asks for a signature on `m`, and
   `E := sk' • g = pk ∧ s - c * sk' = trunc (H (nonceLimbs pk m sk'))`. Then
   `Pr[E | W0] = Pr[sk' = sk] ≈ 1/n` but `Pr[E | W2] ≈ 1/n · 1/n·ρ`, ratio about `n / ρ`.
   Honest form: W0 and W1 agree until `bad :=` "`A` queries a nonce preimage of the
   true `sk`" (and the signing messages are distinct: W0 repeats a signature on a repeated `m`,
   W1 does not), giving `Pr[E | W0] ≤ ρ^qS · Pr[E ∨ bad | W2]`, with `Pr[bad | W2]` a key-recovery
   term (`skFinder`: `≤ Adv(skFinder) + 4/n`). The agreement-until-bad statement is proved as
   `Wallet.Refine.NonceShared.det_le_fresh_or_bad` (typed split of the limb oracle into nonce and
   challenge points, `QueryImpl.DominatedUntilBad` between the shared and a private nonce table, and the
   distinct-message hypothesis `SignDistinct`); the key-recovery term is bounded by
   `Wallet.Refine.SkFinder.advq_le_skFinder`.
3. Composition with `deployed_euf_cma_keyprefixed_trunc`: the every-event corollary
   `Wallet.Followup.det_every_event` (instance `Wallet.Instance.cheetah_det_every_event`).

LIMITS (computed in python, NOT kernel-checked): `log₂ ρ = 0.52685` bits per signature; `ρ^qS`
reaches `2^64` at `qS = 122` and `2^128` at `qS = 243`. Against the forking bound's floor
`≈ (qH + qS + 1) · 3/p^4 ≈ qH · 2^-254.4`, `ρ^qS · floor ≥ 1` once
`qS ≥ (254.4 - log₂ qH) / 0.527`, e.g. `qS ≈ 361` at `qH = 2^64`; the useful range is far smaller.
-/

set_option autoImplicit false

open scoped ENNReal

namespace Wallet.Refine.Nonce

open Wallet.Refine.KeyPrefixGame

section limbs

variable {G L : Type} (ptLimbs : G → List L)

/-- The deployed nonce preimage `xy pk ++ m ++ sk` with an 8-limb secret key. -/
def nonceLimbs (pk : G) (m : Msg L) (sk : Fin 8 → L) : List L :=
  ptLimbs pk ++ List.ofFn m ++ List.ofFn sk

theorem nonceLimbs_length (hlen : ∀ x, (ptLimbs x).length = 12) (pk : G) (m : Msg L)
    (sk : Fin 8 → L) : (nonceLimbs ptLimbs pk m sk).length = 25 := by
  simp [nonceLimbs, hlen]

theorem limbs_length (hlen : ∀ x, (ptLimbs x).length = 12) (t : Pt G L) :
    (limbs ptLimbs t).length = 29 := by
  simp [limbs, hlen]

/-- **Nonce and challenge preimages are disjoint** (25 against 29 limbs). -/
theorem nonceLimbs_ne_limbs (hlen : ∀ x, (ptLimbs x).length = 12) (pk : G) (m : Msg L)
    (sk : Fin 8 → L) (t : Pt G L) : nonceLimbs ptLimbs pk m sk ≠ limbs ptLimbs t := by
  intro h
  have := congrArg List.length h
  rw [nonceLimbs_length ptLimbs hlen, limbs_length ptLimbs hlen] at this
  exact absurd this (by norm_num)

/-- The nonce preimage determines `(pk, m, sk)`; in particular distinct messages under one key
give distinct preimages. -/
theorem nonceLimbs_injective (hlen : ∀ x, (ptLimbs x).length = 12)
    (hinj : Function.Injective ptLimbs) {pk pk' : G} {m m' : Msg L} {sk sk' : Fin 8 → L}
    (h : nonceLimbs ptLimbs pk m sk = nonceLimbs ptLimbs pk' m' sk') :
    pk = pk' ∧ m = m' ∧ sk = sk' := by
  simp only [nonceLimbs] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [hlen])
  obtain ⟨h3, h4⟩ := List.append_inj h1 (by simp [hlen])
  exact ⟨hinj h3, List.ofFn_injective h4, List.ofFn_injective h2⟩

end limbs

section ratio

open Wallet.Cheetah Wallet.Cheetah.Curve

/-- The max ratio of the pushforward of a uniform digest under `trunc` to uniform on `ZMod n`:
`ρ := κ · |F| / |Dig|` with the fibre bound `κ = 3 p`. -/
noncomputable def rho : ℝ≥0∞ := ((3 * p : ℕ) : ℝ≥0∞) * (n : ℝ≥0∞) / Fintype.card Wallet.Refine.Dig

attribute [local irreducible] Wallet.Cheetah.p Wallet.Cheetah.Curve.n

theorem rho_eq : rho = 3 * (n : ℝ≥0∞) / (p : ℝ≥0∞) ^ 4 := by
  rw [rho, mul_comm, mul_div_assoc, Wallet.Refine.kappa_div_card, ← mul_div_assoc, mul_comm]

/-- **Per-signature domination**: a uniform digest truncates to any fixed `c` with probability
at most `ρ · (1 / n)`. -/
theorem fibre_div_card_le (c : ZMod n) :
    ((Finset.univ.filter fun d : Wallet.Refine.Dig => Wallet.Refine.encode d = c).card :
        ℝ≥0∞) / Fintype.card Wallet.Refine.Dig ≤ rho * (n : ℝ≥0∞)⁻¹ := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast Wallet.Refine.n_pos.ne'
  have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  rw [rho, mul_comm ((3 * p : ℕ) : ℝ≥0∞), mul_div_assoc, mul_comm, ← mul_assoc,
    ENNReal.inv_mul_cancel hn0 hnt, one_mul]
  gcongr
  exact_mod_cast Wallet.Refine.card_fibre_le c

/-- **The constant**: `1.4407 < 3 n / p ^ 4 < 1.441`, from the kernel values of `p` and `n`. -/
theorem rho_bounds : (14407 / 10000 : ℚ) < 3 * (n : ℚ) / (p : ℚ) ^ 4 ∧
    3 * (n : ℚ) / (p : ℚ) ^ 4 < 1441 / 1000 := by
  unfold n p
  constructor <;> rw [div_lt_div_iff₀ (by norm_num) (by norm_num)] <;> norm_num

end ratio

end Wallet.Refine.Nonce
