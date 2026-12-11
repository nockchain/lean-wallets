import Wallet.Instance.Euf

/-!
# Pinning `skLimbs` to the deployed 8-limb encoding

The model feeds the nonce hash the secret scalar as 8 limbs of 32 bits
(`atom-to-t8`: `rip 5`, padded to 8): limb `i` is `(sk / 2^(32 i)) % 2^32`. `deployedSkLimbs`
is that encoding on `ZMod n`; it is injective (`sk.val < n < 2^256`), so the classical choice in
`SkFinder.findSk` is determined by the logged nonce preimage and is no DLog oracle.
-/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg DiffieHellman
open scoped ENNReal

namespace Wallet.Followup

open Wallet.Cheetah Wallet.Cheetah.Curve

theorem two_pow_32_lt_p : 2 ^ 32 < Wallet.Cheetah.p := by
  unfold Wallet.Cheetah.p; norm_num

theorem n_lt_two_pow_256 : Wallet.Cheetah.Curve.n < 2 ^ 256 := by
  unfold Wallet.Cheetah.Curve.n; norm_num

/-- Base-`2^32` digit `i` of `v`. -/
def digit (v i : ℕ) : ℕ := (v / 2 ^ (32 * i)) % 2 ^ 32

/-- The deployed secret-key encoding: 8 limbs of 32 bits, little-endian. -/
def deployedSkLimbs (sk : ZMod Wallet.Cheetah.Curve.n) : Fin 8 → Fin Wallet.Cheetah.p :=
  fun i => ⟨digit sk.val i.val, lt_trans (Nat.mod_lt _ (by positivity)) two_pow_32_lt_p⟩

theorem digits_determine (v w : ℕ) (h : ∀ i < 8, digit v i = digit w i) (hv : v < 2 ^ 256)
    (hw : w < 2 ^ 256) : v = w := by
  have key : ∀ k, k ≤ 8 → v % (2 ^ 32) ^ k = w % (2 ^ 32) ^ k := by
    intro k
    induction k with
    | zero => intro _; simp [Nat.mod_one]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := h k (by omega)
      unfold digit at h2
      have e : ∀ x : ℕ, x % (2 ^ 32) ^ (k + 1) =
          x % (2 ^ 32) ^ k + (2 ^ 32) ^ k * (x / (2 ^ 32) ^ k % 2 ^ 32) :=
        fun x => Nat.mod_pow_succ
      have hp : (2 ^ 32) ^ k = 2 ^ (32 * k) := by rw [← pow_mul]
      rw [e v, e w, h1, hp, h2]
  have := key 8 le_rfl
  have e : ((2 : ℕ) ^ 32) ^ 8 = 2 ^ 256 := by norm_num
  rwa [e, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hw] at this

theorem deployedSkLimbs_injective : Function.Injective deployedSkLimbs := by
  intro a b hab
  have hd : ∀ i < 8, digit a.val i = digit b.val i := fun i hi => by
    have := congrFun hab ⟨i, hi⟩
    simpa [deployedSkLimbs, Fin.ext_iff] using this
  have hn : 0 < Wallet.Cheetah.Curve.n := by unfold Wallet.Cheetah.Curve.n; norm_num
  have : NeZero Wallet.Cheetah.Curve.n := ⟨hn.ne'⟩
  have := digits_determine a.val b.val hd
    (lt_trans (ZMod.val_lt a) n_lt_two_pow_256) (lt_trans (ZMod.val_lt b) n_lt_two_pow_256)
  exact ZMod.val_injective _ this

section finder

open Wallet.Refine Wallet.Refine.SkFinder Wallet.Refine.Nonce

variable [Fact (Nat.Prime Wallet.Cheetah.Curve.n)] [SampleableType (ZMod n)]
  {G' : Type} [AddCommGroup G'] [Module (ZMod n) G'] [DecidableEq G'] [SampleableType G']
  {L : Type} [DecidableEq L]

/-- `findSk` only returns a key encoded in a logged nonce preimage of `pk`: the candidate is read
off a log entry (with an injective `skLimbs` the entry determines it). -/
theorem findSk_mem_log (g' : G') (ptLimbs : G' → List L) (skLimbs : ZMod n → Fin 8 → L)
    {pk : G'} {log : List (List L)} {sk' : ZMod n}
    (h : findSk (ZMod n) G' g' ptLimbs skLimbs pk log = some sk') :
    sk' • g' = pk ∧ ∃ m, nonceLimbs ptLimbs pk m (skLimbs sk') ∈ log := by
  classical
  unfold findSk at h
  split_ifs at h with he
  · cases h; exact he.choose_spec

/-- With the generator's scalar map injective, `findSk` returns exactly the true key `sk` as soon
as the log contains a nonce preimage of `pk` built from `sk`: it is a function of the log. -/
theorem findSk_eq_of_mem (g' : G') (hg : Function.Injective (· • g' : ZMod n → G'))
    (ptLimbs : G' → List L) (skLimbs : ZMod n → Fin 8 → L) {sk : ZMod n} {log : List (List L)}
    (m : Wallet.Refine.KeyPrefixGame.Msg L) (hm : nonceLimbs ptLimbs (sk • g') m (skLimbs sk) ∈ log) :
    findSk (ZMod n) G' g' ptLimbs skLimbs (sk • g') log = some sk := by
  obtain ⟨sk', hs, _⟩ := findSk_spec (ZMod n) G' g' ptLimbs skLimbs (log := log) rfl ⟨m, hm⟩
  rw [hs]; exact congrArg some (hg ‹sk' • g' = sk • g'›)

end finder

end Wallet.Followup

namespace Wallet.Instance

open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Refine.KeyPrefixGame Wallet.Refine.NonceShared
variable [SampleableType Wallet.Refine.Dig]

/-- **`cheetah_det_euf_cma_closed` at the deployed secret-key encoding.** `skLimbs :=
Followup.deployedSkLimbs` (8 limbs of 32 bits, injective: `Followup.deployedSkLimbs_injective`).
With an injective encoding, `skFinder`'s classical choice of `sk'` is determined by the logged
query (`Followup.findSk_mem_log`, `Followup.findSk_eq_of_mem`), so no DLog oracle hides in `ε_F`;
running time of `skFinder` is still not modelled. -/
theorem cheetah_det_euf_cma_closed_deployed
    (adv : UnforgeableAdversary (deployedDet (ZMod n) G g Wallet.Refine.encode ptLimbs
      Wallet.Followup.deployedSkLimbs))
    (qS qH : ℕ) (hQ : adv.RomQueryBound qH qS) (hD : ∀ pk, SignDistinct (adv.main pk))
    (hqS : qS < p ^ 5) :
    let adv₂ : UnforgeableAdversary (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs) :=
      ⟨adv.main⟩
    let advF := Wallet.Refine.SkFinder.skFinder (ZMod n) G g Wallet.Refine.encode ptLimbs Wallet.Followup.deployedSkLimbs adv₂
    let eps₂ := unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) adv₂
    let epsF := unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) advF
    let e₂ := eps₂ - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    let eF := epsF - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + 1 + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) adv ≤
        Wallet.Refine.Nonce.rho ^ qS * eps₂ + Wallet.Refine.Nonce.rho ^ qS * epsF ∧
      e₂ * (e₂ / ((qH + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
        Pr{let x ← dlogExperiment g (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G g
          Wallet.Refine.encode (G × Msg (Fin p))
          (Wallet.Refine.Deployed.reduce (ZMod n) G g Wallet.Refine.encode (G × Msg (Fin p))
            ⟨(wrap (ZMod n) G g Wallet.Refine.encode ptLimbs adv₂).main⟩) (qH + qS))}[
              x = true] ∧
      eF * (eF / ((qH + 1 + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
        Pr{let x ← dlogExperiment g (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G g
          Wallet.Refine.encode (G × Msg (Fin p))
          (Wallet.Refine.Deployed.reduce (ZMod n) G g Wallet.Refine.encode (G × Msg (Fin p))
            ⟨(wrap (ZMod n) G g Wallet.Refine.encode ptLimbs advF).main⟩) (qH + 1 + qS))}[
              x = true] :=
  cheetah_det_euf_cma_closed Wallet.Followup.deployedSkLimbs adv qS qH hQ hD hqS

end Wallet.Instance
