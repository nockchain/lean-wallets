import Wallet.Refine.TruncFibre
import Wallet.Refine.Signer
import Wallet.Refine.Keygen
import Mathlib.Algebra.Field.ZMod

/-!
# The deployed-form EUF-CMA bound with every term explicit

`deployedFull` is the deployed Cheetah-form scheme at the level of a generic group: key generation
uniform on **nonzero** secret keys, the **direct** signer (`R = r • g`, `c = encode (H (m, R))`,
`s = r + c * sk`, one hash query), signatures `(c, s)`, verification `c = encode (H (m, s•g − c•pk))`.
`deployed_euf_cma_full` composes

* `Keygen.unforgeableAdvantage_withNonzeroKey_le` (the `1 / |F|` key term),
* `Signer.unforgeableAdvantage_direct_eq` (signer identification),
* `Deployed.deployed_euf_cma` (`(c, s)` → `(R, z)` with `qH ↦ qH + qS`, then the separated forking
  bound of `Wallet.Sep`).

`deployed_euf_cma_full_trunc` instantiates the challenge encoding with the deployed
`trunc-g-order` on 5-limb digests, where `κ / |Dig| = 3 / p ^ 4`. The group stays generic (the
Cheetah curve group needs the ported Weierstrass model). `digEquiv` bridges the `Fin p` digests
used here and `ZMod p` digests.

Not covered (labels): the adversary-side key-prefix transfer (`KeyPrefix.lean` covers the
scheme side only), the deterministic nonce, and the signer's failure and range checks.
-/

open OracleComp OracleSpec DiffieHellman FiatShamir Schnorr SignatureAlg
open scoped ENNReal

namespace Wallet.Refine.Full

open Wallet.Refine.Deployed Wallet.Refine.Signer Wallet.Refine.Keygen

variable (F : Type) [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
variable (G : Type) [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]
variable (g : G) (encode : Dig → F) (M : Type) [DecidableEq M]

/-- The deployed-form scheme: nonzero keys, direct signer, `(c, s)` signatures. -/
noncomputable abbrev deployedFull :=
  withNonzeroKey (g := g) (M := M) (direct F G g encode M)

/-- **EUF-CMA of the deployed form, all terms explicit.** For a forger making `qS` signing and
`qH` hash queries, with `ε` its advantage,
`ε' := ε - (1/|F| + qS (2 qS + qH) / |F|)` satisfies
`ε' (ε' / (qH + qS + 1) - κ / |Dig|) ≤ Pr[the named reduction solves DLog]`. -/
theorem deployed_euf_cma_full [Fintype Dig] [Inhabited Dig]
    (hg : Function.Bijective (· • g : F → G)) (κ : ℕ)
    (hκ : ∀ c : F, (Finset.univ.filter fun d : Dig => encode d = c).card ≤ κ)
    (adv : UnforgeableAdversary (deployedFull F G g encode M)) (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := G) (Chal := Dig)
      (S' := F × F) (oa := adv.main pk) qS qH) :
    let eps := unforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := Dig) M) adv -
      ((Fintype.card F : ℝ≥0∞)⁻¹ +
        (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((Fintype.card F : ℝ≥0∞)⁻¹))
    eps * (eps / ((qH + qS : ℕ) + 1 : ENNReal) - (κ : ℝ≥0∞) / Fintype.card Dig) ≤
      Pr{let x ← dlogExperiment g (Wallet.Sep.SchnorrSep.dlogReductionSep F G g encode M
        (reduce F G g encode M ⟨adv.main⟩) (qH + qS))}[x = true] := by
  intro eps
  have h := deployed_euf_cma F G g encode M hg κ hκ ⟨adv.main⟩ qS qH hQ
  refine le_trans ?_ h
  -- the advantage chain
  have hkey := unforgeableAdvantage_withNonzeroKey_le (g := g) (M := M)
    (direct F G g encode M) rfl (⟨adv.main⟩ : UnforgeableAdversary (direct F G g encode M))
  have hsig := unforgeableAdvantage_direct_eq F G g encode M
    (⟨adv.main⟩ : UnforgeableAdversary (deployed F G g encode M))
  set X := (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((Fintype.card F : ℝ≥0∞)⁻¹)
  set A := unforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := Dig) M)
    (⟨adv.main⟩ : UnforgeableAdversary (deployed F G g encode M))
  have hle : eps ≤ A - X := by
    have h1 : unforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := Dig) M) adv ≤
        A + (Fintype.card F : ℝ≥0∞)⁻¹ := by
      rw [← hsig]; exact hkey
    refine tsub_le_iff_right.2 ?_
    calc unforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := Dig) M) adv
        ≤ A + (Fintype.card F : ℝ≥0∞)⁻¹ := h1
      _ ≤ (A - X + X) + (Fintype.card F : ℝ≥0∞)⁻¹ := by gcongr; exact le_tsub_add
      _ = A - X + ((Fintype.card F : ℝ≥0∞)⁻¹ + X) := by ring
  gcongr

section trunc

open Wallet.Cheetah Wallet.Cheetah.Curve

attribute [local irreducible] Wallet.Cheetah.p Wallet.Cheetah.Curve.n

/-- The digest bridge: `ZMod p` limbs and `Fin p` limbs. -/
noncomputable def digEquiv [NeZero p] : (Fin 5 → ZMod p) ≃ Wallet.Refine.Dig :=
  Equiv.arrowCongr (Equiv.refl _) (ZMod.finEquiv p).symm.toEquiv

theorem card_fibre_le_zmod [NeZero p] (c : ZMod n) :
    (Finset.univ.filter fun d : Fin 5 → ZMod p => Wallet.Refine.encode (digEquiv d) = c).card ≤
      3 * p := by
  classical
  refine le_trans ?_ (Wallet.Refine.card_fibre_le c)
  refine Finset.card_le_card_of_injOn digEquiv (fun d hd => ?_) (fun a _ b _ h => digEquiv.injective h)
  simpa using hd

instance digInhabited : Inhabited Wallet.Refine.Dig := ⟨fun _ => ⟨0, Wallet.Refine.p_pos⟩⟩

variable (G' : Type) [SampleableType (ZMod n)]
  [AddCommGroup G'] [Module (ZMod n) G'] [SampleableType G'] [DecidableEq G']
  [SampleableType Wallet.Refine.Dig]

/-- **The bound at the deployed `trunc-g-order` encoding**: `κ / |Dig| = 3 / p ^ 4`. -/
theorem deployed_euf_cma_full_trunc [hn : Fact (Nat.Prime n)] (g' : G') (hg : Function.Bijective (· • g' : ZMod n → G'))
    (adv : UnforgeableAdversary (deployedFull (ZMod n) G' g' Wallet.Refine.encode M)) (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := G')
      (Chal := Wallet.Refine.Dig) (S' := ZMod n × ZMod n) (oa := adv.main pk) qS qH) :
    let eps := unforgeableAdvantage
        (FiatShamir.runtime (Commit := G') (Chal := Wallet.Refine.Dig) M) adv -
      ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    eps * (eps / ((qH + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
      Pr{let x ← dlogExperiment g' (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G' g'
        Wallet.Refine.encode M (reduce (ZMod n) G' g' Wallet.Refine.encode M ⟨adv.main⟩)
        (qH + qS))}[x = true] := by
  have h := deployed_euf_cma_full (ZMod n) G' g' Wallet.Refine.encode M hg (3 * p)
    Wallet.Refine.card_fibre_le adv qS qH hQ
  rw [Wallet.Refine.kappa_div_card, ZMod.card] at h
  exact h

end trunc

end Wallet.Refine.Full
