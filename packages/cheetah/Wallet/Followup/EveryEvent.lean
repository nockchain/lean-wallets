import Wallet.Instance.Euf

/-!
# Every-event W0 → W2 corollary (nonce reduction)

`det_le_fresh_or_bad` (W0 → W1, transcript events) composed with `max_ratio_trunc`
(W1 → W2, events on transcript + cache): for **every** transcript event `E`,
`Pr[E | deployedDet] ≤ ρ ^ qS · Pr[E ∨ BAD | deployedLimb]`,
where `BAD` reads the final limb cache of the `deployedLimb` run (some message `m` has its nonce
preimage `xy pk ++ m ++ skLimbs sk` already in the cache). The event `E ∨ BAD` is one event on
transcript + cache, so `max_ratio_trunc` applies to it directly; the types line up.
-/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg DiffieHellman
open scoped ENNReal

namespace Wallet.Followup

open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Refine.KeyPrefixGame Wallet.Refine.MaxRatio
  Wallet.Refine.NonceShared

attribute [local irreducible] Wallet.Cheetah.p Wallet.Cheetah.Curve.n

/-- **Every-event form of nonce reduction** (generic level). For a forger `adv` against `deployedDet`
with `qS` signing and `qH` hash queries and pairwise distinct signing messages, and every event
`E` on its transcript:
`Pr[E | deployedDet] ≤ ρ ^ qS · Pr[E ∨ BAD | deployedLimb]`, `ρ = Nonce.rho = 3 n / p ^ 4`,
`BAD` = the final limb cache answers a nonce point of the true key. -/
theorem det_every_event {G' : Type} [SampleableType (ZMod n)] [Fact (Nat.Prime n)]
    [AddCommGroup G'] [Module (ZMod n) G'] [SampleableType G'] [DecidableEq G']
    [SampleableType Wallet.Refine.Dig]
    (g' : G') (ptLimbs : G' → List (Fin p)) (hlen : ∀ x, (ptLimbs x).length = 12)
    (skLimbs : ZMod n → Fin 8 → Fin p)
    (adv : UnforgeableAdversary
      (deployedDet (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs))
    (qS qH : ℕ) (hQ : adv.RomQueryBound qH qS) (hD : ∀ pk, SignDistinct (adv.main pk))
    (E : UnforgeableTranscript (Msg (Fin p)) G' (ZMod n) (ZMod n × ZMod n) → Prop) :
    Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
        (unforgeableTranscriptExperiment adv)).run ∅}[E z.1] ≤
      Wallet.Refine.Nonce.rho ^ qS *
        Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
          (unforgeableTranscriptExperiment
            (sigAlg := deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs)
            ⟨adv.main⟩)).run ∅}[
          E z.1 ∨ ∃ m, (z.2 (Wallet.Refine.Nonce.nonceLimbs ptLimbs z.1.pk m
            (skLimbs z.1.sk))).isSome] := by
  have h0 := det_le_fresh_or_bad (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs hlen adv hD E
  have h1 := max_ratio_trunc G' g' ptLimbs (⟨adv.main⟩ : UnforgeableAdversary
    (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs)) qH qS hQ
    (fun z => E z.1 ∨ ∃ m, (z.2 (Wallet.Refine.Nonce.nonceLimbs ptLimbs z.1.pk m
      (skLimbs z.1.sk))).isSome)
  exact h0.trans h1

end Wallet.Followup

namespace Wallet.Instance

open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Refine.KeyPrefixGame Wallet.Refine.NonceShared

variable [SampleableType Wallet.Refine.Dig]

/-- **Every-event form of nonce reduction at the Cheetah instance**: for every transcript event `E`,
`Pr[E | deployedDet] ≤ ρ ^ qS · Pr[E ∨ BAD | deployedLimb]` (see `Followup.det_every_event`). -/
theorem cheetah_det_every_event (skLimbs : ZMod n → Fin 8 → Fin p)
    (adv : UnforgeableAdversary (deployedDet (ZMod n) G g Wallet.Refine.encode ptLimbs skLimbs))
    (qS qH : ℕ) (hQ : adv.RomQueryBound qH qS) (hD : ∀ pk, SignDistinct (adv.main pk))
    (E : UnforgeableTranscript (Msg (Fin p)) G (ZMod n) (ZMod n × ZMod n) → Prop) :
    Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
        (unforgeableTranscriptExperiment adv)).run ∅}[E z.1] ≤
      Wallet.Refine.Nonce.rho ^ qS *
        Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
          (unforgeableTranscriptExperiment
            (sigAlg := deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs)
            ⟨adv.main⟩)).run ∅}[
          E z.1 ∨ ∃ m, (z.2 (Wallet.Refine.Nonce.nonceLimbs ptLimbs z.1.pk m
            (skLimbs z.1.sk))).isSome] :=
  Wallet.Followup.det_every_event g ptLimbs ptLimbs_length skLimbs adv qS qH hQ hD E

end Wallet.Instance
