import Wallet.Tx.AuthAbortHop
import Wallet.Tx.AuthAbort

/-! # Combining the two W1 abort halves (abort hop, the combination)

The per-query abort probability of the W1 run splits into two halves proved separately
(`abortNonce` via Hazard, `abortChalS` via a random-oracle union), on the shared definitions of
`Wallet.Tx.Auth.AbortHop`.  `abortEvent_le` takes the two half-bounds as **abstract** hypotheses and
combines them by a union over the sub-events.  `abortSlack qS qH = (9·qS + 6·qH)/p⁴` is the exact
per-key abort charge: the nonce half contributes `qS · 3/p⁴` (Hazard) and the
challenge/`s` half contributes `(qH + qS) · 6/p⁴` (RO-union — charged per distinct random-oracle key,
hence `qH + qS` rather than `qS`).  Both are discharged at the end by the delegated `abortNonce_le`
and `abortChalS_le` lemmas.
-/

set_option autoImplicit false
set_option maxRecDepth 10000

open OracleComp OracleSpec SignatureAlg Wallet.Cheetah Wallet.Cheetah.Curve
open Wallet.Refine Wallet.Refine.NonceShared Wallet.Refine.Nonce Wallet.Refine.KeyPrefixGame
open Wallet.Refine.MaxRatio
open scoped ENNReal BigOperators

namespace Wallet.Tx.Auth.AbortHop

variable [SampleableType Wallet.Refine.Dig]

/-- **Union of the two abort halves (abstract constants).**  The full W1 abort event is bounded by
the sum of any bounds on its two sub-events.  Rider-agnostic: valid for whatever `abortChalS` charge
`εC` the final accounting settles on. -/
theorem abortEvent_le (main : AdvMain) (εN εC : ℝ≥0∞)
    (hN : Pr{let z ← freshRun main}[abortNonce z] ≤ εN)
    (hC : Pr{let z ← freshRun main}[abortChalS z] ≤ εC) :
    Pr{let z ← freshRun main}[abortEvent z] ≤ εN + εC :=
  (prEvent_or_le _ _ _).trans (add_le_add hN hC)

/-- **The exact per-key abort charge**: `(9·qS + 6·qH)/p⁴`, with `qS` the
per-key signing-query budget and `qH` the hash-query budget (verbatim `RomQueryBound` quantities).
The `6·qH/p⁴` part is charged per distinct random-oracle key (see the headline docstring). -/
noncomputable def abortSlack (qS qH : ℕ) : ℝ≥0∞ := (9 * (qS : ℝ≥0∞) + 6 * qH) / (p : ℝ≥0∞) ^ 4

/-- **The exact abort bound.**  With the nonce half `qS · 3/p⁴` (Hazard) and the challenge/`s` half
`(qH + qS) · 6/p⁴` (RO-union, per distinct random-oracle key), the full W1 abort event is bounded by
the exact `abortSlack qS qH = (9·qS + 6·qH)/p⁴`. -/
theorem abortEvent_le_slack (main : AdvMain) (qS qH : ℕ)
    (hN : Pr{let z ← freshRun main}[abortNonce z] ≤ (qS : ℝ≥0∞) * (3 / (p : ℝ≥0∞) ^ 4))
    (hC : Pr{let z ← freshRun main}[abortChalS z] ≤ ((qH : ℝ≥0∞) + qS) * (6 / (p : ℝ≥0∞) ^ 4)) :
    Pr{let z ← freshRun main}[abortEvent z] ≤ abortSlack qS qH := by
  refine (abortEvent_le main _ _ hN hC).trans (le_of_eq ?_)
  rw [abortSlack, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

omit [SampleableType Wallet.Refine.Dig] in
/-- **Per-key W1 split** (over an abstract W1 run, parameterized on the single-key and abort inputs).
From a `det_le_fresh_or_bad` bound on `lhs` by the W1 probability of `(win ∨ abort) ∨ BAD`, a
`max_ratio` bound on the W1 win by `tier1win`, and a bound on the W1 abort by `sl`, the per-key
quantity is `tier1win + sl + Pr[BAD | W1]` — a **single** `Pr[BAD]` term (requirement 1), with
the abort charged once in W1 via the union event `win ∨ abort`. -/
theorem perKey_split (run : ProbComp (Transcript × Cache)) (lhs tier1win sl : ℝ≥0∞)
    (badPred : Transcript × Cache → Prop)
    (hDet : lhs ≤ Pr{let z ← run}[(z.1.wins = true ∨ abortEvent z) ∨ badPred z])
    (hWin : Pr{let z ← run}[z.1.wins = true] ≤ tier1win)
    (hAbort : Pr{let z ← run}[abortEvent z] ≤ sl) :
    lhs ≤ tier1win + sl + Pr{let z ← run}[badPred z] := by
  have h1 := prEvent_or_le run (fun z => z.1.wins = true ∨ abortEvent z) badPred
  have h2 := prEvent_or_le run (fun z => z.1.wins = true) abortEvent
  exact hDet.trans (h1.trans (add_le_add (h2.trans (add_le_add hWin hAbort)) le_rfl))

omit [SampleableType Wallet.Refine.Dig] in
/-- **Expanded multi-key abort slack** (requirement 2).  Summing the per-key abort charge over
the `m + 1` honest keys, the `6·qH/p⁴` part — charged per distinct random-oracle key — appears once
per key, so the shared-random-oracle multi-key form is `(9·Σ qS_i + 6·(m+1)·qH)/p⁴`. -/
theorem sum_abortSlack (m : ℕ) (qSf : Fin (m + 1) → ℕ) (qH : ℕ) :
    ∑ i, abortSlack (qSf i) qH =
      (9 * (∑ i, (qSf i : ℝ≥0∞)) + 6 * (m + 1) * qH) / (p : ℝ≥0∞) ^ 4 := by
  simp only [abortSlack, div_eq_mul_inv, ← Finset.sum_mul]
  congr 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The deployed deterministic signer's W0 unforgeability experiment run at the Wallet.Instance
parameters — the world the abort hop's `DominatedUntilBad` union lands in before `det_le_fresh_or_bad`
carries it to W1 (`freshRun`). -/
noncomputable def detRun (main : AdvMain) : ProbComp (Transcript × Cache) :=
  (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
    (unforgeableTranscriptExperiment (sigAlg := deployedDet (ZMod Wallet.Cheetah.Curve.n)
      Wallet.Instance.G Wallet.Instance.g Wallet.Refine.encode Wallet.Instance.ptLimbs
      Wallet.Followup.deployedSkLimbs) ⟨main⟩)).run ∅

/-- **Per-key bound via the `DominatedUntilBad` W0 bound.**  Given the `DominatedUntilBad` union
`hDom` (the `cheetahStdDet` win bounded by the deployed W0 probability of `win ∨ abort`), a
`max_ratio` W1 win bound `hWin`, and the W1 abort bound `hAbort`, `det_le_fresh_or_bad` once on
`win ∨ abort` discharges `perKey_split`'s `hDet`, giving `lhs ≤ tier1win + abortSlack qS qH +
Pr[BAD | W1]` — the per-key `[single-key term] + abort` with a single `Pr[BAD]`. -/
theorem perKey_of_dom (main : AdvMain) (lhs tier1win : ℝ≥0∞) (qS qH : ℕ)
    (hD : ∀ pk, SignDistinct ((⟨main⟩ : UnforgeableAdversary (deployedDet (ZMod Wallet.Cheetah.Curve.n)
      Wallet.Instance.G Wallet.Instance.g Wallet.Refine.encode Wallet.Instance.ptLimbs
      Wallet.Followup.deployedSkLimbs)).main pk))
    (hDom : lhs ≤ Pr{let z ← detRun main}[z.1.wins = true ∨ abortEvent z])
    (hWin : Pr{let z ← freshRun main}[z.1.wins = true] ≤ tier1win)
    (hAbort : Pr{let z ← freshRun main}[abortEvent z] ≤ abortSlack qS qH) :
    lhs ≤ tier1win + abortSlack qS qH +
      Pr{let z ← freshRun main}[∃ m, (z.2 (nonceLimbs Wallet.Instance.ptLimbs z.1.pk m
        (Wallet.Followup.deployedSkLimbs z.1.sk))).isSome] := by
  have hdet := det_le_fresh_or_bad (ZMod Wallet.Cheetah.Curve.n) Wallet.Instance.G Wallet.Instance.g
    Wallet.Refine.encode Wallet.Instance.ptLimbs Wallet.Followup.deployedSkLimbs
    Wallet.Instance.ptLimbs_length ⟨main⟩ hD (fun t => t.wins = true ∨ abortEvent (t, (∅ : Cache)))
  exact perKey_split (freshRun main) lhs tier1win (abortSlack qS qH)
    (fun z => ∃ m, (z.2 (nonceLimbs Wallet.Instance.ptLimbs z.1.pk m
      (Wallet.Followup.deployedSkLimbs z.1.sk))).isSome) (hDom.trans hdet) hWin hAbort

/-- **The W1 win term** (`perKey_of_dom`'s `hWin`), from `max_ratio_trunc`: the W1 (fresh-nonce)
forging probability is at most `ρ^qS` times the deployed-limb forging probability — the single-key
`ρ^qS·eps₂` win term. -/
theorem win_le (main : AdvMain) (qH qS : ℕ)
    (hQ : (⟨main⟩ : UnforgeableAdversary (deployedLimb (ZMod Wallet.Cheetah.Curve.n) Wallet.Instance.G
      Wallet.Instance.g Wallet.Refine.encode Wallet.Instance.ptLimbs)).RomQueryBound qH qS) :
    Pr{let z ← freshRun main}[z.1.wins = true] ≤
      Wallet.Refine.Nonce.rho ^ qS *
        Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
          (unforgeableTranscriptExperiment (⟨main⟩ : UnforgeableAdversary (deployedLimb
            (ZMod Wallet.Cheetah.Curve.n) Wallet.Instance.G Wallet.Instance.g Wallet.Refine.encode
            Wallet.Instance.ptLimbs)))).run ∅}[z.1.wins = true] :=
  max_ratio_trunc Wallet.Instance.G Wallet.Instance.g Wallet.Instance.ptLimbs ⟨main⟩ qH qS hQ
    (fun z => z.1.wins = true)

end Wallet.Tx.Auth.AbortHop
