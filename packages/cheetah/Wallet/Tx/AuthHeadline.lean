import Wallet.Tx.AuthExecBound
import Wallet.Tx.AuthAbortNonce
import Wallet.Tx.AuthAbortChal

/-! # Headline: multi-key EUF-CMA of the executable random-oracle Cheetah scheme

Over `ProbCompRuntime.rom (List (Fin p) →ₒ Dig)`, for the executable RO scheme `cheetahStdRO`
against `N = m + 1` honest keys:

`multiKeyAdvantage A ≤ Σ_i tier1Term (reduceU (single A i)) qS_i + (m+1)/n + (9·Σ_i qS_i + 6·(m+1)·qH)/p⁴`,

where `tier1Term main qS = ρ^qS · ε₂ + Pr[BAD]` is exactly the deterministic-nonce term of the single-key bound
(`cheetah_det_euf_cma`, first conjunct: `ε₂` the `deployedLimb` advantage of the same program, `BAD`
the `det_le_fresh_or_bad` nonce-point event — the **only** `Pr[BAD]` of the bound), and `ε₂` satisfies
the single-key forking relation to the discrete-log experiment in `G` (second conjunct of the headline).

Chain per key (`perKey_exec`): `exec_le_stdDet` (keygen mixture: `k = 0` charged `1/n`; sign
equality `signWith_HRO_eq`; verify bridge) → `stdDet_le_detRun` (raw `AgreeUntilBad` +
reduceU transport = `hDom`) → `perKey_of_dom` with `hWin := win_le`,
`hAbort := abortEvent_le_slack abortNonce_le abortChalS_le`.  Multi-key: `multiKey_le_sum_cheetahStdRO`
+ `sum_keygen_slack` + `sum_abortSlack`.

The identification of real Tip5 with a random oracle is not a Lean statement: `cheetahStdRO` fills the
hash slot with the random oracle `H_RO`; no Lean hypothesis or axiom states the replacement.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

open OracleComp OracleSpec SignatureAlg
open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Instance Wallet.Refine
open Wallet.Refine.KeyPrefixGame Wallet.Refine.NonceShared Wallet.Tx.Auth.AbortHop
open scoped ENNReal BigOperators

namespace Wallet.Tx.Auth

/-! All statements here are at the uniform digest sampler `SampleableType Dig` found by instance
search (the instance `abortNonce_le` is stated at). -/

/-- The structured reduction of an executable-scheme adversary: `reduceU deployedDetI msgOf pkEnc
sigEnc` applied to the same program read as a `cheetahWire` adversary — a genuine
`deployedDet` adversary program. -/
noncomputable def redMain (adv : UnforgeableAdversary cheetahStdRO) : AdvMain :=
  (SignatureAlg.Wire.reduceU deployedDetI msgOf pkEnc sigEnc
    (⟨adv.main⟩ : UnforgeableAdversary cheetahWire)).main

/-- **The deterministic-nonce term of the single-key bound** for a `deployedDet` adversary program `main` with `qS`
signing queries: `ρ^qS · ε₂ + Pr[BAD]`, verbatim the right-hand side of `cheetah_det_euf_cma`'s first
conjunct (`ε₂` the `deployedLimb` advantage of `main`, `BAD` the W1 nonce-point event of
`det_le_fresh_or_bad`). -/
noncomputable def tier1Term (main : AdvMain) (qS : ℕ) : ℝ≥0∞ :=
  Wallet.Refine.Nonce.rho ^ qS *
      unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
        (⟨main⟩ : UnforgeableAdversary (deployedLimb (ZMod Wallet.Cheetah.Curve.n) Wallet.Instance.G
          Wallet.Instance.g Wallet.Refine.encode Wallet.Instance.ptLimbs)) +
    Pr{let z ← freshRun main}[∃ m, (z.2 (Nonce.nonceLimbs Wallet.Instance.ptLimbs z.1.pk m
      (Wallet.Followup.deployedSkLimbs z.1.sk))).isSome]

/-- **Per-key bound for the executable RO scheme.**  For a canonical adversary whose structured
reduction makes at most `qH` hash and `qS` signing queries (`RomQueryBound`) with pairwise-distinct
signing messages (`SignDistinct`):
`Adv(cheetahStdRO, adv) ≤ tier1Term (redMain adv) qS + 1/n + (9·qS + 6·qH)/p⁴`. -/
theorem perKey_exec (adv : UnforgeableAdversary cheetahStdRO) (qH qS : ℕ)
    (hforge : ∀ k, ∀ x ∈ support (adv.main k), Canon x.1)
    (hquery : ∀ k, AllQueriesSatisfy (adv.main k) (Sum.elim (fun _ => True) Canon))
    (hQ : (⟨redMain adv⟩ : UnforgeableAdversary deployedDetI).RomQueryBound qH qS)
    (hD : ∀ pk, SignDistinct (redMain adv pk)) :
    unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) adv ≤
      tier1Term (redMain adv) qS + (Wallet.Cheetah.Curve.n : ℝ≥0∞)⁻¹ + abortSlack qS qH := by
  rw [unforgeableAdvantage_rom_eq]
  refine (exec_le_stdDet adv hforge hquery).trans ?_
  have hQ' : (⟨redMain adv⟩ : UnforgeableAdversary (deployedLimb (ZMod Wallet.Cheetah.Curve.n)
      Wallet.Instance.G Wallet.Instance.g Wallet.Refine.encode Wallet.Instance.ptLimbs)).RomQueryBound
      qH qS := fun pk => hQ pk
  have hQf : (⟨redMain adv⟩ : UnforgeableAdversary (freshNonce (ZMod Wallet.Cheetah.Curve.n)
      Wallet.Instance.G Wallet.Instance.g Wallet.Refine.encode Wallet.Instance.ptLimbs)).RomQueryBound
      qH qS := fun pk => hQ pk
  have hwin := win_le (redMain adv) qH qS hQ'
  rw [← unforgeableAdvantage_rom_eq] at hwin
  have hN := abortNonce_le (redMain adv) qH qS hQf
  have hC := abortChalS_le (redMain adv) qH qS hQf
  have hkey := perKey_of_dom (redMain adv) _ _ qS qH hD
    (stdDet_le_detRun (⟨adv.main⟩ : UnforgeableAdversary cheetahWire) hforge hquery) hwin
    (abortEvent_le_slack (redMain adv) qS qH hN hC)
  refine (add_le_add le_rfl hkey).trans (le_of_eq ?_)
  rw [tier1Term]
  ring

/-- **Headline: multi-key EUF-CMA of the executable RO Cheetah scheme.**  Over the random
oracle `List (Fin p) →ₒ Dig`, for any multi-key adversary `A` against `N = m + 1` honest keys of
`cheetahStdRO` whose per-key single-user reductions `single cheetahStdRO A i` forge and sign only
canonical messages, and whose structured reductions `redMain (single cheetahStdRO A i)` make at most
`qH` hash queries and `qS_i` signing queries (`RomQueryBound`, verbatim: `qH` counts the reduction's
direct queries to the shared oracle, signer-internal queries of key `i` are its `qS_i` signing
queries) with pairwise-distinct signing messages (`SignDistinct`):

`qH` includes the hash queries of the signing oracles that `single A i` simulates for the other keys
`j ≠ i`; in terms of `A` alone, `qH ≤ qH_A + 2·Σ_{j≠i} qS_j` (`c = 2`: each simulated
`signWith H_RO` issues at most two random-oracle queries — nonce, then challenge, one if the nonce
aborts — and `single`'s key generation issues none).  The `A`-level lemma carrying `RomQueryBound`
through the hybrid is `redMain_single_romQueryBound` (`Wallet/Tx/AuthQueryHybrid.lean`), and
`multiKey_cheetahStdRO_le_of_A` states this headline under the `A`-level bound.

`multiKeyAdvantage A ≤ Σ_i tier1Term (redMain (single A i)) qS_i + (m+1)/n + (9·Σ_i qS_i + 6·(m+1)·qH)/p⁴`,

and each `tier1Term`'s `ε₂` satisfies the single-key forking relation to the discrete-log experiment in
`G` (second conjunct, `cheetah_det_euf_cma`).  The only `Pr[BAD]` is the `det_le_fresh_or_bad`
event inside `tier1Term`; `(m+1)/n` is the keygen mixture (`k = 0`); the last term is the sign-abort
slack.

The 6·qH/p⁴-per-key term is a proof artifact of expectedFreshQueryCharge (charged per distinct RO key); the true qS-only union bound needs a sign-step-scoped fresh-query-charge primitive absent from VCVio, so the bound is loose by that term, not wrong.

The identification of real Tip5 with a random oracle is not a Lean statement (`H_RO` fills the hash
slot); it is not a hypothesis here. -/
theorem multiKey_cheetahStdRO_le {m : ℕ} (A : MultiKeyAdversary cheetahStdRO (m + 1)) (qH : ℕ)
    (qSf : Fin (m + 1) → ℕ)
    (hforge : ∀ i k, ∀ x ∈ support ((Tier3.single cheetahStdRO A i).main k), Canon x.1)
    (hquery : ∀ i k, AllQueriesSatisfy ((Tier3.single cheetahStdRO A i).main k)
      (Sum.elim (fun _ => True) Canon))
    (hQ : ∀ i, (⟨redMain (Tier3.single cheetahStdRO A i)⟩ :
      UnforgeableAdversary deployedDetI).RomQueryBound qH (qSf i))
    (hD : ∀ i pk, SignDistinct (redMain (Tier3.single cheetahStdRO A i) pk)) :
    multiKeyAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) A ≤
        ∑ i, tier1Term (redMain (Tier3.single cheetahStdRO A i)) (qSf i) +
          ((m : ℝ≥0∞) + 1) / (Wallet.Cheetah.Curve.n : ℝ≥0∞) +
          (9 * (∑ i, (qSf i : ℝ≥0∞)) + 6 * (m + 1) * qH) / (p : ℝ≥0∞) ^ 4 ∧
      ∀ i, let adv₂ : UnforgeableAdversary (deployedLimb (ZMod Wallet.Cheetah.Curve.n)
          Wallet.Instance.G Wallet.Instance.g Wallet.Refine.encode Wallet.Instance.ptLimbs) :=
          ⟨redMain (Tier3.single cheetahStdRO A i)⟩
        let eps₂ := unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
          adv₂
        let eps := eps₂ - ((Wallet.Cheetah.Curve.n : ℝ≥0∞)⁻¹ + (qSf i : ℝ≥0∞) *
          (qSf i + (qH + qSf i : ℕ)) * ((Wallet.Cheetah.Curve.n : ℝ≥0∞)⁻¹))
        eps * (eps / ((qH + qSf i : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
          Pr{let x ← DiffieHellman.dlogExperiment Wallet.Instance.g
                    (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod Wallet.Cheetah.Curve.n) Wallet.Instance.G
                      Wallet.Instance.g Wallet.Refine.encode (Wallet.Instance.G × Msg (Fin p))
                      (Wallet.Refine.Deployed.reduce (ZMod Wallet.Cheetah.Curve.n) Wallet.Instance.G
                        Wallet.Instance.g Wallet.Refine.encode (Wallet.Instance.G × Msg (Fin p))
                        ⟨(wrap (ZMod Wallet.Cheetah.Curve.n) Wallet.Instance.G Wallet.Instance.g
                          Wallet.Refine.encode Wallet.Instance.ptLimbs adv₂).main⟩) (qH + qSf i))}[
            x = true] := by
  refine ⟨?_, fun i => (cheetah_det_euf_cma Wallet.Followup.deployedSkLimbs
    ⟨redMain (Tier3.single cheetahStdRO A i)⟩ (qSf i) qH (hQ i) (hD i)).2⟩
  refine (multiKey_le_sum_cheetahStdRO A).trans ?_
  calc ∑ i, unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
          (Tier3.single cheetahStdRO A i)
      ≤ ∑ i, (tier1Term (redMain (Tier3.single cheetahStdRO A i)) (qSf i) +
          (Wallet.Cheetah.Curve.n : ℝ≥0∞)⁻¹ + abortSlack (qSf i) qH) :=
        Finset.sum_le_sum fun i _ => perKey_exec _ qH (qSf i) (hforge i) (hquery i) (hQ i) (hD i)
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_keygen_slack, sum_abortSlack]

end Wallet.Tx.Auth

#print axioms Wallet.Tx.Auth.perKey_exec
#print axioms Wallet.Tx.Auth.multiKey_cheetahStdRO_le
