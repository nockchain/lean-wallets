import Wallet.Refine.NonceDist
import Wallet.Tx.AuthTransport

/-! # Sign-abort accounting for the transport (step (A1), exact constant)

`cheetahStdRO`'s signer `signWith H_RO` aborts to the default signature `(0, 0)` exactly when the
deterministic nonce, the challenge, or `s = nonce + chal·sk` reduces to `0`; the model signer
`deployedDet` never aborts.  The identical-until-bad hop between the two therefore pays, per signing
query, the probability that one of these three uniform-digest truncations hits `0`.

The exact per-event constant is read off `Wallet.Refine.NonceDist.prEvent_encode_eq`
(`Pr[encode d = c] = (if c.val < m then 3 else 2) / p⁴` for a uniform digest, with `m = p⁴ % n`,
`0 < m < n`):

* `prEvent_encode_eq_zero`: `Pr[encode d = 0] = 3 / p⁴` (exact — `0 < m`), the nonce-`0` and
  challenge-`0` abort probabilities;
* `prEvent_encode_le`: `Pr[encode d = c] ≤ 3 / p⁴` for every `c` (the maximal fibre), bounding the
  `s = 0` abort probability (`encode d = -chal·sk`).

`abortBound qS = qS · (9 / p⁴)` is the resulting exact closed-form slack for `qS` signing queries
(three abort events per query, each at most the maximal fibre `3 / p⁴`), the named constant the
identical-until-bad game hop is charged.
-/

set_option autoImplicit false

open OracleComp OracleSpec
open scoped ENNReal

namespace Wallet.Tx.Auth

open Wallet.Refine Wallet.Refine.NonceDist Wallet.Cheetah Wallet.Cheetah.Curve

variable [SampleableType Wallet.Refine.Dig]

/-- **Exact nonce/challenge-`0` abort probability.**  A uniform digest truncates to the Schnorr
scalar `0` with probability exactly `3 / p⁴` (the fibre over `0`, which is `< m`, is the maximal
one). -/
theorem prEvent_encode_eq_zero :
    Pr{let d ← $ᵗ Wallet.Refine.Dig}[encode d = 0] = 3 / (p : ℝ≥0∞) ^ 4 := by
  rw [prEvent_encode_eq 0, ZMod.val_zero]
  simp only [m_pos, ↓reduceIte]

/-- **Maximal fibre bound.**  A uniform digest truncates to any fixed scalar `c` with probability at
most `3 / p⁴`; bounds the `s = 0` abort probability, where `s = 0 ↔ encode d = -chal·sk`. -/
theorem prEvent_encode_le (c : ZMod Wallet.Cheetah.Curve.n) :
    Pr{let d ← $ᵗ Wallet.Refine.Dig}[encode d = c] ≤ 3 / (p : ℝ≥0∞) ^ 4 := by
  rw [prEvent_encode_eq c]
  split_ifs
  · exact le_rfl
  · gcongr
    norm_num

/-- **The named exact sign-abort slack** for `qS` signing queries: three abort events per query
(nonce `= 0`, challenge `= 0`, `s = 0`), each of probability at most the maximal digest fibre
`3 / p⁴`.  This is the exact closed-form constant the `cheetahStdRO`-vs-`deployedDet`
identical-until-bad hop is charged (condition (A1)). -/
noncomputable def abortBound (qS : ℕ) : ℝ≥0∞ := (qS : ℝ≥0∞) * (9 / (p : ℝ≥0∞) ^ 4)

omit [SampleableType Wallet.Refine.Dig] in
theorem abortBound_eq (qS : ℕ) : abortBound qS = (qS : ℝ≥0∞) * (9 / (p : ℝ≥0∞) ^ 4) := rfl

omit [SampleableType Wallet.Refine.Dig] in
/-- The per-query abort slack is the sum of the three event probabilities' maximal fibres. -/
theorem abortBound_succ (qS : ℕ) :
    abortBound (qS + 1) = abortBound qS +
      (3 / (p : ℝ≥0∞) ^ 4 + 3 / (p : ℝ≥0∞) ^ 4 + 3 / (p : ℝ≥0∞) ^ 4) := by
  simp only [abortBound, Nat.cast_add, Nat.cast_one]
  rw [add_mul, one_mul]
  congr 1
  simp only [div_eq_mul_inv]
  ring

end Wallet.Tx.Auth
