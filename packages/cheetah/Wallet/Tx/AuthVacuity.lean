import Wallet.Tx.Auth

/-! # Vacuity checks

* The named hypothesis is satisfiable: `MultiKeyEUF alg runtime N Eff 1` for every scheme, runtime,
  `N` and class (`multiKeyEUF_one`, in `Auth.lean`).
* Honest keys with `PkValid` exist: the generator, the public key of `sk = 1`, is `PkValid`
  (`pkValid_gen`).  `tx_auth_of_multiKeyEUF` does NOT take `PkValid` of the honest keys as a
  hypothesis: the reduction never uses it, because `verifyTx` already CONCLUDES `PkValid` of every
  job key (`verifyTx_pk_valid`), so the theorem holds for every key generator.
* The conclusion `txAdvantage … ≤ ε` is a probability bound, non-trivial exactly when `ε < 1`.
  LIMIT (inherited from `VerifyTx.lean`): non-vacuity of `verifyTx = true` at the concrete `ed1Params`
  is EXECUTED only (corpus `#guard`s in `Sound.lean:667`), not a kernel
  witness, so it is not yet shown in Lean that `ForgedAuth` is satisfiable at the concrete parameters.
-/

set_option autoImplicit false

namespace Wallet.Tx.Auth

open Wallet.Cheetah Wallet.Cheetah.Curve

theorem generatorCurvePoint_ne_zero : NockchainTx.Cheetah.generatorCurvePoint ≠ 0 := by
  unfold NockchainTx.Cheetah.generatorCurvePoint
  exact WeierstrassCurve.Affine.Point.some_ne_zero _

/-- The generator (the public key of the secret key `1`) is `PkValid`. -/
theorem pkValid_gen : PkValid gen := by
  refine ⟨by decide +kernel, by decide +kernel, rfl, ?_, ?_⟩
  · rw [Wallet.Bridge.toPoint_gen]; exact generatorCurvePoint_ne_zero
  · rw [Wallet.Bridge.toPoint_gen]; exact AddSubgroup.mem_zmultiples _

/-- Honest `PkValid` keys exist for every `N`. -/
theorem exists_pkValid_keys (N : ℕ) : ∃ pks : Fin N → Pt, ∀ i, PkValid (pks i) :=
  ⟨fun _ => gen, fun _ => pkValid_gen⟩

end Wallet.Tx.Auth
