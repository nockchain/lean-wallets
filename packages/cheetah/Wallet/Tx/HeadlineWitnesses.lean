import Wallet.Tx.AuthHeadlineNonvacSign
import Wallet.Tx.AuthTier3

/-! # Real-instance non-emptiness witnesses for the wallet headlines

Standing rule: every kernel headline needs a non-emptiness witness at
real parameters.  All witnesses here are at the deployed Cheetah instance (p = 2^64 − 2^32 + 1,
`G = ⟨g⟩ ≤ E(F_{p^6})`, `n` its order, deployed 8-limb secret-key encoding):

* the single-key bounds `cheetah_det_euf_cma` and `cheetah_euf_cma`: applied to `advT1`, the structured reduction of
  `nonvacSignAdv` — one signing query, no hash query (`qS = 1`, `qH = 0`);
* the multi-key entry theorem `multiKey_single_forking_det`: applied to `nonvacDetAdv`, a one-key `deployedDet`
  adversary with no query (`qS = qH = 0`).

Hypothesis-free headlines (`multiKey_le_sum_forking_det`, `multiKey_le_sum_cheetahStdRO`,
`Deployed.unforgeableAdvantage_le`, the fast-switch equalities) need no witness. -/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg
open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Instance Wallet.Refine
open Wallet.Refine.KeyPrefixGame Wallet.Refine.NonceShared Wallet.Tx.Auth.Tier3

namespace Wallet.Tx.Auth

/-- A real-instance `deployedDet` adversary making exactly one signing query and no hash query. -/
noncomputable def advT1 : UnforgeableAdversary deployedDetI :=
  ⟨redMain (Tier3.single cheetahStdRO nonvacSignAdv 0)⟩

/-- The single-key bound (deterministic nonce) applies at the real instance: `advT1`, `qS = 1`, `qH = 0`. -/
theorem tier1_det_witness : ∃ P : Prop, P :=
  ⟨_, cheetah_det_euf_cma Wallet.Followup.deployedSkLimbs advT1 1 0
    (nonvacSign_hQ 0) (nonvacSign_hD 0)⟩

theorem advT1_hQ_limb : (⟨advT1.main⟩ : UnforgeableAdversary
    (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs)).RomQueryBound 0 1 := by
  intro pk
  exact nonvacSign_hQ 0 pk

/-- The single-key bound (fresh nonce,`deployedLimb`) applies at the real instance: the same program, `qS = 1`,
`qH = 0`. -/
theorem tier1_witness : ∃ P : Prop, P :=
  ⟨_, cheetah_euf_cma (⟨advT1.main⟩ : UnforgeableAdversary
    (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs)) 1 0 advT1_hQ_limb⟩

/-- A one-key real-instance `deployedDet` multi-key adversary with no query. -/
noncomputable def nonvacDetAdv : MultiKeyAdversary deployedDetI 1 where
  main _ := pure (0, msgOf msg₀, (0, 0))

theorem nonvacDet_single_main (k : G) :
    (single deployedDetI nonvacDetAdv 0).main k = pure (msgOf msg₀, ((0 : ZMod n), (0 : ZMod n))) := by
  simp [single, keygenN, nonvacDetAdv]

theorem nonvacDet_hQ : (single deployedDetI nonvacDetAdv 0).RomQueryBound 0 0 := by
  intro pk
  rw [nonvacDet_single_main]
  exact ⟨by simp, by simp⟩

theorem nonvacDet_hD : ∀ pk, SignDistinct ((single deployedDetI nonvacDetAdv 0).main pk) := by
  intro pk
  rw [SignDistinct, nonvacDet_single_main]
  simp

/-- The multi-key entry theorem applies at the real instance: `nonvacDetAdv`, `qS = qH = 0`. -/
theorem tier3_entry_witness : ∃ P : Prop, P :=
  ⟨_, multiKey_single_forking_det Wallet.Followup.deployedSkLimbs nonvacDetAdv 0 0 0
    nonvacDet_hQ nonvacDet_hD⟩

end Wallet.Tx.Auth

#print axioms Wallet.Tx.Auth.tier1_det_witness
#print axioms Wallet.Tx.Auth.tier1_witness
#print axioms Wallet.Tx.Auth.advT1_hQ_limb
#print axioms Wallet.Tx.Auth.nonvacDet_hQ
#print axioms Wallet.Tx.Auth.nonvacDet_hD
#print axioms Wallet.Tx.Auth.tier3_entry_witness
#print axioms Wallet.Tx.Auth.headline_nonvacuous_sign
#print axioms Wallet.Tx.Auth.nonvacSign_uses_signing
