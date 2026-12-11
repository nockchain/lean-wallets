/-
  Wallet/Fast/SignAxioms.lean — `#print axioms` for the fast signer refinement and the verify-side transfer corollaries.
  Expected: each a subset of [propext, Classical.choice, Quot.sound].  Imported by `Wallet`.
-/
import Wallet.Fast.VerifyTransfer

open Wallet.Fast

#print axioms SignP.mulG_eq
#print axioms SignP.signBody_eq
#print axioms SignP.sign_eq
#print axioms SignP.nonceV2_eq
#print axioms SignP.signV2_eq
#print axioms VT.fast_accepts_iff_spec
#print axioms VT.verifyStrict_pk_mem_G
#print axioms VT.verifyStrict_sound_G''
#print axioms VT.verifyStrict_sound'
#print axioms VT.verifyStrict_scalars
#print axioms VT.verifyStrict_rejects_R_id
#print axioms VT.verifyStrict_rejects_fastR_id
#print axioms VT.verifyStrict_rejects_not_in_G
#print axioms VT.verifyStrict_rejects_noncanonical_pk
#print axioms VT.verifyStrict_rejects_offcurve
#print axioms VT.verifyStrict_rejects_inf_pk
#print axioms VT.fast_sign_verifies
#print axioms VT.fast_signV2_verifies
