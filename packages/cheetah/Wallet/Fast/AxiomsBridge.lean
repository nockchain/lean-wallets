/-
  Wallet/Fast/AxiomsBridge.lean — `#print axioms` for the Mathlib-side theorems of the fast layer.
  Expected: each a subset of [propext, Classical.choice, Quot.sound].  Imported by `Wallet`.
-/
import Wallet.Fast.VerifyProofs

open Wallet.Fast

#print axioms FB.ev_inj
#print axioms FB.ev_add
#print axioms FB.ev_mul
#print axioms FB.ev_inv
#print axioms FB.SB_mul
#print axioms FB.SB_inv
#print axioms FB.fe_inj
#print axioms FB.fe_inv
#print axioms F6.spec_inv_of_norm
#print axioms F6.invNorm_refines
#print axioms F6.inv_refines
#print axioms F6.div_refines
#print axioms CP.dbl_on_curve
#print axioms CP.add_on_curve
#print axioms CP.dbl_x
#print axioms CP.dbl_y
#print axioms CP.add_x
#print axioms CP.add_y
#print axioms CP.onCurve_chDouble
#print axioms CP.onCurve_chAdd
#print axioms CP.dbl_refines
#print axioms CP.add_valid
#print axioms CP.add_refines
#print axioms CP.onC_dbl
#print axioms CP.onC_add
#print axioms CP.scalAux_refines
#print axioms CP.scal_refines
#print axioms VP.gen_onCurve
#print axioms VP.ofAffine_facts
#print axioms VP.neg_aff
#print axioms VP.recompute_facts
#print axioms VP.inG_eq
#print axioms VP.verifyStrict_eq

-- re-elaboration marker: forces the `#print axioms` rows to be printed
