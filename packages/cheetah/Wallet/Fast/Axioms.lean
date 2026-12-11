/-
  Wallet/Fast/Axioms.lean — `#print axioms` for every fast-layer refinement theorem.
  Expected: each a subset of [propext, Classical.choice, Quot.sound].  Imported by `Wallet`.
-/
import Wallet.Fast.F6Proofs
import Wallet.Fast.Tip5Proofs

open Wallet.Fast

#print axioms Fp.toNat_canon
#print axioms Fp.toNat_reduce
#print axioms Fp.toNat_mul
#print axioms Fp.add_refines
#print axioms Fp.sub_refines
#print axioms Fp.neg_refines
#print axioms Fp.mul_refines
#print axioms Fp.square_refines
#print axioms Fp.pow_refines
#print axioms Fp.inv_refines
#print axioms Fp.ofNat_refines
#print axioms Fp.powBy_map
#print axioms F6.spec_mul_eq
#print axioms F6.add_refines
#print axioms F6.sub_refines
#print axioms F6.neg_refines
#print axioms F6.scal_refines
#print axioms F6.mul_refines
#print axioms F6.square_refines
#print axioms F6.pow_refines
#print axioms F6.invFermat_refines
#print axioms F6.normCofactor_valid
#print axioms F6.one_refines
#print axioms F6.zero_refines
#print axioms F6.ofSpec_refines
#print axioms F6.beq_eq

#print axioms Tip5.lookupLane_refines
#print axioms Tip5.pow7_refines
#print axioms Tip5.sboxLayer_refines
#print axioms Tip5.linearLayer_refines
#print axioms Tip5.round_refines
#print axioms Tip5.permute_refines
#print axioms Tip5.absorbBlock_refines
#print axioms Tip5.absorbFuel_refines
#print axioms Tip5.digestOf_refines
#print axioms Tip5.montify_refines
#print axioms Tip5.hashVarlen_eq

-- re-elaboration marker: forces the `#print axioms` rows to be printed
