import VCVio.Schemes.Schnorr.Signature

/-!
# VCVio pin check (the EUF-CMA bound)

Re-checks, in this tree, the axiom footprint of VCVio's Pointcheval–Stern bound for Schnorr,
which the EUF-CMA bound instantiates at the Cheetah group. Expected: propext, Classical.choice, Quot.sound.
-/

#print axioms Schnorr.signature_euf_cma
