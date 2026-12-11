import Wallet.Tx.AuthWire

/-! # Citation module for transport step (B) (axiom rows)

Standalone `#print axioms` for the domain-restricted wire EUF-CMA advantage transport (step (B)) and
its real-parameter instantiation, so a CLEAN module build prints these rows without re-elaborating
the working files.
-/

#print axioms SignatureAlg.Wire.unforgeableAdvantage_le_dom
#print axioms SignatureAlg.Wire.prEvent_unforgeableExperiment_le_dom
#print axioms Wallet.Tx.Auth.cheetahWire_le_reduceU
