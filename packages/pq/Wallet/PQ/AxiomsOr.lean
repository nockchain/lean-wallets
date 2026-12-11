import Wallet.PQ.Or
import Wallet.PQ.Alg
set_option autoImplicit false

/-!
# OR-combiner instantiation sanity and axiom rows

`orAlg_euf_cma` instantiated at two copies of the index-explicit LMS scheme `lmsAlg` (both over `ProbComp`,
message type `Leaf P × List UInt8`), which discharges the verifier-purity hypotheses from `lmsAlg_verify_eq`.

## SLH-DSA as the second branch: not instantiated here

The SLH-DSA scheme of the VCVio dependency has a different monad and message type from `lmsAlg`, so `orAlg_euf_cma`
is not instantiated with it in this file.

* `lmsAlg h P : SignatureAlg ProbComp (Leaf P × List UInt8) (LmsPub n) (LmsSec n) (LmsSig n)`
  (`Wallet/PQ/Alg.lean`), i.e. monad `OracleComp unifSpec`, message `Leaf P × List UInt8`.
* VCVio's SLH-DSA is `SignatureAlg (OracleComp (unifSpec + shakeSpec vp)) (List Byte) (PublicKeyCore (shakeCore vp))
  (SecretKeyCore (shakeCore vp)) (GeneralScheme.SignatureCore vp (shakeCore vp))`
  (`shakeRomScheme`, in `HashSig/SLHDSA/Security/ByteModel.lean` of the VCVio dependency), with `Byte = UInt8` and
  runtime `shakeRuntime = ProbCompRuntime.rom (shakeSpec vp)`.  The three-oracle form is `romScheme`
  (`Security/Target.lean`); the bound is `securityTarget_two_one` (`Security/CoverageBound.lean`).
* `orAlg` needs one monad `OracleComp spec` and one message type for both branches.  Two differences remain:
  (1) monad: `OracleComp unifSpec` vs `OracleComp (unifSpec + shakeSpec vp)`.  A lift is `SignatureAlg.map F` for a
  monad morphism `F : ProbComp →ᵐ OracleComp (unifSpec + shakeSpec vp)`, e.g.
  `ProbCompRuntime.liftProbComp (ProbCompRuntime.rom _)`; then `spec := unifSpec + shakeSpec vp` and
  `rt := shakeRuntime vp`.
  (2) message: the LMS message carries the leaf index.  Taking `M := Leaf P × List UInt8` and pulling SLH-DSA back
  along `Prod.snd` under the plain EUF game does not work: `Prod.snd` is not injective, so a forgery
  `((q', m), inr σ)` re-using a signing answer for `(q, m)` is fresh in `M` and verifies, and the bound can be
  vacuous for that instantiation [paper argument, not kernel-checked; needs `pol` false somewhere, at least 2
  leaves, SLH-DSA completeness].  The keyed game (`keyedUnforgeableExperiment`, `key := Prod.snd`) avoids this.
* SLH-DSA verification queries the random oracle, so its verifier is not `pure`.  `orAlg_euf_cma` assumes pure
  verifiers (`hv₁`, `hv₂`) because `ProbCompRuntime` only gives `evalDist_map` (no bind law), so the three
  experiments are compared as maps of one joint program.  For an SLH-DSA branch that hypothesis would have to be
  replaced by a verifier-discard law under the ROM runtime, or the proof carried out in a runtime with a bind law
  (`StateT σ ProbComp` interpretations).
-/

open SignatureAlg Wallet.PQ.Or

namespace Wallet.PQ.OrInst

variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

/-- LMS OR LMS over `ProbComp`: the generic combiner typechecks at the wallet's LMS scheme. -/
noncomputable abbrev lmsOr (pol : Leaf P × List UInt8 → Bool) :=
  orAlg (lmsAlg h P) (lmsAlg h P) pol

theorem lmsOr_euf_cma (pol : Leaf P × List UInt8 → Bool)
    (A : UnforgeableAdversary (lmsOr h P pol)) (d : LmsSig n)
    (hswap : KeygenSwap (lmsAlg h P) (lmsAlg h P) ProbCompRuntime.probComp) :
    unforgeableAdvantage ProbCompRuntime.probComp A ≤
      unforgeableAdvantage ProbCompRuntime.probComp (left (lmsAlg h P) (lmsAlg h P) pol A d) +
        unforgeableAdvantage ProbCompRuntime.probComp (right (lmsAlg h P) (lmsAlg h P) pol A d) :=
  orAlg_euf_cma (lmsAlg h P) (lmsAlg h P) pol A
    (fun pk qm σ => decide (σ.q = qm.1.val) && P.verify h pk qm.2 σ)
    (fun pk qm σ => decide (σ.q = qm.1.val) && P.verify h pk qm.2 σ) d d
    (fun pk qm σ => lmsAlg_verify_eq h P pk qm.1 qm.2 σ)
    (fun pk qm σ => lmsAlg_verify_eq h P pk qm.1 qm.2 σ) _ hswap

end Wallet.PQ.OrInst

#print axioms Wallet.PQ.Or.runWithSigningOracle_liftM_bind
#print axioms Wallet.PQ.Or.orAlg
#print axioms Wallet.PQ.Or.orAlg_keygen
#print axioms Wallet.PQ.Or.orAlg_verify_inl
#print axioms Wallet.PQ.Or.orAlg_verify_inr
#print axioms Wallet.PQ.Or.leftImpl
#print axioms Wallet.PQ.Or.rightImpl
#print axioms Wallet.PQ.Or.left
#print axioms Wallet.PQ.Or.right
#print axioms Wallet.PQ.Or.run_leftImpl
#print axioms Wallet.PQ.Or.run_rightImpl
#print axioms Wallet.PQ.Or.win_or_imp
#print axioms Wallet.PQ.Or.or_exp
#print axioms Wallet.PQ.Or.left_tail
#print axioms Wallet.PQ.Or.right_tail
#print axioms Wallet.PQ.Or.left_exp
#print axioms Wallet.PQ.Or.right_exp
#print axioms Wallet.PQ.Or.orAlg_euf_cma
#print axioms Wallet.PQ.Or.orAlg_perfectlyComplete
#print axioms Wallet.PQ.OrInst.lmsOr_euf_cma
