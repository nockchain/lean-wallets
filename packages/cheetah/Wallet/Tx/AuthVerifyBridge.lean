import Wallet.Cheetah.SchnorrHash

/-! # Verify-bridge factorization for the executable scheme

The executable RO scheme `cheetahStdRO` verifies with `verifyStrictWith H_RO`, a monadic computation
that issues a single challenge-hash query to the random oracle `H_RO`.  The transport's verify step
is the prose-level replacement `pure ∘ hashVarlen → H_RO`: the strict verifier is a **pure function
of the one challenge digest** it reads, and all curve/scalar checks are hash-independent.

* `verifyStrictWith_eq_map` factors `verifyStrictWith H` as `verifyStrictDigest <$> H …` over any
  ambient oracle spec and any monadic hash slot `H`.
* `verifyStrict_eq_digest` is the shipped `Id` instance: pure `verifyStrict` is `verifyStrictDigest`
  at the `hashVarlen` digest.
* `verifyStrictDigest_eq_curve_and_chal` / `verifyStrictCurve_of_digest` isolate the
  hash-independent curve part (`verifyStrictCurve`) from the single digest-dependent challenge
  equation, so an accepting exec-RO digest yields exactly the curve soundness an accepting pure
  `hashVarlen` digest does.

This is the hash-replacement core of the exec→model verify bridge; connecting `verifyStrictDigest`'s
curve part to the abstract-group model verify (`deployedLimb.verify`) is the curve-bridge glue in
`AuthCurveBridge`.
-/

set_option autoImplicit false

open OracleComp OracleSpec
open Wallet.Cheetah.Curve

namespace Wallet.Cheetah.Schnorr

/-- The pure strict-verify boolean as a function of the challenge digest `d`: all curve and scalar
checks, with the challenge equation read against `d`. -/
def verifyStrictDigest (pk : Pt) (chal s : Nat) (d : List Nat) : Bool :=
  basedPt pk && onCurve pk && !pk.inf && decide (chScal n pk = Curve.id) &&
    !(recomputeR pk chal s).inf &&
    (decide (0 < chal) && decide (chal < n) && decide (0 < s) && decide (s < n) &&
      decide (chal = truncGOrder d))

/-- The hash-independent part of strict verification: all curve and scalar checks, without the
challenge equation. -/
def verifyStrictCurve (pk : Pt) (chal s : Nat) : Bool :=
  basedPt pk && onCurve pk && !pk.inf && decide (chScal n pk = Curve.id) &&
    !(recomputeR pk chal s).inf &&
    (decide (0 < chal) && decide (chal < n) && decide (0 < s) && decide (s < n))

/-- **Verify-bridge factorization.**  Over any ambient oracle spec and any monadic hash slot `H`,
strict verification is a pure function `verifyStrictDigest` of the single challenge-hash digest —
the curve checks are hash-independent and the challenge equation reads the digest `H` returns. -/
theorem verifyStrictWith_eq_map {ι : Type} {spec : OracleSpec ι}
    (H : List Nat → OracleComp spec (List Nat)) (pk : Pt) (msg : List Nat) (chal s : Nat) :
    verifyStrictWith H pk msg chal s =
      (fun d => verifyStrictDigest pk chal s d) <$>
        H (xy (recomputeR pk chal s) ++ xy pk ++ msg) := by
  simp only [verifyStrictWith, verifyWith, verifyStrictDigest, map_eq_bind_pure_comp,
    bind_assoc, pure_bind, Function.comp_def]

/-- The shipped `Id` instance (`H := pure ∘ hashVarlen`) is `verifyStrictDigest` at the `hashVarlen`
digest — pure `verifyStrict` factors through the same digest function. -/
theorem verifyStrict_eq_digest (pk : Pt) (msg : List Nat) (chal s : Nat) :
    verifyStrict pk msg chal s =
      verifyStrictDigest pk chal s
        (Wallet.Tip5.hashVarlen (xy (recomputeR pk chal s) ++ xy pk ++ msg)) :=
  rfl

/-- Strict verification splits into a hash-independent curve part and the single digest-dependent
challenge equation. -/
theorem verifyStrictDigest_eq_curve_and_chal (pk : Pt) (chal s : Nat) (d : List Nat) :
    verifyStrictDigest pk chal s d =
      (verifyStrictCurve pk chal s && decide (chal = truncGOrder d)) := by
  simp only [verifyStrictDigest, verifyStrictCurve, Bool.and_assoc]

/-- An accepting strict-verify digest forces the hash-independent curve checks (and the challenge
equation for that digest): the curve soundness is the same for the exec RO digest as for the pure
`hashVarlen` digest. -/
theorem verifyStrictCurve_of_digest {pk : Pt} {chal s : Nat} {d : List Nat}
    (h : verifyStrictDigest pk chal s d = true) :
    verifyStrictCurve pk chal s = true ∧ chal = truncGOrder d := by
  rw [verifyStrictDigest_eq_curve_and_chal, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

end Wallet.Cheetah.Schnorr

-- std3 verification
#print axioms Wallet.Cheetah.Schnorr.verifyStrictWith_eq_map
#print axioms Wallet.Cheetah.Schnorr.verifyStrict_eq_digest
#print axioms Wallet.Cheetah.Schnorr.verifyStrictDigest_eq_curve_and_chal
#print axioms Wallet.Cheetah.Schnorr.verifyStrictCurve_of_digest
