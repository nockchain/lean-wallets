import Wallet.Tx.AuthSignEq
import Wallet.Refine.SkFinder
import Wallet.Refine.NonceShared

/-! # hDom sub-lemma 1: the off-abort match (abort hop, wire `AgreeUntilBad` core)

The wire-side `AgreeUntilBad` between the executable signer (`cheetahStdDetSign`, the model-term form
of `signWith H_RO` from `signWith_HRO_eq`) and the wire-wrapped model signer `cheetahWire.sign`
(`= sigEnc ∘ deployedDet.sign` at `msgOf`) rests on the **off-abort output match**: given the same
two random-oracle answers `d1` (nonce) and `d2` (challenge), the executable truncation sig equals
`sigEncode` of the model sig.  This is a direct consequence of `encode_val`
(`truncGOrder (reindexOut d) = (encode d).val`) and `s_tie`
(`(nonce + chal·sk) % n = (encode d1 + encode d2·k).val`).
-/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg
open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Refine Wallet.Refine.KeyPrefixGame

namespace Wallet.Tx.Auth

variable [SampleableType Wallet.Refine.Dig]

omit [SampleableType Wallet.Refine.Dig] in
/-- **Off-abort output match.**  With the same nonce digest `d1` and challenge digest `d2`, the
executable signature coordinates `(truncGOrder (reindexOut d2), (nonce + chal·sk) % n)` equal
`sigEncode` of the model signature `(encode d2, encode d1 + encode d2·k)`.  This is the output half of
the wire `AgreeUntilBad` off-abort agreement (`cheetahStdDetSign` vs `cheetahWire.sign`). -/
theorem offabort_output (k : ZMod Wallet.Cheetah.Curve.n) (d1 d2 : Wallet.Refine.Dig) :
    ((Wallet.Cheetah.Schnorr.truncGOrder (List.ofFn fun i => (d2 i).val),
        (Wallet.Cheetah.Schnorr.truncGOrder (List.ofFn fun i => (d1 i).val) +
          Wallet.Cheetah.Schnorr.truncGOrder (List.ofFn fun i => (d2 i).val) * k.val) %
            Wallet.Cheetah.Curve.n) : ℕ × ℕ) =
      sigEncode (Wallet.Refine.encode d2, Wallet.Refine.encode d1 + Wallet.Refine.encode d2 * k) := by
  rw [sigEncode, Prod.mk.injEq]
  exact ⟨(encode_val d2).symm, s_tie k d1 d2⟩

/-! ## Setup for the raw `AgreeUntilBad` (hDom sub-lemma, delegated — committed defs only)

The wire-side `AgreeUntilBad` compares two fused signing handlers over the shared wire state
`WireSt` (random-oracle cache × wire signing log): `stdDetImpl` (the executable abort signer
`cheetahStdDet`) and `wireImpl` (the wire-wrapped model signer `cheetahWire`), off the recomputed
abort predicate `wireBad`.  These are committed definitions the delegated raw-`AgreeUntilBad` proof
builds against; no proofs here. -/

/-- The model-term abort signer as a **wire** `SignatureAlg`: same keygen/verify as `cheetahWire`,
with `sign` replaced by `cheetahStdDetSign` (`= (·.getD (0,0)) ∘ signWith H_RO` via
`signWith_HRO_eq`). -/
noncomputable def cheetahStdDet :
    SignatureAlg (OracleComp (unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)))
      (List Nat) Pt (ZMod Wallet.Cheetah.Curve.n) (Nat × Nat) :=
  { cheetahWire with sign := fun _key sk msg => cheetahStdDetSign sk msg }

/-- The wire fused-handler state: random-oracle cache × wire signing log. -/
abbrev WireSt :=
  (List (Fin p) →ₒ Wallet.Refine.Dig).QueryCache × QueryLog (List Nat →ₒ (Nat × Nat))

/-- **The recomputed abort (bad) predicate** on the wire fused state for key scalar `k`: some logged
wire signature `(c, s)` has `c = 0` (challenge abort), `s = 0` (`s` abort), or `s = (c·k) % n` (which
is exactly `nonce = 0`, since `s = (nonce + c·k) % n`).  Recomputed from the log, no flag. -/
def wireBad (k : ZMod Wallet.Cheetah.Curve.n) (st : WireSt) : Prop :=
  ∃ e ∈ st.2, e.2.1 = 0 ∨ e.2.2 = 0 ∨ e.2.2 = (e.2.1 * k.val) % Wallet.Cheetah.Curve.n

/-- `impl₁`: the executable abort signer's fused handler over the shared random oracle. -/
noncomputable def stdDetImpl (pk : Pt) (sk : ZMod Wallet.Cheetah.Curve.n) :
    QueryImpl ((unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)) + (List Nat →ₒ (Nat × Nat)))
      (StateT WireSt ProbComp) :=
  Wallet.Refine.NonceShared.fuse
    ((unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)).passthrough + cheetahStdDet.signingOracle pk sk)
    (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl

/-- `impl₂`: the wire-wrapped model signer's fused handler over the same shared random oracle. -/
noncomputable def wireImpl (pk : Pt) (sk : ZMod Wallet.Cheetah.Curve.n) :
    QueryImpl ((unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)) + (List Nat →ₒ (Nat × Nat)))
      (StateT WireSt ProbComp) :=
  Wallet.Refine.NonceShared.fuse
    ((unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)).passthrough + cheetahWire.signingOracle pk sk)
    (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl

end Wallet.Tx.Auth
