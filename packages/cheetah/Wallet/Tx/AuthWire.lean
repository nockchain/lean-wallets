import Wallet.Tx.WireEufDomAdv
import Wallet.Tx.AuthEncode
import Wallet.Tx.AuthCanon
import Wallet.Tx.AuthTransport
import Wallet.Instance.Euf

/-! # The wire presentation of the deployed model scheme (transport, headline frame)

`cheetahWire := scheme deployedDet msgOf pkEnc sigEnc` is the model deterministic-nonce Cheetah
signer `deployedDet` (Mathlib group `G`, scalars `ZMod n`, random-oracle hash) **presented through
the executable wire types** of `cheetahStdRO` — public keys `Pt`, signatures `ℕ × ℕ`, messages
`List ℕ` — via the honest canonical encodings `pkEnc`/`sigEnc` and the canonical message reading
`msgOf`.  It has the same `(message, publicKey, signature)` types as `cheetahStdRO`, differing only in
its internals (`deployedDet`'s model keygen/sign/verify in place of the executable
`signWith`/`verifyStrictWith`).

`cheetahWire_le_reduceU` is the domain-restricted wire bound (B) at these real parameters: a canonical
adversary's EUF-CMA advantage against `cheetahWire` is at most that of the structured reduction
`reduceU deployedDet …`, whose output is a genuine `UnforgeableAdversary deployedDet` — so the single-key
`cheetah_det_euf_cma` (forking→DLog, `multiKey_single_forking_det`) applies to it verbatim.  This is
the clean half of the executable-scheme headline; the remaining gap is the identical-until-bad hop
between `cheetahStdRO` and `cheetahWire` (the sign-abort slack `abortBound` and the keygen mixture
`(m+1)/n`), which is the only place the two schemes' internals are compared.
-/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg
open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Instance
open Wallet.Refine.KeyPrefixGame Wallet.Refine.NonceShared

namespace Wallet.Tx.Auth

variable [SampleableType Wallet.Refine.Dig]

/-- The deployed deterministic-nonce model scheme at the real Cheetah curve, with the deployed
8-limb secret-key encoding — the base scheme `cheetahWire` wraps. -/
noncomputable abbrev deployedDetI :
    SignatureAlg (OracleComp (unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)))
      (Msg (Fin p)) Wallet.Instance.G (ZMod Wallet.Cheetah.Curve.n)
      (ZMod Wallet.Cheetah.Curve.n × ZMod Wallet.Cheetah.Curve.n) :=
  deployedDet (ZMod Wallet.Cheetah.Curve.n) Wallet.Instance.G Wallet.Instance.g
    Wallet.Refine.encode Wallet.Instance.ptLimbs Wallet.Followup.deployedSkLimbs

/-- **The wire presentation of `deployedDet`** through the executable types `Pt`, `ℕ × ℕ`, `List ℕ`.
Same `(message, publicKey, signature)` types as `cheetahStdRO`; model internals. -/
noncomputable def cheetahWire :
    SignatureAlg (OracleComp (unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)))
      (List Nat) Pt (ZMod Wallet.Cheetah.Curve.n) (Nat × Nat) :=
  SignatureAlg.Wire.scheme deployedDetI msgOf pkEnc sigEnc

/-- **Domain-restricted wire bound (B) at the real transport parameters.**  For a canonical
adversary against `cheetahWire` — one that forges and signs only `Canon` (length-5, limbs `< p`)
messages — the EUF-CMA advantage is dominated by that of the structured reduction
`reduceU deployedDetI msgOf pkEnc sigEnc adv`, a genuine `UnforgeableAdversary deployedDetI` to which
the single-key bound (`cheetah_det_euf_cma` / `multiKey_single_forking_det`) applies. -/
theorem cheetahWire_le_reduceU (adv : UnforgeableAdversary cheetahWire)
    (hforge : ∀ k, ∀ x ∈ support (adv.main k), Canon x.1)
    (hquery : ∀ k, AllQueriesSatisfy (adv.main k) (Sum.elim (fun _ => True) Canon)) :
    unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) adv ≤
      unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
        (SignatureAlg.Wire.reduceU deployedDetI msgOf pkEnc sigEnc adv) :=
  SignatureAlg.Wire.unforgeableAdvantage_le_dom deployedDetI msgOf
    (fun _a _b ha hb h => msgOf_inj_on_canon ha hb h) pkEnc sigEnc adv hforge hquery

end Wallet.Tx.Auth
