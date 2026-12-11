/-
  Wallet/SigScheme.lean — abstract deterministic signature interface.

  Deliberately tiny and import-free.  It is the *deterministic, executable* shape of the deployed scheme; the security
  proof refines it onto VCVio's probabilistic `SignatureAlg` (VCVio/CryptoFoundations/SignatureAlg.lean:49), whose
  keygen/sign are monadic computations in an oracle/randomness monad.  We do NOT import VCVio here.
-/
set_option autoImplicit false

namespace Wallet

/-- A deterministic signature scheme with partial key derivation and partial signing.
`keyOf` is `none` when the secret key is rejected (`sk = 0` or `sk >= n`, or a limb `>= 2^32`);
`sign` is `none` on invalid inputs or a zero guard (`nonce`, `chal` or `sig` equal to 0), or a bad key. -/
structure SigScheme where
  PK : Type
  SK : Type
  Sig : Type
  Msg : Type
  keyOf : SK → Option PK
  sign : SK → Msg → Option Sig
  verify : PK → Msg → Sig → Bool

/-- Correctness: whatever the signer outputs for a valid key verifies under the derived public key. -/
def SigScheme.Correct (S : SigScheme) : Prop :=
  ∀ (sk : S.SK) (m : S.Msg) (σ : S.Sig) (pk : S.PK),
    S.sign sk m = some σ → S.keyOf sk = some pk → S.verify pk m σ = true

end Wallet
