import Wallet.Tx.Auth

/-! # Parametric-hash executable Schnorr signer (transport groundwork)

The executable Cheetah Schnorr signer hashes with the pure `Wallet.Tip5.hashVarlen` at three sites
(the nonce hash and the challenge hash in `sign`, the challenge hash in `verify`).  This file factors
that hash into a **monadic slot** `H : List ℕ → m (List ℕ)` so the shipped binary is one instance
(`m := Id`, `H := pure ∘ hashVarlen`) and the random-oracle model another
(`m := OracleComp (… + (List (Fin p) →ₒ Dig))`).  The pure `Cheetah.Schnorr.sign`/`verify`/
`verifyStrict` are **not** modified — these are new, additive definitions.

The identification of real Tip5 with a random oracle is NOT introduced here as any hypothesis or axiom; it lives only in
prose. 
-/

set_option autoImplicit false

open NockchainTx Wallet.Cheetah Wallet.Cheetah.Curve OracleComp OracleSpec

namespace Wallet.Cheetah.Schnorr

/-- Deterministic Schnorr signing with a monadic hash slot `H` (nonce hash + challenge hash). -/
def signWith {m : Type → Type} [Monad m] (H : List Nat → m (List Nat))
    (skBelts msg : List Nat) : m (Option (Nat × Nat)) := do
  match skOf skBelts with
  | none => pure none
  | some sk =>
    let pk := chScal sk gen
    let d1 ← H (xy pk ++ msg ++ skBelts)
    let nonce := truncGOrder d1
    if nonce = 0 then pure none
    else
      let R := chScal nonce gen
      let d2 ← H (xy R ++ xy pk ++ msg)
      let chal := truncGOrder d2
      if chal = 0 then pure none
      else
        let s := (nonce + chal * sk) % n
        if s = 0 then pure none else pure (some (chal, s))

/-- `verify:affine:schnorr` with a monadic hash slot `H` (challenge hash). -/
def verifyWith {m : Type → Type} [Monad m] (H : List Nat → m (List Nat))
    (pk : Pt) (msg : List Nat) (chal s : Nat) : m Bool := do
  let R := recomputeR pk chal s
  let d ← H (xy R ++ xy pk ++ msg)
  return decide (0 < chal) && decide (chal < n) && decide (0 < s) && decide (s < n) &&
    decide (chal = truncGOrder d)

/-- Strict verification with a monadic hash slot `H` (the extra `pk`/`R` checks around `verifyWith`). -/
def verifyStrictWith {m : Type → Type} [Monad m] (H : List Nat → m (List Nat))
    (pk : Pt) (msg : List Nat) (chal s : Nat) : m Bool := do
  let b ← verifyWith H pk msg chal s
  return basedPt pk && onCurve pk && !pk.inf && decide (chScal n pk = Curve.id) &&
    !(recomputeR pk chal s).inf && b

/-! ## Instance (a): the shipped binary is the `Id` instance with `H := pure ∘ hashVarlen` -/

theorem signWith_Id (skBelts msg : List Nat) :
    signWith (m := Id) (fun l => pure (Wallet.Tip5.hashVarlen l)) skBelts msg = sign skBelts msg :=
  rfl

theorem verifyWith_Id (pk : Pt) (msg : List Nat) (chal s : Nat) :
    verifyWith (m := Id) (fun l => pure (Wallet.Tip5.hashVarlen l)) pk msg chal s =
      verify pk msg chal s :=
  rfl

theorem verifyStrictWith_Id (pk : Pt) (msg : List Nat) (chal s : Nat) :
    verifyStrictWith (m := Id) (fun l => pure (Wallet.Tip5.hashVarlen l)) pk msg chal s =
      verifyStrict pk msg chal s :=
  rfl

/-! ## Pure-hash collapse: with `H := pure ∘ hashVarlen` the monadic forms are `pure` of the pure
functions, over any ambient oracle spec (used for the `cheetahStd` tie over `ProbComp`). -/

theorem signWith_pure {ι : Type} {spec : OracleSpec ι} (sk msg : List Nat) :
    signWith (fun l => (pure (Wallet.Tip5.hashVarlen l) : OracleComp spec (List Nat))) sk msg =
      (pure (sign sk msg) : OracleComp spec (Option (Nat × Nat))) := by
  simp only [signWith, sign]
  cases skOf sk with
  | none => rfl
  | some s => simp only [pure_bind]; split_ifs <;> rfl

theorem verifyWith_pure {ι : Type} {spec : OracleSpec ι} (pk : Pt) (msg : List Nat) (chal s : Nat) :
    verifyWith (fun l => (pure (Wallet.Tip5.hashVarlen l) : OracleComp spec (List Nat)))
        pk msg chal s = (pure (verify pk msg chal s) : OracleComp spec Bool) := by
  simp only [verifyWith, verify, pure_bind]

theorem verifyStrictWith_pure {ι : Type} {spec : OracleSpec ι}
    (pk : Pt) (msg : List Nat) (chal s : Nat) :
    verifyStrictWith (fun l => (pure (Wallet.Tip5.hashVarlen l) : OracleComp spec (List Nat)))
        pk msg chal s = (pure (verifyStrict pk msg chal s) : OracleComp spec Bool) := by
  simp only [verifyStrictWith, verifyStrict, verifyWith_pure, pure_bind]

end Wallet.Cheetah.Schnorr

namespace Wallet.Tx.Auth

open SignatureAlg Wallet.Cheetah.Schnorr

/-- The executable Cheetah Schnorr scheme with a monadic hash slot `H`, over an arbitrary ambient
oracle spec; key generation is the unchanged uniform sampler (independent of `H`), lifted. -/
noncomputable def cheetahStdH {ι : Type} {spec : OracleSpec ι}
    [MonadLiftT ProbComp (OracleComp spec)]
    (H : List Nat → OracleComp spec (List Nat)) :
    SignatureAlg (OracleComp spec) (List Nat) Pt (List Nat) (Nat × Nat) where
  keygen := liftM (m := ProbComp) (α := Pt × List Nat) (do
    let k ← $ᵗ (ZMod Wallet.Cheetah.Curve.n)
    pure (Wallet.Cheetah.Curve.chScal k.val Wallet.Cheetah.Curve.gen,
      List.ofFn fun i => (Wallet.Followup.deployedSkLimbs k i).val))
  sign _ sk m := (·.getD (0, 0)) <$> signWith H sk m
  verify pk m σ := verifyStrictWith H pk m σ.1 σ.2

/-- **Tie (ii):** the shipped standard-model scheme `cheetahStd` is the Tip5 instance of `cheetahStdH`
over `ProbComp = OracleComp unifSpec` (`H = pure ∘ hashVarlen`).  Not `rfl` (the `if`/`<$>`/`pure` of
the pure signer do not commute definitionally); discharged by the `…_pure` collapse lemmas. -/
theorem cheetahStd_eq_cheetahStdH :
    cheetahStd = cheetahStdH (spec := unifSpec) (fun l => pure (Wallet.Tip5.hashVarlen l)) := by
  unfold cheetahStd cheetahStdH
  congr 1
  all_goals first
    | rfl
    | (funext a b c; simp only [signWith_pure, map_pure, verifyStrictWith_pure])

end Wallet.Tx.Auth
