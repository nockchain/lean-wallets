import Wallet.Tx.AuthCurveBridge
import Wallet.Tx.AuthWire
import Wallet.Followup2.SignTie2
import Wallet.Refine.SkFinder

/-! # Sign-direction computational bridges for the transport (A1 sign-equality ingredients)

The freshness-independent half of the (A1) sign-direction agreement: the executable signer
`signWith H_RO` and the model signer `deployedDet.sign` make their two random-oracle queries at the
**same cells** and produce **matching** outputs (through `sigEnc`), on a canonical message with a
nonzero key.  These are the input/output ties the `AgreeUntilBad` agreement (off the abort event)
consumes:

* `nonce_input_match` — the nonce RO input `xy pk ++ msg ++ skBelts` reindexes to the model
  `nonceLimbs ptLimbs (k•g) (msgOf msg) (deployedSkLimbs k)` (via `reindexIn_nonceInput`-style ties);
* `challenge_input_match` — the challenge RO input `xy R ++ xy pk ++ msg` reindexes to the model
  `limbs ptLimbs (((k•g), msgOf msg), encode d1 • g)` (the limb encoding `limbBody_eq` exposes);
* `encode_val` / `s_tie` — the executable scalars `truncGOrder (reindexOut d)` and
  `(nonce + chal·sk) % n` are `ZMod.val` of the model scalars `encode d` and `encode d1 + encode d2·k`.
-/

set_option autoImplicit false

open OracleComp OracleSpec
open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Cheetah.Schnorr Wallet.Followup Wallet.Followup2
open Wallet.Instance Wallet.Bridge Wallet.Refine Wallet.Refine.Nonce Wallet.Refine.KeyPrefixGame

namespace Wallet.Tx.Auth

variable [SampleableType Wallet.Refine.Dig]

omit [SampleableType Wallet.Refine.Dig] in
/-- The executable scalar `truncGOrder l` is always `< n`. -/
theorem truncGOrder_lt (l : List Nat) : truncGOrder l < n :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h => by simp [n] at h))

omit [SampleableType Wallet.Refine.Dig] in
/-- `(encode d).val` is the executable nonce/challenge scalar `truncGOrder (reindexOut d)`. -/
theorem encode_val (d : Wallet.Refine.Dig) :
    (Wallet.Refine.encode d).val = truncGOrder (List.ofFn fun i => (d i).val) := by
  rw [Wallet.Refine.encode, ZMod.val_natCast, Nat.mod_eq_of_lt (truncGOrder_lt _)]

omit [SampleableType Wallet.Refine.Dig] in
/-- The executable nonce point is finite when the nonce scalar is nonzero. -/
theorem chScal_trunc_ne_inf (d : Wallet.Refine.Dig)
    (hne : truncGOrder (List.ofFn fun i => (d i).val) ≠ 0) :
    (chScal (truncGOrder (List.ofFn fun i => (d i).val)) gen).inf = false := by
  have he : Wallet.Refine.encode d ≠ 0 := fun h => hne (by
    have := congrArg ZMod.val h; rwa [encode_val, ZMod.val_zero] at this)
  have := chScal_ne_inf (Wallet.Refine.encode d) he
  rwa [encode_val] at this

/-- `reindexIn` distributes over list append. -/
theorem reindexIn_append (a b : List Nat) : reindexIn (a ++ b) = reindexIn a ++ reindexIn b := by
  simp [reindexIn, List.map_append]

/-- **Nonce-input match.**  The executable deterministic-nonce RO input reindexes to the model
`nonceLimbs` input, for a nonzero key and a canonical message. -/
theorem nonce_input_match (k : ZMod Wallet.Cheetah.Curve.n) (hk : k ≠ 0) {msg : List Nat}
    (hc : Canon msg) :
    reindexIn (xy (chScal k.val gen) ++ msg ++ (SecKey.ofScalar k).limbs) =
      nonceLimbs Wallet.Instance.ptLimbs ((k • Wallet.Instance.g : Wallet.Instance.G)) (msgOf msg)
        (deployedSkLimbs k) := by
  rw [reindexIn_append, reindexIn_append,
    reindexIn_xy (Wallet.Bridge.valid_chScal k.val Wallet.Bridge.valid_gen) (chScal_ne_inf k hk),
    reindexIn_canon hc, Wallet.Followup2.ofScalar_limbs, reindexIn_map_val, nonceLimbs]
  congr 2
  rw [toPoint_chScal_gen, ZMod.natCast_zmod_val]
  rfl

/-- **Challenge-input match.**  The executable challenge RO input reindexes to the model `limbs`
input, past the nonce check, for a nonzero key and a canonical message. -/
theorem challenge_input_match (k : ZMod Wallet.Cheetah.Curve.n) (hk : k ≠ 0)
    (d1 : Wallet.Refine.Dig) (hn : truncGOrder (List.ofFn fun i => (d1 i).val) ≠ 0)
    {msg : List Nat} (hc : Canon msg) :
    reindexIn (xy (chScal (truncGOrder (List.ofFn fun i => (d1 i).val)) gen) ++
        xy (chScal k.val gen) ++ msg) =
      limbs Wallet.Instance.ptLimbs
        (((k • Wallet.Instance.g : Wallet.Instance.G), msgOf msg),
          (Wallet.Refine.encode d1 • Wallet.Instance.g : Wallet.Instance.G)) := by
  rw [reindexIn_append, reindexIn_append,
    reindexIn_xy (Wallet.Bridge.valid_chScal _ Wallet.Bridge.valid_gen) (chScal_trunc_ne_inf d1 hn),
    reindexIn_xy (Wallet.Bridge.valid_chScal k.val Wallet.Bridge.valid_gen) (chScal_ne_inf k hk),
    reindexIn_canon hc, toPoint_chScal_encode, limbs]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl ?_) rfl
  rw [toPoint_chScal_gen, ZMod.natCast_zmod_val]; rfl

omit [SampleableType Wallet.Refine.Dig] in
/-- **`s`-coordinate tie.**  The executable `s = (nonce + chal·sk) % n` is `ZMod.val` of the model
`s_F = encode d1 + encode d2 · k`. -/
theorem s_tie (k : ZMod Wallet.Cheetah.Curve.n) (d1 d2 : Wallet.Refine.Dig) :
    (truncGOrder (List.ofFn fun i => (d1 i).val) +
        truncGOrder (List.ofFn fun i => (d2 i).val) * k.val) % n =
      (Wallet.Refine.encode d1 + Wallet.Refine.encode d2 * k).val := by
  haveI : NeZero n := ⟨Wallet.Instance.fact_prime_n.out.ne_zero⟩
  rw [← encode_val d1, ← encode_val d2, ZMod.val_add, ZMod.val_mul]
  conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-! ## The sign-direction transport (A1 sign-equality, clean computational form)

`cheetahStdDetSign` is the executable signer `signWith H_RO` re-expressed in **model-side** terms —
its two random-oracle queries land on the model cells `nonceLimbs` and `limbs` (nonce point
`encode d1 • g`), and it keeps the executable abort structure (short-circuit on nonce `= 0`, abort to
`(0, 0)` when nonce / challenge / `s` reduce to `0`).  `signWith_HRO_eq` is the clean computational
equality `(·.getD (0,0)) ∘ signWith H_RO = cheetahStdDetSign` on a canonical message with a nonzero
key: the whole executable-curve / Tip5-input transport, with no probabilistic content.  The remaining
(A1) step — the model-side abort hop `cheetahStdDetSign` vs the non-aborting `deployedDet`, charged in
W1 as `qS·9/p⁴` — is where `AgreeUntilBad` enters. -/

/-- Model-side deterministic signer (RO cells `nonceLimbs` / `limbs`, nonce point `encode d1 • g`)
carrying the executable abort structure: short-circuit on nonce `= 0`, abort to `(0, 0)` on
nonce / challenge / `s` `= 0`. -/
noncomputable def cheetahStdDetSign (k : ZMod Wallet.Cheetah.Curve.n) (msg : List Nat) :
    OracleComp (unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)) (Nat × Nat) := do
  let d1 ← (query (spec := unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)) (Sum.inr
    (nonceLimbs Wallet.Instance.ptLimbs ((k • Wallet.Instance.g : Wallet.Instance.G)) (msgOf msg)
      (deployedSkLimbs k))) : OracleComp _ Wallet.Refine.Dig)
  let nonce := truncGOrder (List.ofFn fun i => (d1 i).val)
  if nonce = 0 then pure (0, 0)
  else do
    let d2 ← (query (spec := unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)) (Sum.inr
      (limbs Wallet.Instance.ptLimbs (((k • Wallet.Instance.g : Wallet.Instance.G), msgOf msg),
        (Wallet.Refine.encode d1 • Wallet.Instance.g : Wallet.Instance.G)))) :
      OracleComp _ Wallet.Refine.Dig)
    let chal := truncGOrder (List.ofFn fun i => (d2 i).val)
    if chal = 0 then pure (0, 0)
    else
      let s := (nonce + chal * k.val) % n
      if s = 0 then pure (0, 0) else pure (chal, s)

/-- **Sign-direction transport (A1 sign-equality, clean form).**  On a canonical message with a
nonzero key, the executable random-oracle signer `signWith H_RO` (with its `(0,0)` default on abort)
equals the model-side `cheetahStdDetSign`.  This discharges the entire executable-curve / Tip5-input
transport as a single computational equality, leaving only the model-side abort hop for `AgreeUntilBad`. -/
theorem signWith_HRO_eq (k : ZMod Wallet.Cheetah.Curve.n) (hk : k ≠ 0) {msg : List Nat}
    (hc : Canon msg) :
    (fun o => o.getD (0, 0)) <$> signWith H_RO (SecKey.ofScalar k).limbs msg =
      cheetahStdDetSign k msg := by
  unfold signWith cheetahStdDetSign
  rw [skOf_ofScalar k hk]
  simp only [H_RO_query, map_bind, bind_assoc, pure_bind, apply_ite (f := fun x : OracleComp
    (unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)) (Option (Nat × Nat)) =>
      (fun o => o.getD (0, 0)) <$> x), map_pure, Option.getD_none, Option.getD_some]
  rw [nonce_input_match k hk hc]
  refine bind_congr fun draw1 => ?_
  by_cases h1 : truncGOrder (List.ofFn fun i => (draw1 i).val) = 0
  · simp only [h1, if_true]
  · simp only [h1, if_false]
    rw [challenge_input_match k hk draw1 h1 hc]

end Wallet.Tx.Auth
