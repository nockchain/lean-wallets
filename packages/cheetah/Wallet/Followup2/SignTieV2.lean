import Wallet.Followup2.SignTie2
import Wallet.Instance.EufV2

/-!
# The v2 sign tie (follow-up to `SignTie`/`SignTie2`)

The v2 executable signer `SchnorrV2.signV2` on the deployed key `SecKey.ofScalar k` hashes, for
its nonce, exactly the two inputs `tag :: (xy pk ++ m ++ limbs)` (`tag = 1, 2`), and these are the
typed model's `nonceLimbsV2 ptLimbs tagV2ᵢ pk m (deployedSkLimbs k)` mapped to `Nat`.
-/

set_option autoImplicit false

namespace Wallet.Followup2

open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Cheetah.Schnorr Wallet.Followup

/-- (1) Both v2 hash inputs on `ofScalar k` are the mapped typed `nonceLimbsV2` points. -/
theorem v2Input_tie_bridge (k : ZMod n) (hk : k ≠ 0) (m : Fin 5 → Fin p) :
    SchnorrV2.v2Input SchnorrV2.tag0 (chScal k.val gen) ((List.ofFn m).map Fin.val)
        (SecKey.ofScalar k).limbs =
      (Wallet.Refine.NonceV2.nonceLimbsV2 (fun P : Wallet.Cheetah.Pt =>
          Wallet.Instance.pointLimbs (Wallet.Bridge.toPoint P)) Wallet.Instance.tagV2₀
        (chScal k.val gen) m (deployedSkLimbs k)).map Fin.val ∧
    SchnorrV2.v2Input SchnorrV2.tag1 (chScal k.val gen) ((List.ofFn m).map Fin.val)
        (SecKey.ofScalar k).limbs =
      (Wallet.Refine.NonceV2.nonceLimbsV2 (fun P : Wallet.Cheetah.Pt =>
          Wallet.Instance.pointLimbs (Wallet.Bridge.toPoint P)) Wallet.Instance.tagV2₁
        (chScal k.val gen) m (deployedSkLimbs k)).map Fin.val := by
  have h := nonce_preimage_tie_bridge' k hk m
  constructor <;>
  · simp only [SchnorrV2.v2Input, SchnorrV2.pre, Wallet.Refine.NonceV2.nonceLimbsV2,
      List.map_cons, h]
    rfl

/-- (2) `signV2` on `ofScalar k`, with both nonce preimages visible. -/
theorem signV2_preimage (k : ZMod n) (hk : k ≠ 0) (m : List ℕ) :
    SchnorrV2.signV2 (SecKey.ofScalar k).limbs m =
      SchnorrV2.signBody k.val (chScal k.val gen) m
        ((SchnorrV2.low5 (Wallet.Tip5.hashVarlen
            (1 :: (xy (chScal k.val gen) ++ m ++ (SecKey.ofScalar k).limbs))) +
          p ^ 5 * SchnorrV2.low5 (Wallet.Tip5.hashVarlen
            (2 :: (xy (chScal k.val gen) ++ m ++ (SecKey.ofScalar k).limbs)))) % n) := by
  rw [SchnorrV2.signV2_of_skOf (skOf_ofScalar k hk)]
  rfl

end Wallet.Followup2
