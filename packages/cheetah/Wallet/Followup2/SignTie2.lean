import Wallet.Followup2.SignTie

/-!
# Closing the gaps of `SignTie`

(a) `sign_preimage`: `sign` on `ofScalar k` reads its nonce from `hashVarlen` of exactly
`xy (chScal k.val gen) ++ m ++ limbs`.  (b) `chScal_ne_inf`: for `k ≠ 0`, `chScal k.val gen`
is a finite point, so `nonce_preimage_tie_bridge'` needs no `inf` hypothesis.
-/

set_option autoImplicit false

namespace Wallet.Followup2

open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Cheetah.Schnorr Wallet.Followup

/-- (a) The full `sign` result on `ofScalar k`, with the nonce preimage visible. -/
theorem sign_preimage (k : ZMod n) (hk : k ≠ 0) (m : List ℕ) :
    sign (SecKey.ofScalar k).limbs m =
      (let nonce := truncGOrder (Wallet.Tip5.hashVarlen
          (xy (chScal k.val gen) ++ m ++ (SecKey.ofScalar k).limbs))
       if nonce = 0 then none
       else
        let R := chScal nonce gen
        let chal := truncGOrder (Wallet.Tip5.hashVarlen (xy R ++ xy (chScal k.val gen) ++ m))
        if chal = 0 then none
        else
          let s := (nonce + chal * k.val) % n
          if s = 0 then none else some (chal, s)) := by
  simp only [sign, skOf_ofScalar k hk]

/-- (b) `k ≠ 0` gives a finite point `chScal k.val gen`. -/
theorem chScal_ne_inf (k : ZMod n) (hk : k ≠ 0) : (chScal k.val gen).inf = false := by
  have hv := Wallet.Bridge.valid_chScal k.val Wallet.Bridge.valid_gen
  by_contra hne
  have hinf : (chScal k.val gen).inf = true := by simpa using hne
  have hinf' : (Wallet.Bridge.convPt (chScal k.val gen)).inf = true := hinf
  have h0 : Wallet.Bridge.toPoint (chScal k.val gen) = 0 := by
    obtain ⟨_, hrel⟩ := Wallet.Bridge.curveRel_toPoint hv
    simpa [hinf'] using hrel
  rw [Wallet.Bridge.toPoint_chScal_gen] at h0
  have h1 : ((k.val : ZMod n) • Wallet.Instance.g : Wallet.Instance.G) = 0 :=
    Subtype.ext h0
  rw [ZMod.natCast_zmod_val] at h1
  exact hk (Wallet.Instance.smul_g_injective (a₁ := k) (a₂ := 0) (by simpa using h1))

/-- (3) with the Bridge, no `inf` hypothesis. -/
theorem nonce_preimage_tie_bridge' (k : ZMod n) (hk : k ≠ 0) (m : Fin 5 → Fin p) :
    xy (chScal k.val gen) ++ (List.ofFn m).map Fin.val ++ (SecKey.ofScalar k).limbs =
      (Wallet.Refine.Nonce.nonceLimbs (fun P : Wallet.Cheetah.Pt =>
          Wallet.Instance.pointLimbs (Wallet.Bridge.toPoint P)) (chScal k.val gen) m
        (deployedSkLimbs k)).map Fin.val :=
  nonce_preimage_tie_bridge k m (chScal_ne_inf k hk)

end Wallet.Followup2
