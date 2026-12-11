import Wallet.Followup.SkLimbs
import Wallet.Bridge.Verify

/-!
# Tying `deployedSkLimbs` to the executable signer `Schnorr.sign`

`SecKey.ofScalar k` is the deployed `atom-to-t8` key (8 little-endian 32-bit limbs of `k`).
Proved: its limbs are `deployedSkLimbs k` (`ofScalar_limbs`); `rep 5` of them is `k.val`
(`rep32_ofScalar`, `skOf_ofScalar`); hence the nonce preimage hashed by `sign`,
`xy (chScal k.val gen) ++ m ++ limbs`, is `nonceLimbs ptLimbs pk m (deployedSkLimbs k)` mapped
to `Nat` (`nonce_preimage_tie`), where the pk part is `Bridge.xy_eq_pointLimbs`.
-/

set_option autoImplicit false

namespace Wallet.Followup2

open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Cheetah.Schnorr Wallet.Followup

/-- Digits of `v`, as a list of length `k`. -/
def ds (v k : ℕ) : List ℕ := (List.range k).map (digit v)

theorem ds_succ (v k : ℕ) : ds v (k + 1) = digit v 0 :: ds (v / 2 ^ 32) k := by
  unfold ds
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, digit, Nat.div_div_eq_div_mul, ← pow_add]
  congr 3; omega

theorem rep32_ds (k : ℕ) : ∀ v, rep32 (ds v k) = v % 2 ^ (32 * k) := by
  induction k with
  | zero => intro v; simp [ds, rep32, Nat.mod_one]
  | succ k ih =>
    intro v
    rw [ds_succ]
    simp only [rep32, List.foldr_cons] at ih ⊢
    rw [ih, show 2 ^ (32 * (k + 1)) = 2 ^ 32 * 2 ^ (32 * k) by ring, Nat.mod_mul]
    simp [digit]

theorem ofFn_deployedSkLimbs (k : ZMod n) :
    (List.ofFn (deployedSkLimbs k)).map Fin.val = ds k.val 8 := by
  apply List.ext_getElem
  · simp [ds]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_ofFn, ds, List.getElem_range, deployedSkLimbs]

/-- The deployed `t8` secret key of a scalar. -/
def SecKey.ofScalar (k : ZMod n) : SecKey where
  limbs := ds k.val 8
  len := by simp [ds]
  small := by
    intro l hl
    simp only [ds, List.mem_map] at hl
    obtain ⟨i, _, rfl⟩ := hl
    exact Nat.mod_lt _ (by positivity)

/-- (1) The limbs of `ofScalar k` are `deployedSkLimbs k`. -/
theorem ofScalar_limbs (k : ZMod n) :
    (SecKey.ofScalar k).limbs = (List.ofFn (deployedSkLimbs k)).map Fin.val :=
  (ofFn_deployedSkLimbs k).symm

/-- (2) `rep 5` reconstructs `k.val`. -/
theorem rep32_ofScalar (k : ZMod n) : rep32 (SecKey.ofScalar k).limbs = k.val := by
  show rep32 (ds k.val 8) = _
  rw [rep32_ds]
  exact Nat.mod_eq_of_lt (lt_trans (ZMod.val_lt k) n_lt_two_pow_256)

/-- `skOf` accepts `ofScalar k` exactly when `k ≠ 0`, returning `k.val`. -/
theorem skOf_ofScalar (k : ZMod n) (hk : k ≠ 0) :
    skOf (SecKey.ofScalar k).limbs = some k.val := by
  have : NeZero n := ⟨by unfold n; norm_num⟩
  have hs : ∀ l ∈ (SecKey.ofScalar k).limbs, l < 2 ^ 32 := (SecKey.ofScalar k).small
  have hv : k.val ≠ 0 := by simpa [ZMod.val_eq_zero] using hk
  unfold skOf
  rw [if_pos (by simpa using hs), rep32_ofScalar, if_pos ⟨hv, ZMod.val_lt k⟩]

/-- (3) The nonce preimage hashed by `sign` (`xy pk ++ m ++ skBelts`, with `pk = chScal sk gen`
and `sk = k.val` as `sign` reconstructs it) is `nonceLimbs ptLimbs pk m (deployedSkLimbs k)`
mapped to `Nat`, for `ptLimbs` any limb map agreeing with `xy` on this pk (the Bridge supplies
`xy_eq_pointLimbs`, see `nonce_preimage_tie_bridge`). -/
theorem nonce_preimage_tie {G : Type} (ptLimbs : G → List (Fin p)) (pk : G) (k : ZMod n)
    (m : Fin 5 → Fin p)
    (hpk : xy (chScal k.val gen) = (ptLimbs pk).map Fin.val) :
    xy (chScal k.val gen) ++ (List.ofFn m).map Fin.val ++ (SecKey.ofScalar k).limbs =
      (Wallet.Refine.Nonce.nonceLimbs ptLimbs pk m (deployedSkLimbs k)).map Fin.val := by
  simp [Wallet.Refine.Nonce.nonceLimbs, hpk, ofScalar_limbs, List.map_append]

/-- (3) with the pk side from the Bridge: `ptLimbs := Instance.pointLimbs ∘ toPoint`-style. -/
theorem nonce_preimage_tie_bridge (k : ZMod n) (m : Fin 5 → Fin p)
    (hinf : (chScal k.val gen).inf = false) :
    xy (chScal k.val gen) ++ (List.ofFn m).map Fin.val ++ (SecKey.ofScalar k).limbs =
      (Wallet.Refine.Nonce.nonceLimbs (fun P : Wallet.Cheetah.Pt =>
          Wallet.Instance.pointLimbs (Wallet.Bridge.toPoint P)) (chScal k.val gen) m
        (deployedSkLimbs k)).map Fin.val :=
  nonce_preimage_tie _ _ k m
    (Wallet.Bridge.xy_eq_pointLimbs (Wallet.Bridge.valid_chScal _ Wallet.Bridge.valid_gen) hinf)

/-- Non-vacuity: the scalar `1` is accepted and `sign` reads it back as `1`. -/
example : skOf (SecKey.ofScalar (1 : ZMod n)).limbs = some 1 := by
  have : Fact (1 < n) := ⟨by unfold n; norm_num⟩
  rw [skOf_ofScalar _ one_ne_zero, ZMod.val_one]

end Wallet.Followup2
