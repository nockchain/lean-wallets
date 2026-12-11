import Wallet.Tx.WireEuf
import Wallet.Bridge.Verify
import Wallet.Followup2.SignTie2

/-! # Honest canonical encodings for the transport

`pkEnc : CanonicalEncoding G Pt` and `sigEnc : CanonicalEncoding (ZMod n × ZMod n) (ℕ × ℕ)` are the
public-key and signature encodings that present `deployedDet` (Mathlib group `G`, scalars `ZMod n`)
through the executable wire types of `cheetahStdRO` (`Pt`, `ℕ × ℕ`).

`pkEnc` is **honest**: its (noncomputable) section is pinned to the real representation —
`toPoint (pkEncode a) = a` for every `a : G` (`toPoint_pkEncode`), so `pkEncode` is a genuine
coordinate change, not a discrete-log oracle; and it agrees with executable key generation on every
honest key, `pkEncode (k • g) = chScal k.val gen` (`pkEncode_smul`).  (The literal
`pkEncode (toPoint P) = P` for *all* valid `P` is false — the point at infinity has many based limb
representatives — but holds on every key the game produces, which is the `chScal` form.)  `sigEnc`'s
section is `ZMod.val` on both coordinates, injective (`sigEncode_injective`).
-/

set_option autoImplicit false

open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Bridge Wallet.Instance
open NockchainTx.Cheetah
open SignatureAlg

namespace Wallet.Tx.Auth

/-! ## Public-key encoding `G → Pt` -/

/-- The discrete log in `G = ⟨g⟩`: the inverse of the bijection `(· • g) : ZMod n → G`. -/
noncomputable def dlogG : Wallet.Instance.G → ZMod Wallet.Cheetah.Curve.n :=
  (Equiv.ofBijective _ Wallet.Instance.smul_g_bijective).symm

theorem dlogG_smul (k : ZMod Wallet.Cheetah.Curve.n) : dlogG (k • Wallet.Instance.g) = k :=
  (Equiv.ofBijective _ Wallet.Instance.smul_g_bijective).symm_apply_apply k

theorem smul_dlogG (a : Wallet.Instance.G) : dlogG a • Wallet.Instance.g = a :=
  (Equiv.ofBijective _ Wallet.Instance.smul_g_bijective).apply_symm_apply a

/-- The honest executable representative of a group element: `chScal (dlog a) gen`. -/
noncomputable def pkEncode (a : Wallet.Instance.G) : Pt := chScal (dlogG a).val gen

/-- **Honesty pin:** the Mathlib point of `pkEncode a` is exactly `a`. -/
theorem toPoint_pkEncode (a : Wallet.Instance.G) :
    toPoint (pkEncode a) = (a : CheetahCurveAffine.Point) := by
  rw [pkEncode, toPoint_chScal_gen, ZMod.natCast_zmod_val, smul_dlogG]

/-- **Keygen agreement:** on an honest key `k • g`, `pkEncode` is the executable public key. -/
theorem pkEncode_smul (k : ZMod Wallet.Cheetah.Curve.n) :
    pkEncode (k • Wallet.Instance.g) = chScal k.val gen := by
  rw [pkEncode, dlogG_smul]

theorem pkEncode_injective : Function.Injective pkEncode := by
  intro a b h
  apply Subtype.ext
  have := congrArg toPoint h
  rwa [toPoint_pkEncode, toPoint_pkEncode] at this

theorem dlogG_ne_zero {a : Wallet.Instance.G} (ha : a ≠ 0) : dlogG a ≠ 0 := by
  intro h
  apply ha
  have hs := smul_dlogG a
  rw [h, zero_smul] at hs
  exact hs.symm

/-- **Point-level honesty (condition 2):** `pkEncode a` is the *coordinate* encoding of `a` — its
executable limbs `xy` are exactly `a`'s point limbs (`xy_eq_pointLimbs`).  So the reducer computes
`pkEncode` from `a`'s coordinates, not from a discrete log; `pkEncode_smul`'s `via k` form is only a
convenient definition. -/
theorem pkEncode_eq_coords {a : Wallet.Instance.G} (ha : a ≠ 0) :
    Wallet.Cheetah.Schnorr.xy (pkEncode a) =
      (Wallet.Instance.pointLimbs (a : CheetahCurveAffine.Point)).map Fin.val := by
  have hinf : (chScal (dlogG a).val gen).inf = false :=
    Wallet.Followup2.chScal_ne_inf (dlogG a) (dlogG_ne_zero ha)
  have hval : Wallet.Bridge.Valid (chScal (dlogG a).val gen) :=
    Wallet.Bridge.valid_chScal (dlogG a).val Wallet.Bridge.valid_gen
  have hpk : pkEncode a = chScal (dlogG a).val gen := rfl
  have htp : toPoint (chScal (dlogG a).val gen) = (a : CheetahCurveAffine.Point) := by
    rw [← hpk]; exact toPoint_pkEncode a
  rw [hpk, xy_eq_pointLimbs hval hinf, htp]

/-- The exact parser for `pkEncode`: accept `P` exactly when it is some `pkEncode a`. -/
noncomputable def pkDecode (P : Pt) : Option Wallet.Instance.G := by
  classical
  exact if h : ∃ a : Wallet.Instance.G, pkEncode a = P then some h.choose else none

theorem pkDecode_eq_some_iff (P : Pt) (a : Wallet.Instance.G) :
    pkDecode P = some a ↔ P = pkEncode a := by
  classical
  constructor
  · intro hd
    unfold pkDecode at hd
    by_cases h : ∃ a : Wallet.Instance.G, pkEncode a = P
    · rw [dif_pos h, Option.some.injEq] at hd
      subst hd
      exact h.choose_spec.symm
    · rw [dif_neg h] at hd; exact absurd hd (by simp)
  · intro hP
    have h : ∃ a : Wallet.Instance.G, pkEncode a = P := ⟨a, hP.symm⟩
    unfold pkDecode
    rw [dif_pos h, Option.some.injEq]
    exact pkEncode_injective (h.choose_spec.trans hP)

/-- **`pkEnc`**: the honest canonical public-key encoding `G → Pt`. -/
noncomputable def pkEnc : CanonicalEncoding Wallet.Instance.G Pt where
  encode := pkEncode
  decode := pkDecode
  decode_eq_some_iff := pkDecode_eq_some_iff
  fallback := Wallet.Instance.g

/-! ## Signature encoding `(ZMod n × ZMod n) → (ℕ × ℕ)` -/

/-- The wire signature: the `ZMod n` coordinates as naturals. -/
def sigEncode (σ : ZMod Wallet.Cheetah.Curve.n × ZMod Wallet.Cheetah.Curve.n) : ℕ × ℕ :=
  (σ.1.val, σ.2.val)

theorem sigEncode_injective : Function.Injective sigEncode := by
  intro a b h
  simp only [sigEncode, Prod.mk.injEq] at h
  exact Prod.ext (ZMod.val_injective _ h.1) (ZMod.val_injective _ h.2)

/-- The exact parser: in-range naturals cast back, everything else rejected. -/
def sigDecode (w : ℕ × ℕ) :
    Option (ZMod Wallet.Cheetah.Curve.n × ZMod Wallet.Cheetah.Curve.n) :=
  if w.1 < Wallet.Cheetah.Curve.n ∧ w.2 < Wallet.Cheetah.Curve.n then
    some ((w.1 : ZMod Wallet.Cheetah.Curve.n), (w.2 : ZMod Wallet.Cheetah.Curve.n)) else none

theorem sigDecode_eq_some_iff (w : ℕ × ℕ)
    (σ : ZMod Wallet.Cheetah.Curve.n × ZMod Wallet.Cheetah.Curve.n) :
    sigDecode w = some σ ↔ w = sigEncode σ := by
  haveI : NeZero Wallet.Cheetah.Curve.n := ⟨Wallet.Instance.fact_prime_n.out.ne_zero⟩
  unfold sigDecode sigEncode
  constructor
  · intro hd
    by_cases h : w.1 < Wallet.Cheetah.Curve.n ∧ w.2 < Wallet.Cheetah.Curve.n
    · rw [if_pos h, Option.some.injEq] at hd
      subst hd
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt h.2, Prod.mk.eta]
    · rw [if_neg h] at hd; exact absurd hd (by simp)
  · intro hw
    subst hw
    rw [if_pos ⟨ZMod.val_lt σ.1, ZMod.val_lt σ.2⟩]
    simp only [ZMod.natCast_zmod_val, Prod.mk.eta]

/-- **`sigEnc`**: the canonical signature encoding `(ZMod n × ZMod n) → (ℕ × ℕ)` via `ZMod.val`. -/
def sigEnc : CanonicalEncoding (ZMod Wallet.Cheetah.Curve.n × ZMod Wallet.Cheetah.Curve.n) (ℕ × ℕ) where
  encode := sigEncode
  decode := sigDecode
  decode_eq_some_iff := sigDecode_eq_some_iff
  fallback := (0, 0)

end Wallet.Tx.Auth
