/-
  Wallet/CT/SignProofs.lean — `ctSign skW m = Fast.Sign.sign (skW.map toNat) m` (hypothesis: `skW.length = 8`, needed
  because `skOf` accepts other lengths) and v2; composed with `SignP.sign_eq` to the spec.  Mathlib side.
-/
import Wallet.CT.Sign
import Wallet.CT.ModNProofs
import Wallet.CT.Tip5WProofs
import Wallet.CT.CurveProofs
import Wallet.Fast.SignProofs
set_option autoImplicit false

namespace Wallet.CT
namespace Sign
open Wallet.Cheetah.Schnorr

theorem hash_mod (l : List Nat) :
    Wallet.Fast.Tip5.hashVarlen (l.map (· % Cheetah.p)) = Wallet.Fast.Tip5.hashVarlen l := by
  have hp : 0 < Cheetah.p := by unfold Cheetah.p; omega
  have hpad : Wallet.Tip5.pad (l.map (· % Cheetah.p)) = (Wallet.Tip5.pad l).map (· % Cheetah.p) := by
    have h1 : 1 % Cheetah.p = 1 := Nat.mod_eq_of_lt (by unfold Cheetah.p; omega)
    simp only [Wallet.Tip5.pad, List.map_append, List.length_map, List.map_replicate, List.map_cons,
      List.map_nil, h1, Nat.zero_mod]
  have hm : ∀ x : Nat, Wallet.Fast.Tip5.montify (x % Cheetah.p) = Wallet.Fast.Tip5.montify x := by
    intro x
    unfold Wallet.Fast.Tip5.montify Wallet.Fast.Fp.ofNat
    rw [Nat.mod_mod]
  have hb : (Wallet.Tip5.pad (l.map (· % Cheetah.p))).map Wallet.Fast.Tip5.montify =
      (Wallet.Tip5.pad l).map Wallet.Fast.Tip5.montify := by
    rw [hpad, List.map_map]
    exact List.map_congr_left (fun x _ => hm x)
  unfold Wallet.Fast.Tip5.hashVarlen Wallet.Fast.Tip5.hashVarlenW
  rw [hb]

theorem toW_toNat (x : Nat) : (toW x).toNat = x % Cheetah.p := by
  have h : x % Cheetah.p < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by unfold Cheetah.p; omega)) (by unfold Cheetah.p; omega)
  unfold toW
  simp [Nat.toUInt64] <;> omega

theorem isZ4_iff (k : Scalar) : isZ4 k = true ↔ k.toNat = 0 := by
  have a0 := k.l0.toNat_lt
  have a1 := k.l1.toNat_lt
  have a2 := k.l2.toNat_lt
  have a3 := k.l3.toNat_lt
  have e : ∀ w : UInt64, w = 0 ↔ w.toNat = 0 := fun w => by
    rw [← UInt64.toNat_inj]; simp
  have o : ∀ a b : UInt64, (a ||| b) = 0 ↔ a = 0 ∧ b = 0 := fun a b => by
    rw [e, e a, e b, UInt64.toNat_or]
    exact Nat.or_eq_zero_iff
  have hb : ∀ x : UInt64, (isZeroBit x == 1) = true ↔ x = 0 := fun x => by
    rw [isZeroBit_eq]
    by_cases h : x = 0 <;> simp [Wallet.Fast.b2u, h]
  rw [isZ4, hb, o, o, o]
  simp only [e, Scalar.toNat]
  omega

theorem skOf_some (l : List Nat) (sk : Nat) (h : skOf l = some sk) :
    (∀ x ∈ l, x < 2 ^ 32) ∧ sk < Cheetah.Curve.n := by
  unfold skOf at h
  by_cases h1 : l.all (fun x => decide (x < 2 ^ 32)) = true
  · rw [if_pos h1] at h
    by_cases h2 : rep32 l ≠ 0 ∧ rep32 l < Cheetah.Curve.n
    · rw [if_pos h2] at h
      cases h
      refine ⟨fun x hx => ?_, h2.2⟩
      have := List.all_eq_true.mp h1 x hx
      simpa using this
    · rw [if_neg h2] at h; cases h
  · rw [if_neg h1] at h; cases h

theorem hash_ctW (L : List Nat) (ws : List UInt64) (h : ws.map UInt64.toNat = L.map (· % Cheetah.p)) :
    (Tip5.ctHashW ws.toArray).toList.map UInt64.toNat = Wallet.Fast.Tip5.hashVarlen L := by
  have e : ws.toArray.toList = ws := rfl
  have hb : ∀ x ∈ ws.toArray.toList, x.toNat < Cheetah.p := by
    intro x hx
    rw [e] at hx
    have : x.toNat ∈ L.map (· % Cheetah.p) := by rw [← h]; exact List.mem_map_of_mem hx
    obtain ⟨y, _, hy⟩ := List.mem_map.mp this
    rw [← hy]; exact Nat.mod_lt _ (by unfold Cheetah.p; omega)
  rw [Tip5.ctHashW_eq _ hb, e, h, ← Wallet.Fast.Tip5.hashVarlen_eq, hash_mod]

theorem preW_map (pk : Cheetah.Pt) (m : List Nat) (skW : List UInt64) (hs : ∀ x ∈ skW, x.toNat < 2 ^ 32) :
    (preW pk m skW).map UInt64.toNat = (xy pk ++ m ++ skW.map UInt64.toNat).map (· % Cheetah.p) := by
  simp only [preW, List.map_append, List.map_map]
  have h1 : (UInt64.toNat ∘ toW) = (· % Cheetah.p) := by
    funext x; exact toW_toNat x
  rw [h1]
  congr 1
  refine List.map_congr_left (fun x hx => ?_)
  show x.toNat = x.toNat % Cheetah.p
  exact (Nat.mod_eq_of_lt (lt_trans (hs x hx) (by unfold Cheetah.p; omega))).symm

theorem trunc_lt (d : List UInt64) : (ModN.ctTrunc d).toNat < Cheetah.Curve.n := by
  rw [ModN.ctTrunc_eq]
  exact Nat.mod_lt _ (by unfold Cheetah.Curve.n; norm_num)

theorem nonceV2_lt (a b : List UInt64) : (ModN.ctNonceV2 a b).toNat < Cheetah.Curve.n := by
  rw [ModN.ctNonceV2_eq]
  exact Nat.mod_lt _ (by unfold Cheetah.Curve.n; norm_num)

theorem isZ4_eq (k : Scalar) : isZ4 k = decide (k.toNat = 0) := by
  by_cases h : k.toNat = 0
  · rw [decide_eq_true h]; exact (isZ4_iff k).mpr h
  · rw [decide_eq_false h]; cases h' : isZ4 k
    · rfl
    · exact absurd ((isZ4_iff k).mp h') h

theorem ctSignBody_eq (sk : Scalar) (pk : Cheetah.Pt) (m : List Nat) (nonce : Scalar)
    (hn : nonce.toNat < Cheetah.Curve.n) (hsk : sk.toNat < Cheetah.Curve.n) :
    ctSignBody sk pk m nonce = Wallet.Fast.Sign.signBody sk.toNat pk m nonce.toNat := by
  unfold ctSignBody Wallet.Fast.Sign.signBody
  rw [isZ4_eq, ctMulG_eq]
  simp only [isZ4_eq, ModN.ctS_eq nonce sk _ hn hsk, decide_eq_true_eq]

theorem ctSkOf_info (skW : List UInt64) (hlen : skW.length = 8) (hok : (ModN.ctSkOf skW).2 = 1) :
    (∀ x ∈ skW, x.toNat < 2 ^ 32) ∧ (ModN.ctSkOf skW).1.toNat < Cheetah.Curve.n ∧
      skOf (skW.map UInt64.toNat) = some (ModN.ctSkOf skW).1.toNat := by
  have hs : skOf (skW.map UInt64.toNat) = some (ModN.ctSkOf skW).1.toNat := by
    rw [ModN.ctSkOf_eq skW hlen, if_pos hok]
  obtain ⟨h1, h2⟩ := skOf_some _ _ hs
  refine ⟨fun x hx => h1 _ (List.mem_map_of_mem hx), h2, hs⟩

theorem ctSign_eq (skW : List UInt64) (m : List Nat) (hlen : skW.length = 8) :
    ctSign skW m = Wallet.Fast.Sign.sign (skW.map UInt64.toNat) m := by
  unfold ctSign Wallet.Fast.Sign.sign
  rw [if_neg (by simp [hlen])]
  by_cases hok : (ModN.ctSkOf skW).2 = 1
  · obtain ⟨hall, hlt, hs⟩ := ctSkOf_info skW hlen hok
    rw [if_neg (by simp [hok]), hs]
    dsimp only
    rw [ctSignBody_eq _ _ _ _ (trunc_lt _) hlt, ctMulG_eq, ModN.ctTrunc_eq]
    rw [hash_ctW _ _ (preW_map _ _ _ hall)]
  · have := ModN.ctSkOf_eq skW hlen
    rw [if_neg hok] at this
    rw [if_pos (by simpa using hok), this]

theorem ctSignV2_eq (skW : List UInt64) (m : List Nat) (hlen : skW.length = 8) :
    ctSignV2 skW m = Wallet.Fast.Sign.signV2 (skW.map UInt64.toNat) m := by
  unfold ctSignV2 Wallet.Fast.Sign.signV2
  rw [if_neg (by simp [hlen])]
  by_cases hok : (ModN.ctSkOf skW).2 = 1
  · obtain ⟨hall, hlt, hs⟩ := ctSkOf_info skW hlen hok
    rw [if_neg (by simp [hok]), hs]
    dsimp only
    rw [ctSignBody_eq _ _ _ _ (nonceV2_lt _ _) hlt, ctMulG_eq, ModN.ctNonceV2_eq]
    unfold Wallet.Fast.Sign.nonceV2
    have e : ∀ t : UInt64, ∀ pk : Cheetah.Pt, ((t :: preW pk m skW)).map UInt64.toNat =
        (t.toNat :: (xy pk ++ m ++ skW.map UInt64.toNat)).map (· % Cheetah.p) → True := fun _ _ _ => trivial
    have h1 := hash_ctW (Cheetah.SchnorrV2.v2Input Cheetah.SchnorrV2.tag0 (Wallet.Fast.Sign.mulG (ModN.ctSkOf skW).1.toNat) m
      (skW.map UInt64.toNat)) ((1 : UInt64) :: preW (Wallet.Fast.Sign.mulG (ModN.ctSkOf skW).1.toNat) m skW) (by
        have := preW_map (Wallet.Fast.Sign.mulG (ModN.ctSkOf skW).1.toNat) m skW hall
        simp only [List.map_cons, Cheetah.SchnorrV2.v2Input, Cheetah.SchnorrV2.pre, Cheetah.SchnorrV2.tag0, this]
        have : (1 : UInt64).toNat = 1 := rfl
        rw [this]
        congr 1)
    have h2 := hash_ctW (Cheetah.SchnorrV2.v2Input Cheetah.SchnorrV2.tag1 (Wallet.Fast.Sign.mulG (ModN.ctSkOf skW).1.toNat) m
      (skW.map UInt64.toNat)) ((2 : UInt64) :: preW (Wallet.Fast.Sign.mulG (ModN.ctSkOf skW).1.toNat) m skW) (by
        have := preW_map (Wallet.Fast.Sign.mulG (ModN.ctSkOf skW).1.toNat) m skW hall
        simp only [List.map_cons, Cheetah.SchnorrV2.v2Input, Cheetah.SchnorrV2.pre, Cheetah.SchnorrV2.tag1, this]
        have : (2 : UInt64).toNat = 2 := rfl
        rw [this]
        congr 1)
    rw [h1, h2]
  · have := ModN.ctSkOf_eq skW hlen
    rw [if_neg hok] at this
    rw [if_pos (by simpa using hok), this]

theorem ctSign_eq_spec (skW : List UInt64) (m : List Nat) (hlen : skW.length = 8) :
    ctSign skW m = Cheetah.Schnorr.sign (skW.map UInt64.toNat) m := by
  rw [ctSign_eq skW m hlen, Wallet.Fast.SignP.sign_eq]

theorem ctSignV2_eq_spec (skW : List UInt64) (m : List Nat) (hlen : skW.length = 8) :
    ctSignV2 skW m = Cheetah.SchnorrV2.signV2 (skW.map UInt64.toNat) m := by
  rw [ctSignV2_eq skW m hlen, Wallet.Fast.SignP.signV2_eq]

end Sign
end Wallet.CT
