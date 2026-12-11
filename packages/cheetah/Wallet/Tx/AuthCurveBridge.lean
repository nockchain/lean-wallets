import Wallet.Tx.AuthEncode
import Wallet.Tx.AuthCanon
import Wallet.Tx.AuthTransport
import Wallet.Bridge.Verify
import Wallet.Followup2.SignTie2

/-! # Point-limb bridge for the transport (shared by the sign-equality and verify bridge)

`reindexIn` is the per-limb mod-`p` reduction that `H_RO` performs on its input before querying the
shared random oracle `List (Fin p) →ₒ Dig`.  `reindexIn_xy` is the point-limb bridge the executable↔
model transport rests on: for a valid finite executable point `P`, reducing its coordinate limbs
`xy P` mod `p` gives exactly the Mathlib point's limbs `pointLimbs (toPoint P)`.  Hence both schemes'
hash inputs (`xy R ++ xy pk ++ m` for the executable signer, `ptLimbs R ++ ptLimbs pk ++ m` for the
model signer) land on the **same** random-oracle cache entry — the structural fact behind both the
sign-direction agreement (A1) and the verify-direction soundness bridge.

`H_RO_query` exposes `H_RO`'s single oracle query through `reindexIn`, so transport reasoning can
rewrite `H_RO l` to a query at `reindexIn l`.
-/

set_option autoImplicit false

open OracleComp OracleSpec
open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Bridge Wallet.Instance

namespace Wallet.Tx.Auth

variable [SampleableType Wallet.Refine.Dig]

/-- The per-limb mod-`p` reduction `H_RO` applies to its input (`= Tip5`'s real field-level input
reading). -/
def reindexIn (l : List Nat) : List (Fin p) := l.map fun x => ⟨x % p, Nat.mod_lt _ p_pos⟩

/-- `H_RO`'s single oracle query, exposed through `reindexIn`: reduce each input limb mod `p`, query
the shared random oracle, and read the digest back as five naturals. -/
theorem H_RO_query (l : List Nat) :
    H_RO l = (do
      let d ← (query (spec := unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)) (.inr (reindexIn l)) :
        OracleComp _ Wallet.Refine.Dig)
      pure (List.ofFn fun i => (d i).val)) := rfl

/-- **Point-limb bridge.**  For a valid finite executable point `P`, reducing its coordinate limbs
mod `p` gives exactly the Mathlib point's limbs; so the executable hash input `xy P` and the model
hash input `pointLimbs (toPoint P)` are the same random-oracle input. -/
theorem reindexIn_xy {P : Pt} (hP : Wallet.Bridge.Valid P) (hinf : P.inf = false) :
    reindexIn (Wallet.Cheetah.Schnorr.xy P) = Wallet.Instance.pointLimbs (toPoint P) := by
  rw [reindexIn, xy_eq_pointLimbs hP hinf, List.map_map]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, Function.comp_apply]
    apply Fin.ext
    simp only
    exact Nat.mod_eq_of_lt (Fin.is_lt _)

/-- `reindexIn` is the identity on a `Fin p`-limb list read back as naturals. -/
theorem reindexIn_map_val (l : List (Fin p)) : reindexIn (l.map Fin.val) = l := by
  rw [reindexIn, List.map_map]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, Function.comp_apply]
    apply Fin.ext
    simp only
    exact Nat.mod_eq_of_lt (Fin.is_lt _)

/-- **Nonce-input bridge.**  For `k ≠ 0`, the executable deterministic-nonce RO input
`xy pk ++ m ++ skBelts` reduces per-limb mod `p` to exactly the model `nonceLimbs` input
`pointLimbs (toPoint pk) ++ m ++ deployedSkLimbs k` — so the nonce digest of the executable signer
and of `deployedDet` is read off the same random-oracle cell. -/
theorem reindexIn_nonceInput (k : ZMod Wallet.Cheetah.Curve.n) (hk : k ≠ 0) (m : Fin 5 → Fin p) :
    reindexIn (Wallet.Cheetah.Schnorr.xy (chScal k.val gen) ++ (List.ofFn m).map Fin.val ++
        (Wallet.Followup2.SecKey.ofScalar k).limbs) =
      Wallet.Refine.Nonce.nonceLimbs (fun P : Pt => Wallet.Instance.pointLimbs (toPoint P))
        (chScal k.val gen) m (Wallet.Followup.deployedSkLimbs k) := by
  rw [Wallet.Followup2.nonce_preimage_tie_bridge' k hk m, reindexIn_map_val]

omit [SampleableType Wallet.Refine.Dig] in
/-- **Nonce-point tie.**  The executable nonce point `chScal (truncGOrder (reindexOut d)) gen` maps
to the model nonce point `encode d • g`; so after the nonce digest both signers use the same point. -/
theorem toPoint_chScal_encode (d : Wallet.Refine.Dig) :
    toPoint (chScal (Wallet.Cheetah.Schnorr.truncGOrder (List.ofFn fun i => (d i).val)) gen) =
      ((Wallet.Refine.encode d • Wallet.Instance.g : Wallet.Instance.G) :
        NockchainTx.Cheetah.CheetahCurveAffine.Point) := by
  rw [toPoint_chScal_gen]
  rfl

/-- On a canonical (length-5, limbs `< p`) message, `reindexIn` is exactly the `Fin p`-limb reading
`msgOf` — so the message part of both signers' hash inputs coincides. -/
theorem reindexIn_canon {msg : List Nat} (h : Canon msg) :
    reindexIn msg = List.ofFn (msgOf msg) := by
  obtain ⟨hlen, hlt⟩ := h
  apply List.ext_getElem
  · simp [reindexIn, hlen]
  · intro i h1 h2
    have hi : i < 5 := by simp only [reindexIn, List.length_map, hlen] at h1; exact h1
    simp only [reindexIn, List.getElem_map, List.getElem_ofFn, msgOf, Fin.mk.injEq]
    rw [List.getD_eq_getElem msg 0 (by omega)]

end Wallet.Tx.Auth
