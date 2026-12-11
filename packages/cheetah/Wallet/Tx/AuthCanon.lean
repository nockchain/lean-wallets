import Wallet.Tx.AuthEncode
import Wallet.SigHash.Sign

/-! # Canonical message domain for the transport

The executable scheme `cheetahStdRO` has message type `List ℕ`, but the model scheme `deployedDet`
has message type `Msg (Fin p) = Fin 5 → Fin p`.  The transport's message map `msgOf : List ℕ →
Msg (Fin p)` cannot be globally injective (cardinality), so freshness transports only on the
**canonical domain** `Canon` — length-5 lists with every limb `< p`.  This is exactly the shape of a
Tip5 `Digest5`, and every tx-auth sig-hash message is a `Digest5` (`canon_of_digest5`,
`Wallet.SigHash.signSpend_signs_shown`), so the canonicity domain condition is automatic there.
-/

set_option autoImplicit false

open Wallet.Cheetah Wallet.Cheetah.Schnorr

namespace Wallet.Tx.Auth

/-- The canonical message domain: a 5-limb list whose limbs are all base-field elements (`< p`). -/
def Canon (l : List Nat) : Prop := l.length = 5 ∧ ∀ x ∈ l, x < p

/-- Every `Digest5` message (e.g. a Tip5 sig-hash) is canonical. -/
theorem canon_of_digest5 (d : Digest5) : Canon d.limbs := ⟨d.len, d.based⟩

/-- **Tx-canonical:** the message a tx-auth signature commits to is a canonical `Digest5`.  For a
spend whose shown digest is `d` (based), the signed message `(toDigest5 d hb).limbs` is `Canon`. -/
theorem canon_toDigest5 (d : NockchainTx.V1.Digest)
    (hb : d.based NockchainTx.Tip5.prime = true) :
    Canon (Wallet.SigHash.toDigest5 d hb).limbs :=
  canon_of_digest5 _

/-- The canonical reading of a limb list as a 5-limb `Fin p` message (limb `i` mod `p`). -/
def msgOf (l : List Nat) : Wallet.Refine.KeyPrefixGame.Msg (Fin p) :=
  fun i => ⟨(l.getD i.val 0) % p, Nat.mod_lt _ (Wallet.Tx.Auth.p_pos)⟩

/-- On the canonical domain, `msgOf` is injective: a length-5 list with limbs `< p` is recovered
from its `Fin p` reading. -/
theorem msgOf_inj_on_canon {l l' : List Nat} (hl : Canon l) (hl' : Canon l')
    (h : msgOf l = msgOf l') : l = l' := by
  obtain ⟨hlen, hlt⟩ := hl
  obtain ⟨hlen', hlt'⟩ := hl'
  apply List.ext_getElem (by omega)
  intro i h1 h2
  have hi : i < 5 := by omega
  have key := congrFun h ⟨i, hi⟩
  simp only [msgOf, Fin.mk.injEq] at key
  have e1 : l.getD i 0 = l[i] := List.getD_eq_getElem l 0 (by omega)
  have e2 : l'.getD i 0 = l'[i] := List.getD_eq_getElem l' 0 (by omega)
  rw [e1, e2, Nat.mod_eq_of_lt (hlt _ (List.getElem_mem (by omega))),
    Nat.mod_eq_of_lt (hlt' _ (List.getElem_mem (by omega)))] at key
  exact key

/-- Non-vacuity of the canonical domain: the all-zero 5-limb message is canonical. -/
theorem canon_replicate : Canon (List.replicate 5 0) :=
  ⟨by simp, by intro x hx; simp only [List.mem_replicate] at hx; rw [hx.2]; exact p_pos⟩

end Wallet.Tx.Auth
