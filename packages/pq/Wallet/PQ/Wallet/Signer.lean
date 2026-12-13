/-
  Wallet.PQ.Wallet.Signer — LMS signer core of the PQ wallet.
  SHA-256 H5/W4 and H10/W4 only (Tip5 out of scope).  Deterministic randomiser C_q = prfC (PrfC.lean).
  `SignReq` has no Option leaf: the getD-0 case of the OR-lock bridge cannot be constructed.
  The per-input message is `encode40(sig-hash) ‖ "nockchain-pqk-v1"` (56 bytes).
  The wire encoders are RFC 8554 §4.5/§5.3/§5.4 (copied from Kat/BipS2.lean, which is a test module).
-/
import Wallet.PQ.Sec.PrfC
import Wallet.PQ.Wallet.Kdf
import Wallet.PQ.Hash.Sha256
import Wallet.PQ.Hash.Tip5
set_option autoImplicit false

namespace Wallet.PQ.Signer
open Wallet.PQ Wallet.PQ.Kdf

/-- Digest from a list, total: the zero digest when the length is wrong (never reached on KDF output of 64 bytes). -/
def digOf (n : ℕ) (l : List UInt8) : Dig n := if h : l.length = n then ⟨l, h⟩ else Dig.zero n

theorem digOf_toList (n : ℕ) (l : List UInt8) (h : l.length = n) : (digOf n l).toList = l := by
  simp [digOf, h]

/-- An LMS key of the wallet: identifier, seed, parameter set. -/
structure LmsKey where
  I : Ident
  SEED : Dig 32
  P : LmsParams 32

/-- Key from the KDF output: `SEED = out[0..32)`, `I = out[32..48)`. -/
def lmsKeyOf (tag seed : List UInt8) (acct idx : ℕ) (tc8 : List UInt8) (P : LmsParams 32) : LmsKey :=
  let out := kdfOut tag seed acct idx tc8
  { I := digOf 16 (lmsI out)
    SEED := digOf 32 (lmsSeed out)
    P := P }

theorem lmsKeyOf_seed (tag seed : List UInt8) (acct idx : ℕ) (tc8 : List UInt8) (P : LmsParams 32)
    (h : (kdfOut tag seed acct idx tc8).length ≥ 48) :
    (lmsKeyOf tag seed acct idx tc8 P).SEED.toList = lmsSeed (kdfOut tag seed acct idx tc8) ∧
    (lmsKeyOf tag seed acct idx tc8 P).I.toList = lmsI (kdfOut tag seed acct idx tc8) := by
  unfold lmsKeyOf
  dsimp only
  generalize kdfOut tag seed acct idx tc8 = out at h ⊢
  exact ⟨digOf_toList 32 _ (lmsSeed_length _ (by omega)), digOf_toList 16 _ (lmsI_length _ h)⟩

/-- The LMS public key of a wallet key. -/
def lmsPubOf (key : LmsKey) : LmsPub 32 := key.P.pub sha256Hash key.I key.SEED

/-- The secret record used for signing at leaf `q` (the stored `C` is unused: signing takes `C` explicitly). -/
def lmsSecOf (key : LmsKey) (q : ℕ) : LmsSec 32 := ⟨key.I, key.SEED, q, Dig.zero 32⟩

/-- A signing request.  The leaf is a number the wallet takes from its journal; there is no `Option`. -/
inductive SignReq where
  | lms (q : ℕ) (msg : List UInt8)
  | slh (msg : List UInt8)

/-- Deterministic-C signing: `C_q = prfC I SEED q`, the same `(key, q, msg)` always gives the same signature. -/
def lmsSignDet (key : LmsKey) (q : ℕ) (msg : List UInt8) : LmsSig 32 :=
  key.P.signAt sha256Hash (lmsSecOf key q) q (sha256Hash.prfC key.I key.SEED q) msg

/-- `lmsSignDet` is the `sign` of the deterministic scheme `lmsAlgDet`. -/
theorem lmsSignDet_eq_alg (key : LmsKey) (q : ℕ) (hq : q < 2 ^ key.P.h) (msg : List UInt8) :
    (lmsAlgDet sha256Hash key.P).sign (lmsPubOf key) (lmsSecOf key q) (⟨q, hq⟩, msg) =
      pure (lmsSignDet key q msg) := by
  rw [lmsAlgDet_sign_eq]
  rfl

/-- Self-verify: the deployed verifier accepts and the signature is at the reserved leaf. -/
def selfVerify (key : LmsKey) (q : ℕ) (msg : List UInt8) (σ : LmsSig 32) : Bool :=
  key.P.verify sha256Hash (lmsPubOf key) msg σ && σ.q == q

theorem lmsSignDet_q (key : LmsKey) (q : ℕ) (msg : List UInt8) : (lmsSignDet key q msg).q = q := rfl

theorem selfVerify_signDet (key : LmsKey) (q : ℕ) (hq : q < 2 ^ key.P.h) (msg : List UInt8) :
    selfVerify key q msg (lmsSignDet key q msg) = true := by
  unfold selfVerify
  have hv : key.P.verify sha256Hash (lmsPubOf key) msg (lmsSignDet key q msg) = true :=
    key.P.verify_signAt sha256Hash key.I key.SEED (lmsSecOf key q) rfl rfl q hq _ msg
  rw [hv, lmsSignDet_q]
  simp

/-! ### The per-input message -/

/-- `"nockchain-pqk-v1"`, 16 ASCII bytes. -/
def tagBytes : List UInt8 :=
  [0x6e, 0x6f, 0x63, 0x6b, 0x63, 0x68, 0x61, 0x69, 0x6e, 0x2d, 0x70, 0x71, 0x6b, 0x2d, 0x76, 0x31]

/-- `"nockchain-pqk-t1"`, 16 ASCII bytes (tx-wide deduplicated `%tx` domain tag). -/
def txTagBytes : List UInt8 :=
  [0x6e, 0x6f, 0x63, 0x6b, 0x63, 0x68, 0x61, 0x69, 0x6e, 0x2d, 0x70, 0x71, 0x6b, 0x2d, 0x74, 0x31]

/-- `encode40([d0..d4]) = be8 d0 ‖ … ‖ be8 d4`: Lean's `digestBytes` -/
def encode40 (limbs : List ℕ) : List UInt8 := Tip5Pack.digestBytes limbs

/-- `msg = encode40(sig-hash) ‖ TAG`; `sighash` is the five limbs `d0..d4` of the Tip5 `sig-hash`. -/
def pqkMsg (sighash : List ℕ) : List UInt8 := encode40 sighash ++ tagBytes

/-- `txMsg = encode40(tx-sighash) ‖ TX_TAG`; `txSighash` is the five limbs `d0..d4` of `pqk-tx-sighash`. -/
def pqkTxMsg (txSighash : List ℕ) : List UInt8 := encode40 txSighash ++ txTagBytes

theorem tagBytes_length : tagBytes.length = 16 := rfl

theorem txTagBytes_length : txTagBytes.length = 16 := rfl

theorem pqkMsg_length (sighash : List ℕ) (h : sighash.length = 5) : (pqkMsg sighash).length = 56 := by
  simp [pqkMsg, encode40, digestBytes_length, h, tagBytes_length]

theorem pqkTxMsg_length (txSighash : List ℕ) (h : txSighash.length = 5) : (pqkTxMsg txSighash).length = 56 := by
  simp [pqkTxMsg, encode40, digestBytes_length, h, txTagBytes_length]

/-- Per-input (`"nockchain-pqk-v1"`) and tx-wide (`"nockchain-pqk-t1"`) signing messages are strictly disjoint. -/
theorem pqkMsg_ne_pqkTxMsg (a b : List ℕ) (ha : a.length = 5) (hb : b.length = 5) :
    pqkMsg a ≠ pqkTxMsg b := by
  intro h
  have hea : (encode40 a).length = 40 := by simp [encode40, digestBytes_length, ha]
  have heb : (encode40 b).length = 40 := by simp [encode40, digestBytes_length, hb]
  have hdrop := congrArg (List.drop 40) h
  rw [pqkMsg, pqkTxMsg, List.drop_left' hea, List.drop_left' heb] at hdrop
  exact absurd hdrop (by decide)

/-! ### RFC 8554 wire encoders -/

/-- RFC 8554 §5.3 LMS public key: `u32str(lms_type) ‖ u32str(ots_type) ‖ I ‖ T[1]`. -/
def encodeLmsPub (pk : LmsPub 32) : List UInt8 :=
  u32str pk.lmsType ++ u32str pk.otsType ++ pk.I.toList ++ pk.T1.toList

/-- RFC 8554 §4.5 LM-OTS signature: `u32str(type) ‖ C ‖ y[0] ‖ … ‖ y[p-1]`. -/
def encodeOtsSig (σ : OtsSig 32) : List UInt8 :=
  u32str σ.typecode ++ σ.C.toList ++ σ.y.flatMap (fun d => d.toList)

/-- RFC 8554 §5.4 LMS signature: `u32str(q) ‖ ots_sig ‖ u32str(lms_type) ‖ path[0] ‖ … ‖ path[h-1]`. -/
def encodeLmsSig (σ : LmsSig 32) : List UInt8 :=
  u32str σ.q ++ encodeOtsSig σ.ots ++ u32str σ.lmsType ++ σ.path.flatMap (fun d => d.toList)

end Wallet.PQ.Signer
