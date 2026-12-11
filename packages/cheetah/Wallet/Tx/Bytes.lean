import Wallet.Tx.Exec.Bytes
import Wallet.Tx.VerifyTx
import Nock.JamRoundtrip

set_option autoImplicit false

/-! # Theorems about the byte-level entry point (`Wallet/Tx/Exec/Bytes.lean`)

`parseTx` is injective up to the cued noun: two accepted byte strings with the same cued noun are equal
(`parseNoun_inj`, `parseTxN_inj`).  `parseTx_inj` in the literal form `parseTx b = parseTx b'` is NOT claimed:
the decoder `decodeNoun` is a projection (`rawTxToSemantic?`) and `ed1Ctx`, whose injectivity is not proved here;
see `parseTx_inj` below for the form that is. -/

namespace Wallet.Tx.Bytes
open NockchainTx Wallet.Tx

theorem parseNoun_ok {l : List UInt8} {n : Nock.Noun} (h : parseNoun l = .ok n) :
    ∃ rest, l = 2 :: rest ∧ Nock.Jam.jamBytes n = rest.map UInt8.toNat := by
  rcases l with _ | ⟨a, rest⟩
  · simp [parseNoun] at h
  · refine ⟨rest, ?_, ?_⟩
    · by_cases ha : a = 2
      · simp [ha]
      · simp [parseNoun, ha] at h
    · by_cases ha : a = 2
      · subst ha
        by_cases hl : (2 :: rest).length ≤ maxLen
        · rw [parseNoun, if_pos rfl, if_pos hl] at h
          cases hc : Nock.Jam.cueBytes (rest.map UInt8.toNat) with
          | error e => simp [hc] at h
          | ok m =>
            simp only [hc] at h
            by_cases hj : Nock.Jam.jamBytes m = rest.map UInt8.toNat
            · simp only [hj, ite_true] at h
              cases h; exact hj
            · simp [hj] at h
        · rw [parseNoun, if_pos rfl, if_neg hl] at h; cases h
      · simp [parseNoun, ha] at h

theorem parseNoun_inj {l₁ l₂ : List UInt8} {n : Nock.Noun} (h1 : parseNoun l₁ = .ok n)
    (h2 : parseNoun l₂ = .ok n) : l₁ = l₂ := by
  obtain ⟨r1, rfl, e1⟩ := parseNoun_ok h1
  obtain ⟨r2, rfl, e2⟩ := parseNoun_ok h2
  have : r1.map UInt8.toNat = r2.map UInt8.toNat := e1.symm.trans e2
  have hinj : Function.Injective UInt8.toNat := fun a b h => UInt8.toNat_inj.1 h
  rw [List.map_injective_iff.2 hinj this]

theorem parseTxN_noun {b : ByteArray} {n : Nock.Noun} {x : TxCtx × V1.RawTx}
    (h : parseTxN b = .ok (n, x)) : parseNoun b.data.toList = .ok n ∧ decodeNoun n = some x := by
  unfold parseTxN at h
  cases hp : parseNoun b.data.toList with
  | error e => simp [hp] at h
  | ok m =>
    cases hd : decodeNoun m with
    | none => simp [hp, hd] at h
    | some y => simp only [hp, hd] at h; cases h; exact ⟨rfl, hd⟩

/-- Canonicity: each accepted request has exactly one byte form, given its cued noun. -/
theorem parseTxN_inj {b b' : ByteArray} {y : Nock.Noun × TxCtx × V1.RawTx}
    (h1 : parseTxN b = .ok y) (h2 : parseTxN b' = .ok y) : b = b' := by
  obtain ⟨n, x⟩ := y
  have := parseNoun_inj (parseTxN_noun h1).1 (parseTxN_noun h2).1
  exact ByteArray.ext (Array.toList_inj.1 this)

theorem parseTx_parseTxN {b : ByteArray} {x : TxCtx × V1.RawTx} (h : parseTx b = .ok x) :
    ∃ n, parseTxN b = .ok (n, x) := by
  unfold parseTx at h
  cases hp : parseTxN b with
  | error e => simp [hp] at h
  | ok y => obtain ⟨n, x'⟩ := y; simp only [hp] at h; cases h; exact ⟨n, rfl⟩

/-- Injectivity of the parser, in the form that holds: if both parses agree on the decoded `(ctx, tx)` AND on the
cued noun (equivalently: both decode the same noun), the bytes agree. -/
theorem parseTx_inj {b b' : ByteArray} {n : Nock.Noun} {x : TxCtx × V1.RawTx}
    (h1 : parseTxN b = .ok (n, x)) (h2 : parseTxN b' = .ok (n, x)) : b = b' :=
  parseTxN_inj h1 h2

/-- An accepted request is the `0x02` prefix followed by the canonical jam of its noun. -/
theorem parseTx_jam {b : ByteArray} {n : Nock.Noun} {x : TxCtx × V1.RawTx} (h : parseTxN b = .ok (n, x)) :
    b.data.toList = 2 :: (Nock.Jam.jamBytes n).map UInt8.ofNat := by
  obtain ⟨rest, e, hj⟩ := parseNoun_ok (parseTxN_noun h).1
  rw [e, hj, List.map_map]
  congr 1
  conv_lhs => rw [← List.map_id rest]
  apply List.map_congr_left
  intro a _
  simp

/-- The executable decoder run by the binary agrees with `decodeCase` on the jam bytes. -/
theorem decodeCase_parse {b : ByteArray} {n : Nock.Noun} {x : TxCtx × V1.RawTx}
    (h : parseTxN b = .ok (n, x)) :
    Wallet.Tx.Witness.decodeCase (Nock.Jam.jamBytes n) = some x := by
  have hd := (parseTxN_noun h).2
  have : Wallet.Tx.Witness.decodeCase (Nock.Jam.jamBytes n) = decodeNoun n := by
    unfold Wallet.Tx.Witness.decodeCase
    rw [Nock.Jam.cueBytes_jamBytes]
    cases n with
    | atom a => rfl
    | cell a b =>
      cases b with
      | atom _ => rfl
      | cell c d => cases d <;> rfl
  rw [this, hd]

theorem verifyTxBytes_spec {b : ByteArray} (h : verifyTxBytes b = .ok true) :
    ∃ c tx, parseTx b = .ok (c, tx) ∧ verifyTx c tx = true := by
  unfold verifyTxBytes at h
  cases hp : parseTx b with
  | error e => simp [hp] at h
  | ok x => obtain ⟨c, tx⟩ := x; exact ⟨c, tx, rfl, by simpa [hp] using h⟩

theorem verifyTxBytes_sound {b : ByteArray} (h : verifyTxBytes b = .ok true) :
    ∃ c tx, parseTx b = .ok (c, tx) ∧
      ∃ hv : verifyTx c tx = true,
        type_of% (verifyTx_valid hv) ∧ type_of% (verifyTx_pk_valid hv) ∧
        type_of% (verifyTx_sigs hv) ∧ type_of% (verifyTx_conserves hv) := by
  obtain ⟨c, tx, hp, hv⟩ := verifyTxBytes_spec h
  exact ⟨c, tx, hp, hv, verifyTx_valid hv, verifyTx_pk_valid hv, verifyTx_sigs hv, verifyTx_conserves hv⟩

end Wallet.Tx.Bytes
