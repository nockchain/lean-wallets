import Wallet.Tx.Exec.Witness

set_option autoImplicit false

/-! # The byte-level entry point (executable part, Mathlib-free)

Wire format of one request: `0x02` followed by the jam bytes of the noun `[raw-tx notes height]`; total length
at most `1 + 2^22`.  `parseTx` is total and rejects: wrong prefix, length over the cap, cue failure,
a NON-canonical jam (`jamBytes (cueBytes b) ≠ b`), and any decoder failure (`decodeNoun`, the body of
`Wallet.Tx.Witness.decodeCase` after the cue).  Theorems: `Wallet/Tx/Bytes.lean`. -/

namespace Wallet.Tx.Bytes
open NockchainTx Wallet.Tx

inductive RejectReason where
  | badPrefix | tooLong | cue | nonCanonical | decode
  deriving DecidableEq, Repr

def RejectReason.stage : RejectReason → String
  | .badPrefix => "prefix"
  | .tooLong => "length"
  | .cue => "cue"
  | .nonCanonical => "noncanonical"
  | .decode => "decode"

/-- Length cap of a request (prefix included). -/
def maxLen : Nat := 1 + 2 ^ 22

/-- Prefix, cap, cue, canonicity; returns the cued noun. -/
def parseNoun (l : List UInt8) : Except RejectReason Nock.Noun :=
  match l with
  | [] => .error .badPrefix
  | a :: rest =>
    if a = 2 then
      if l.length ≤ maxLen then
        match Nock.Jam.cueBytes (rest.map UInt8.toNat) with
        | .error _ => .error .cue
        | .ok n => if Nock.Jam.jamBytes n = rest.map UInt8.toNat then .ok n else .error .nonCanonical
      else .error .tooLong
    else .error .badPrefix

/-- The decoder of `Wallet.Tx.Witness.decodeCase`, after the cue. -/
def decodeNoun : Nock.Noun → Option (TxCtx × V1.RawTx)
  | .cell raw (.cell notes (.atom height)) => do
      let r ← Canonical.V1.rawTx? raw
      let ns ← Wallet.Tx.Witness.noteList? notes
      let tx ← Canonical.V1.rawTxToSemantic? r
      pure (ed1Ctx height ns, tx)
  | _ => none

/-- Parse, keeping the cued noun (the noun determines the bytes; see `parseTxN_inj`). -/
def parseTxN (b : ByteArray) : Except RejectReason (Nock.Noun × TxCtx × V1.RawTx) :=
  match parseNoun b.data.toList with
  | .error e => .error e
  | .ok n =>
    match decodeNoun n with
    | none => .error .decode
    | some x => .ok (n, x)

def parseTx (b : ByteArray) : Except RejectReason (TxCtx × V1.RawTx) :=
  match parseTxN b with
  | .error e => .error e
  | .ok (_, x) => .ok x

def verifyTxBytes (b : ByteArray) : Except RejectReason Bool :=
  match parseTx b with
  | .error e => .error e
  | .ok (c, tx) => .ok (Wallet.Tx.verifyTx c tx)

end Wallet.Tx.Bytes
