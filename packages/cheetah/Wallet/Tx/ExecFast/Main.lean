import Wallet.Tx.ExecFast.Verify

/-! `wallet-verify-tx` with the fast Tip5 in the transaction hashing: same CLI contract as the plain byte-level verifier.  The verdict
is `Wallet.Tx.Bytes.verifyTxBytesFast2`, equal to `verifyTxBytesFast` (hence to `verifyTxBytes`) on all inputs by
`Wallet.Tx.ExecFast.Proofs.verifyTxBytesFast2_eq` / `verifyTxBytesFast2_eq_verifyTxBytes`.  -/

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let bytes ← IO.FS.readBinFile path
    match Wallet.Tx.Bytes.verifyTxBytesFast2 bytes with
    | .ok true => IO.println "ACCEPT"; return 0
    | .ok false => IO.println "REJECT verify"; return 1
    | .error e => IO.println s!"REJECT {e.stage}"; return 2
  | _ => IO.eprintln "usage: wallet-verify-tx <request-file>"; return 3
