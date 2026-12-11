import Wallet.Bytes.ExecFast

/-! `wallet-verify <file>`: read one 201-byte request (format: see Wallet/Bytes/Verify.lean), print ACCEPT/REJECT/error,
exit 0 iff ACCEPT.  This is the only IO code; the verdict is `Wallet.Bytes.verifyBytesFast` (fast layer; equal to `Wallet.Bytes.verifyBytes` on all inputs by
`Wallet.Fast.SwitchProofs.verifyBytesFast_eq`). -/

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let bytes ← IO.FS.readBinFile path
    match Wallet.Bytes.verifyBytesFast bytes with
    | .ok true => IO.println "ACCEPT"; return 0
    | .ok false => IO.println "REJECT"; return 1
    | .error e => IO.println s!"error: {e}"; return 2
  | _ => IO.eprintln "usage: wallet-verify <request-file>"; return 3
