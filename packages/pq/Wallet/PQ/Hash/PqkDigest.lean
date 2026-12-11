/-
  Wallet.PQ.Hash.PqkDigest — the `%pqk` lock digests as compositions of
  the existing Tip5 defs (`Hashable.hash`, `hashNoun`, `Tip5Pack.pack7`, `Tip5Pack.digestBytes`). No Tip5 arithmetic here,
  no Tip5Canon (its Fintype init must stay out of compiled exes).
  Modelled against the proposed Nockchain `%pqk` reference specification (`pq-bytes`, `H(pk)`,
  `%pqk` primitive one-node `z-set`, and `Lock::V2` root).
-/
import Wallet.PQ.Hash.Tip5
set_option autoImplicit false

namespace Wallet.PQ.PqkDigest
open NockchainTx NockchainTx.Tip5 NockchainTx.V1

def tagLmsSha : Nat := 0x6168732d736d6c    -- %lms-sha, LSB-first cord
def tagSlhSha : Nat := 0x6168732d686c73    -- %slh-sha
def tagPqk    : Nat := 0x6b7170            -- %pqk = 7041392

/-- Hoon list noun of belts: [b0 [b1 … 0]]. -/
def hoonList : List Nat → Nock.Noun
  | [] => .atom 0
  | b :: bs => .cell (.atom b) (hoonList bs)

/-- pq-bytes as a hashable: [leaf+len leaf+dat], dat = the belt list. -/
def pqBytesH (b : List UInt8) : Hashable :=
  .pair (.leaf (.atom b.length)) (.leaf (hoonList (Tip5Pack.pack7 b)))

/-- H(pk) = hash [leaf+tag pq-bytes]. -/
def hPk (tag : Nat) (b : List UInt8) : Digest := (Hashable.pair (.leaf (.atom tag)) (pqBytesH b)).hash

/-- ~[[%pqk 1 (z-silt ~[h])]]: one primitive; one-node z-set = tuple [digest, ~, ~]. -/
def spendPqk1H (h : Digest) : Hashable :=
  .pair (.pair (.leaf (.atom tagPqk)) (.pair (.leaf (.atom 1))
          (Hashable.tuple [.digest h, .leaf (.atom 0), .leaf (.atom 0)]))) (.leaf (.atom 0))

/-- Lock::V2 root, LMS in p. -/
def lockRootV2 (hL hS : Digest) : Digest :=
  (Hashable.pair (.leaf (.atom 2)) (.pair (spendPqk1H hL) (spendPqk1H hS))).hash

/-- first:nname = hash [leaf+0 hash+root]. Same body as `Tip5Tx.nameFirstDigest` (Tip5TxDefs.lean:62-63), which is not imported by this module. -/
def firstNameOf (root : Digest) : Digest := (Hashable.pair (.leaf (.atom 0)) (.digest root)).hash

/-- Digest to 40 bytes: 5 × be8, limb0 first. -/
def dBytes (d : Digest) : List UInt8 := Tip5Pack.digestBytes d.limbs

end Wallet.PQ.PqkDigest
