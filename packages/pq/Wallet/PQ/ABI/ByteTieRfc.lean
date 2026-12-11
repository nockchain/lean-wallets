/-
  Wallet.PQ.ABI.ByteTieRfc — composes `verifyBytes_iff` (byte-tie) with `lmsSha256M32OfTypecodes_rfc` so the
  parameter set `P` of an accepted byte triple is literally `sha256P hh lw` with `hh ∈ {5,10,15,20,25}`,
  `lw ∈ {1,2,4,8}`; `rfc_euf_cma_det_sha256 hh _ lw _` then applies to it.
-/
import Wallet.PQ.ABI.ByteTie
import Wallet.PQ.Sec.RfcEuf

namespace Wallet.PQ.ABI
open Wallet.PQ

/-- Composes `verifyBytes_iff` + `lmsSha256M32OfTypecodes_rfc` + `sha256P` (an abbrev): an accepted byte triple
decodes to `(pub, σ)` under `P = sha256P hh lw` with RFC 8554 `hh`, `lw`, so `rfc_euf_cma_det_sha256 hh _ lw _`
applies to the `P` it yields. -/
theorem verifyBytes_iff_sha256P (pk sig msg : List UInt8) :
    verifyBytes pk sig msg = true ↔
      ∃ hh lw : ℕ, (hh = 5 ∨ hh = 10 ∨ hh = 15 ∨ hh = 20 ∨ hh = 25) ∧ (lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8) ∧
        ∃ (pub : LmsPub 32) (σ : LmsSig 32),
          lmsSha256M32OfTypecodes pub.lmsType pub.otsType = some (sha256P hh lw) ∧
          pk = Signer.encodeLmsPub pub ∧ sig = Signer.encodeLmsSig σ ∧
          (sha256P hh lw).verify sha256Hash pub msg σ = true := by
  rw [verifyBytes_iff]
  constructor
  · rintro ⟨pub, σ, P, h1, h2, h3, h4⟩
    obtain ⟨i, hi, j, hj, -, -, hP⟩ := (lmsSha256M32OfTypecodes_rfc _ _ _).1 h1
    subst hP
    refine ⟨[5, 10, 15, 20, 25].getD i 0, [1, 2, 4, 8].getD j 0, ?_, ?_, pub, σ, h1, h2, h3, h4⟩
    · interval_cases i <;> simp
    · interval_cases j <;> simp
  · rintro ⟨hh, lw, -, -, pub, σ, h1, h2, h3, h4⟩
    exact ⟨pub, σ, _, h1, h2, h3, h4⟩

/-- Same as `verifyBytes_iff_sha256P` for `Wallet.PQ.Kat.AcvpH5.verifyLmsBytes`, via the rfl row
`verifyLmsBytes_eq_abi`; so `rfc_euf_cma_det_sha256 hh _ lw _` applies to the `P` it yields. -/
theorem verifyLmsBytes_iff_sha256P (pk sig msg : List UInt8) :
    Wallet.PQ.Kat.AcvpH5.verifyLmsBytes pk sig msg = true ↔
      ∃ hh lw : ℕ, (hh = 5 ∨ hh = 10 ∨ hh = 15 ∨ hh = 20 ∨ hh = 25) ∧ (lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8) ∧
        ∃ (pub : LmsPub 32) (σ : LmsSig 32),
          lmsSha256M32OfTypecodes pub.lmsType pub.otsType = some (sha256P hh lw) ∧
          pk = Signer.encodeLmsPub pub ∧ sig = Signer.encodeLmsSig σ ∧
          (sha256P hh lw).verify sha256Hash pub msg σ = true := by
  rw [Wallet.PQ.Kat.AcvpH5.verifyLmsBytes_eq_abi]
  exact verifyBytes_iff_sha256P pk sig msg

end Wallet.PQ.ABI
