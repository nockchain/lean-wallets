import VCVio.CryptoFoundations.SigmaProtocol

/-!
# Special soundness on separated challenges

`σ.SpeciallySoundSep sep` asks the extractor to succeed only on two accepting transcripts with
the same commitment whose challenges are *separated* by `sep : Chal → Chal'`, i.e.
`sep ω₁ ≠ sep ω₂`. For Cheetah Schnorr, `Chal` is the Tip5 digest type and `sep = trunc`.

This is weaker than `SigmaProtocol.SpeciallySound` (VCVio aae1c9cb
`VCVio/CryptoFoundations/SigmaProtocol.lean:124`) for every `sep`, and equivalent to it for
`sep = id`.
-/

namespace SigmaProtocol

variable {Stmt Wit Commit PrvState Chal Resp : Type} {rel : Stmt → Wit → Bool}
variable {Chal' : Type}

/-- Special soundness for challenges separated by `sep`. -/
def SpeciallySoundSep (σ : SigmaProtocol Stmt Wit Commit PrvState Chal Resp rel)
    (sep : Chal → Chal') : Prop :=
  ∀ x pc ω₁ ω₂ p₁ p₂, sep ω₁ ≠ sep ω₂ →
    σ.verify x pc ω₁ p₁ = true → σ.verify x pc ω₂ p₂ = true →
    ∀ w ∈ support (σ.extract ω₁ p₁ ω₂ p₂), rel x w = true

/-- Ordinary special soundness implies separated special soundness for every `sep`. -/
theorem SpeciallySound.speciallySoundSep
    {σ : SigmaProtocol Stmt Wit Commit PrvState Chal Resp rel}
    (hss : σ.SpeciallySound) (sep : Chal → Chal') : σ.SpeciallySoundSep sep :=
  fun x pc ω₁ ω₂ p₁ p₂ hsep => hss x pc ω₁ ω₂ p₁ p₂ (fun h => hsep (congrArg sep h))

/-- For `sep = id` the two notions coincide. -/
theorem speciallySoundSep_id_iff
    (σ : SigmaProtocol Stmt Wit Commit PrvState Chal Resp rel) :
    σ.SpeciallySoundSep (id : Chal → Chal) ↔ σ.SpeciallySound :=
  ⟨fun h x pc ω₁ ω₂ p₁ p₂ hne => h x pc ω₁ ω₂ p₁ p₂ hne,
    fun h => h.speciallySoundSep id⟩

end SigmaProtocol
