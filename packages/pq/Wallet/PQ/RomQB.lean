import Wallet.PQ.OrKey
import Wallet.PQ.RomLift
import VCVio.CryptoFoundations.SignatureAlg.Routed
import VCVio.CryptoFoundations.SignatureAlg.RomQueryCount
set_option autoImplicit false

/-!
# the query budget of the right reduction

`rightK` forwards hash queries one for one, answers `pol m` signing queries by the (hash-free)
first scheme, and forwards the others as one signing query. So it keeps the budget `(qh, qs)`.
The first scheme's keygen and signing are assumed to make no hash query (explicit hypotheses
`hkg`, `hsg`, discharged for a lifted `ProbComp` scheme in `romQueryBound_rightK_lift`).
-/

open OracleComp OracleSpec SignatureAlg Wallet.PQ.OrKey

namespace Wallet.PQ.RomQB

variable {ι : Type} {hs : OracleSpec ι} {M M₁ M₂ PK₁ SK₁ T₁ PK₂ SK₂ T₂ : Type}

theorem romQueryBound_rightK
    (S₁ : SignatureAlg (OracleComp (unifSpec + hs)) M₁ PK₁ SK₁ T₁)
    (S₂ : SignatureAlg (OracleComp (unifSpec + hs)) M₂ PK₂ SK₂ T₂)
    (pol : M → Bool) (msg₁ : M → M₁) (msg₂ : M → M₂)
    (hkg : IsQueryBoundP S₁.keygen (fun t => t.isRight) 0)
    (hsg : ∀ pk sk m, IsQueryBoundP (S₁.sign pk sk m) (fun t => t.isRight) 0)
    (A : UnforgeableAdversary (orAlgK S₁ S₂ pol msg₁ msg₂)) (d₂ : T₂) {qh qs : ℕ}
    (hA : A.RomQueryBound qh qs) :
    (rightK S₁ S₂ pol msg₁ msg₂ A d₂).RomQueryBound qh qs := by
  have hhash : ∀ t : (unifSpec + hs).Domain,
      t.isRight ↔ IsHashQuery (hs := hs) (M := M₂) (S := T₂) (.inl t) := by
    rintro (n | t) <;> simp [IsHashQuery]
  have hnoS : ∀ t : (unifSpec + hs).Domain,
      (fun _ : (unifSpec + hs).Domain => False) t ↔
        IsSignQuery (hs := hs) (M := M₂) (S := T₂) (.inl t) := by
    rintro (n | t) <;> simp [IsSignQuery]
  intro pk
  refine ⟨?_, ?_⟩
  · simp only [rightK]
    refine (isQueryBoundP_bind (n := 0) (m := qh) ?_ fun a _ => ?_).mono (le_of_eq (zero_add qh))
    · exact IsQueryBoundP.liftComp_subSpec hhash hkg
    · obtain ⟨hh, -⟩ := hA (a.1, pk)
      refine (isQueryBoundP_map_iff _ _ _).2 (hh.simulateQ_of_step ?_ ?_)
      · rintro ((n | t) | m) ht <;> simp only [IsHashQuery] at ht
        exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
      · rintro ((n | t) | m) ht
        · exact (isQueryBoundP_query_iff _ _ _).2 fun h => h.elim
        · exact (ht trivial).elim
        · simp only [rightImplK]
          split_ifs
          · refine (isQueryBoundP_map_iff _ _ _).2 ?_
            exact IsQueryBoundP.liftComp_subSpec hhash (hsg _ _ _)
          · exact (isQueryBoundP_map_iff _ _ _).2
              ((isQueryBoundP_query_iff _ _ _).2 fun h => h.elim)
  · simp only [rightK]
    refine (isQueryBoundP_bind (n := 0) (m := qs) ?_ fun a _ => ?_).mono (le_of_eq (zero_add qs))
    · exact IsQueryBoundP.liftComp_subSpec (p := fun _ => False) hnoS (isQueryBoundP_false _ 0)
    · obtain ⟨-, hsq⟩ := hA (a.1, pk)
      refine (isQueryBoundP_map_iff _ _ _).2 (hsq.simulateQ_of_step ?_ ?_)
      · rintro ((n | t) | m) ht <;> simp only [IsSignQuery] at ht
        simp only [rightImplK]
        split_ifs
        · refine (isQueryBoundP_map_iff _ _ _).2 ?_
          exact (IsQueryBoundP.liftComp_subSpec (p := fun _ => False) hnoS
            (isQueryBoundP_false _ 0)).mono (Nat.zero_le _)
        · exact (isQueryBoundP_map_iff _ _ _).2
            ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
      · rintro ((n | t) | m) ht
        · exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [IsSignQuery] at h
        · exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [IsSignQuery] at h
        · exact (ht trivial).elim

/-- The lifted instance: for `S₁ = S.map (liftRom hs)` the hypotheses `hkg`, `hsg` hold
(a lifted `ProbComp` makes no hash query), so `rightK` keeps the budget unconditionally. -/
theorem romQueryBound_rightK_lift [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
    (S : SignatureAlg ProbComp M₁ PK₁ SK₁ T₁)
    (S₂ : SignatureAlg (OracleComp (unifSpec + hs)) M₂ PK₂ SK₂ T₂)
    (pol : M → Bool) (msg₁ : M → M₁) (msg₂ : M → M₂)
    (A : UnforgeableAdversary (orAlgK (S.map (Wallet.PQ.RomLift.liftRom hs)) S₂ pol msg₁ msg₂))
    (d₂ : T₂) {qh qs : ℕ} (hA : A.RomQueryBound qh qs) :
    (rightK (S.map (Wallet.PQ.RomLift.liftRom hs)) S₂ pol msg₁ msg₂ A d₂).RomQueryBound qh qs :=
  romQueryBound_rightK _ S₂ pol msg₁ msg₂ (isQueryBoundP_liftM_isRight S.keygen)
    (fun pk sk m => isQueryBoundP_liftM_isRight (S.sign pk sk m)) A d₂ hA

end Wallet.PQ.RomQB
