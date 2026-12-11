import Wallet.PQ.RomQB
import Wallet.PQ.RomRt
import Wallet.PQ.Alg
import Wallet.PQ.Sec.Corollaries3
import HashSig.SLHDSA.Security.CoverageBound
import HashSig.SLHDSA.Concrete.FIPS
import HashSig.SLHDSA.Security.KeyDiscipline
import HashSig.SLHDSA.Security.EncodedTargets
set_option autoImplicit false

/-!
# the wallet's two-branch lock, LMS or SLH-DSA-SHA2-128s, in the ROM

Layout check. VCVio's pure-mode external message is `0x00 :: toByte |ctx| :: ctx ++ M`
(`SLHDSA/External.lean:80-90`, `encodePureMessage`), and for the empty context it is
`SLHDSA.emptyContextMessage msg = 0x00 :: 0x00 :: msg` (`SLHDSA/Scheme.lean:388-391`,
`encodePureMessage_nil` at `External.lean:~94`). So `msg₂ m := 0x00 :: 0x00 :: m.2` matches.

Labels: LMS branch standard model; SLH branch classical three-oracle ROM at SHA2-128s; freshness on tx
bytes (a second signature on already-signed bytes is not a forgery); pure mode, ctx = empty.
-/

open OracleComp OracleSpec SignatureAlg SLHDSA SLHDSA.Security SLHDSA.Concrete
open Wallet.PQ.OrKey Wallet.PQ.RomLift Wallet.PQ.RomRt Wallet.PQ.RomQB
open scoped ENNReal
open TweakableHash PRFScheme

namespace Wallet.PQ.OrSlh

abbrev vp128s : ValidatedParams := FipsParameterSet.SLHDSA_SHA2_128s.validatedParams
abbrev slhCore := (sha2Primitives vp128s.params).core

/-- SLH-DSA-SHA2-128s in the three-oracle ROM, internal interface. -/
noncomputable abbrev slhS (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed) :=
  romScheme slhCore (Equiv.refl _) optRand pkSeedDist

/-- The uniform-PK.seed instance of `slhS`. -/
noncomputable abbrev slhSU (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y) :=
  slhS optRand ($ᵗ slhCore.PkSeed)

section lms

variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

/-- Wallet message: an optional LMS leaf (`some q` selects the LMS branch) and the tx bytes. -/
abbrev M := Option (Leaf P) × List UInt8

/-- Branch policy: `some` leaf means the LMS branch. -/
def pol : M P → Bool := (·.1.isSome)

/-- LMS-side message. `orAlgK.verify` does not check `pol` against the signature branch, so a message
`(none, bytes)` paired with an `inl` (LMS) signature is verified as LMS at leaf 0 via `getD 0`. The theorem
still covers this case: it is a valid forgery attempt, and the bound accounts for it. A verifier
of the two-branch lock must either mirror this exactly or reject `(none, inl)`; `deployedVerify`
(OrDeploy.lean) takes the leaf from the signature, so the case does not arise there. -/
def msg₁ (m : M P) : Leaf P × List UInt8 := (m.1.getD 0, m.2)

/-- SLH-side message: FIPS 205 pure mode with empty context, `M' = 0x00 ‖ 0x00 ‖ M`. -/
def msg₂ {n : ℕ} {P : LmsParams n} (m : M P) : List UInt8 := 0x00 :: 0x00 :: m.2

/-- The two-branch lock. -/
noncomputable abbrev lmsSlhOr (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed) :=
  orAlgK ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist) (pol P) (msg₁ P) (msg₂ (P := P))

/-- The right-hand side of `lms_euf_cma` (Euf.lean:30), named to keep statements small. -/
noncomputable def lmsRhs (A : UnforgeableAdversary (lmsAlg h P)) : ℝ≥0∞ :=
  PRFScheme.prfAdvantage (seedPrf h) (Bprf h P A) + SM_DT_RTCR_Advantage (Bmsg h P A) +
    SM_DT_TCR_Advantage (Bchain h P A) + SM_DT_TCR_Advantage (Bpk h P A) +
    SM_DT_TCR_Advantage (Bleaf h P A) + SM_DT_TCR_Advantage (Bintr h P A) +
    ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p,
      (∑ α ∈ Finset.range (P.ots.w - 1), SM_DT_PRE_Advantage (Bpre h P A q i α) +
       ∑ k ∈ Finset.range (P.ots.w - 2), SM_DT_UD_Advantage (Bud h P A q i k))

theorem lmsRhs_spec (hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16) (A : UnforgeableAdversary (lmsAlg h P))
    (hA : ∀ pk, LeafDistinct P (A.main pk)) :
    unforgeableAdvantage ProbCompRuntime.probComp A ≤ lmsRhs h P A :=
  lms_euf_cma h P A hP hp16 hA

/-- The SLH-DSA-SHA2-128s side bound, symbolic. -/
theorem slh_bound (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed)
    (B : UnforgeableAdversary (slhS optRand pkSeedDist)) {qh qs : ℕ} (hb : B.RomQueryBound qh qs) :
    unforgeableAdvantage (ProbCompRuntime.rom (hashSpec slhCore)) B ≤
      securityBound vp128s.params (256 ^ 16) 2 1 qh qs := by
  have := unforgeableAdvantage_romScheme_le slhCore
    (securityTarget_two_one (core := slhCore) (sha2Primitives_byteLaws _)
      (keyDiscipline_sha2Primitives _ (fipsApprovedAddressBounds FipsParameterSet.SLHDSA_SHA2_128s)) le_rfl (Equiv.refl _) optRand)
    pkSeedDist B hb
  rwa [natCard_sha2Primitives_y] at this

/-- **Headline.** Keyed (tx-byte) advantage against the two-branch lock is at most the LMS bound for the
derived `ProbComp` adversary plus the SLH-DSA-SHA2-128s ROM bound. Conditional on leaf-distinctness of
the derived adversary `simRo (leftK A)`. -/
theorem lmsSlhOr_euf_cma (hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16)
    (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed)
    (A : UnforgeableAdversary (lmsSlhOr h P optRand pkSeedDist)) (d₁ : LmsSig n)
    (d₂ : GeneralScheme.SignatureCore vp128s slhCore) (qh qs : ℕ) (hb : A.RomQueryBound qh qs)
    (hA : ∀ pk, LeafDistinct P
      ((simRo (leftK ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
        (pol P) (msg₁ P) (msg₂ (P := P)) A d₁)).main pk)) :
    keyedAdvantage (ProbCompRuntime.rom (hashSpec slhCore)) Prod.snd A ≤
      lmsRhs h P (simRo (leftK ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
        (pol P) (msg₁ P) (msg₂ (P := P)) A d₁)) +
      securityBound vp128s.params (256 ^ 16) 2 1 qh qs := by
  have h1 := orK_euf_cma_rom (hashSpec slhCore) ((lmsAlg h P).map (liftRom (hashSpec slhCore)))
    (slhS optRand pkSeedDist) (pol P) (msg₁ P) (msg₂ (P := P)) A Prod.snd Prod.snd (List.drop 2)
    (fun m => rfl) (fun m => by simp [msg₂]) d₁ d₂
    (keygenSwap_rom (hashSpec slhCore) _ _ (lmsAlg h P).keygen rfl)
  refine h1.trans (add_le_add ?_ ?_)
  · rw [romLift_adv_eq]
    exact lmsRhs_spec h P hP hp16 _ hA
  · exact slh_bound optRand pkSeedDist _ (romQueryBound_rightK_lift _ _ _ _ _ A d₂ hb)

end lms

/-- **SHA-256 instance** of the headline: LMS_SHA256_M32 at RFC 8554 heights and LMOTS W in {1,2,4,8};
`Valid` and `p <= 2^16` discharged. -/
theorem lmsSlhOr_euf_cma_sha256 (hh : ℕ) (hhh : hh = 5 ∨ hh = 10 ∨ hh = 15 ∨ hh = 20 ∨ hh = 25)
    (lw : ℕ) (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8)
    (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed)
    (A : UnforgeableAdversary (lmsSlhOr sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) optRand pkSeedDist))
    (d₁ : LmsSig 32) (d₂ : GeneralScheme.SignatureCore vp128s slhCore) (qh qs : ℕ)
    (hb : A.RomQueryBound qh qs)
    (hA : ∀ pk, LeafDistinct (lmsSha256M32 hh (lmotsSha256N32 lw))
      ((simRo (leftK ((lmsAlg sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw))).map
        (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
        (pol (lmsSha256M32 hh (lmotsSha256N32 lw))) (msg₁ (lmsSha256M32 hh (lmotsSha256N32 lw)))
        (msg₂ (P := lmsSha256M32 hh (lmotsSha256N32 lw))) A d₁)).main pk)) :
    keyedAdvantage (ProbCompRuntime.rom (hashSpec slhCore)) Prod.snd A ≤
      lmsRhs sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw))
        (simRo (leftK ((lmsAlg sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw))).map
          (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
          (pol (lmsSha256M32 hh (lmotsSha256N32 lw))) (msg₁ (lmsSha256M32 hh (lmotsSha256N32 lw)))
          (msg₂ (P := lmsSha256M32 hh (lmotsSha256N32 lw))) A d₁)) +
      securityBound vp128s.params (256 ^ 16) 2 1 qh qs := by
  have hP : (lmsSha256M32 hh (lmotsSha256N32 lw)).Valid := by
    rcases hhh with rfl | rfl | rfl | rfl | rfl
    · exact lms_valid_h5 lw hlw
    · exact lms_valid_h10 lw hlw
    · exact lms_valid_h15 lw hlw
    · exact lms_valid_h20 lw hlw
    · exact lms_valid_h25 lw hlw
  exact lmsSlhOr_euf_cma sha256Hash _ hP (lms_p_le_16 lw hlw) optRand pkSeedDist A d₁ d₂ qh qs hb hA


/-! ### Leaf-distinctness of the derived adversary, from leaf-distinctness of `A` -/

section c3

variable {n : ℕ} (P : LmsParams n) {X : Type}

/-- Leaf freshness for the wallet's `some q` signing queries (adversary side). -/
def af {κ : Type} : (κ ⊕ (Option (Leaf P) × X)) → List (Leaf P) → Prop
  | .inl _, _ => True
  | .inr (o, _), l => ∀ q, o = some q → q ∉ l

/-- Leaf recording for the wallet's `some q` signing queries (adversary side). -/
def ac {κ : Type} : (κ ⊕ (Option (Leaf P) × X)) → List (Leaf P) → List (Leaf P)
  | .inl _, l => l
  | .inr (o, _), l => match o with | some q => q :: l | none => l

/-- Leaf freshness at the LMS interface with an arbitrary ambient index type. -/
def lf {κ : Type} : (κ ⊕ (Leaf P × X)) → List (Leaf P) → Prop
  | .inl _, _ => True
  | .inr (q, _), l => q ∉ l

/-- Leaf recording at the LMS interface with an arbitrary ambient index type. -/
def lc {κ : Type} : (κ ⊕ (Leaf P × X)) → List (Leaf P) → List (Leaf P)
  | .inl _, l => l
  | .inr (q, _), l => q :: l

/-- A program lifted from the left summand makes no query to the right one, so it is a bound for any
state-threading predicate that ignores left queries. -/
theorem isQueryBound_liftM_bind {ια ιβ : Type} {sa : OracleSpec ια} {sb : OracleSpec ιβ}
    {B α β : Type} (f : ια ⊕ ιβ → B → Prop) (c : ια ⊕ ιβ → B → B)
    (hf : ∀ t b, f (.inl t) b) (hc : ∀ t b, c (.inl t) b = b) (oa : OracleComp sa α)
    (ob : α → OracleComp (sa + sb) β) (b : B) (h : ∀ x, IsQueryBound (ob x) b f c) :
    IsQueryBound ((liftM oa : OracleComp (sa + sb) α) >>= ob) b f c := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using h a
  | query_bind t k ih =>
    rw [liftM_bind, bind_assoc]
    refine (isQueryBound_query_bind_iff (spec := sa + sb) (.inl t) _ b f c).2 ⟨hf _ _, fun u => ?_⟩
    rw [hc]
    exact ih u


section level1

variable {ι : Type} {hs : OracleSpec ι} {M₂ PK₂ SK₂ T₂ T₁ : Type}

/-- Level 1: the left reduction's handler turns an adversary-side leaf-distinct program into an
LMS-interface leaf-distinct program (the SLH-signing branch makes no LMS query). -/
theorem leftImplK_bound
    (S₂ : SignatureAlg (OracleComp (unifSpec + hs)) M₂ PK₂ SK₂ T₂)
    (msg₂ : Option (Leaf P) × X → M₂) (pk₂ : PK₂) (sk₂ : SK₂)
    {α : Type} (oa : OracleComp ((unifSpec + hs) + ((Option (Leaf P) × X) →ₒ (T₁ ⊕ T₂))) α)
    (l : List (Leaf P)) (h : IsQueryBound oa l (af P) (ac P)) :
    IsQueryBound (simulateQ (leftImplK S₂ (fun m : Option (Leaf P) × X => m.1.isSome)
      (fun m => (m.1.getD 0, m.2)) msg₂ pk₂ sk₂ :
        QueryImpl _ (OracleComp ((unifSpec + hs) + ((Leaf P × X) →ₒ T₁)))) oa) l (lf P) (lc P) := by
  induction oa using OracleComp.inductionOn generalizing l with
  | pure x => simp
  | query_bind t k ih =>
    rw [isQueryBound_query_bind_iff] at h
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, monadLift_self]
    rcases t with t | ⟨o, x⟩
    · simp only [leftImplK, id_eq]
      refine (isQueryBound_query_bind_iff (spec := (unifSpec + hs) + ((Leaf P × X) →ₒ T₁))
        (.inl t) _ l (lf P) (lc P)).2 ⟨trivial, fun u => ?_⟩
      exact ih u l (by simpa [ac] using h.2 u)
    · cases o with
      | none =>
        simp only [leftImplK, Option.isSome_none, Bool.false_eq_true, ite_false, map_eq_bind_pure_comp,
          bind_assoc, pure_bind, Function.comp_apply, id_eq]
        refine isQueryBound_liftM_bind (sb := (Leaf P × X) →ₒ T₁) (lf P) (lc P)
          (fun _ _ => trivial) (fun _ _ => rfl) _ _ _ fun a => ?_
        exact ih (Sum.inr a) l (by simpa [ac] using h.2 (Sum.inr a))
      | some q =>
        simp only [leftImplK, Option.isSome_some, ite_true, map_eq_bind_pure_comp, bind_assoc,
          pure_bind, Function.comp_apply, id_eq]
        refine (isQueryBound_query_bind_iff (spec := (unifSpec + hs) + ((Leaf P × X) →ₒ T₁))
          (.inr ((some q).getD 0, x)) _ l (lf P) (lc P)).2 ⟨?_, fun u => ?_⟩
        · exact h.1 q rfl
        · exact ih (Sum.inl u) _ (by simpa [ac, lc] using h.2 (Sum.inl u))

end level1


section level2

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t : hs.Domain, SampleableType (hs.Range t)]
  {T : Type}

/-- Level 2: the lazy-RO simulation keeps leaf-distinctness (hash queries become uniform draws). -/
theorem roAdvImpl_bound {α : Type}
    (oa : OracleComp ((unifSpec + hs) + ((Leaf P × X) →ₒ T)) α) (c : hs.QueryCache)
    (l : List (Leaf P)) (h : IsQueryBound oa l (lf P) (lc P)) :
    IsQueryBound ((simulateQ (roAdvImpl hs (Leaf P × X) T) oa).run c) l (leafFresh P)
      (leafCons P) := by
  induction oa using OracleComp.inductionOn generalizing l c with
  | pure x => simp
  | query_bind t k ih =>
    rw [isQueryBound_query_bind_iff] at h
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, monadLift_self,
      StateT.run_bind]
    rcases t with (n | t) | ⟨q, x⟩
    · simp only [roAdvImpl, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind, id_eq]
      refine (isQueryBound_query_bind_iff (spec := unifSpec + ((Leaf P × X) →ₒ T))
        (.inl n) _ l (leafFresh P) (leafCons P)).2 ⟨trivial, fun u => ?_⟩
      exact ih u c l (by simpa [lc] using h.2 u)
    · simp only [roAdvImpl, StateT.run_mk, id_eq]
      refine isQueryBound_liftM_bind (sa := unifSpec) (sb := (Leaf P × X) →ₒ T)
        (leafFresh P) (leafCons P) (fun _ _ => trivial) (fun _ _ => rfl) _ _ _ fun p => ?_
      exact ih p.1 p.2 l (by simpa [lc] using h.2 p.1)
    · simp only [roAdvImpl, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind, id_eq]
      refine (isQueryBound_query_bind_iff (spec := unifSpec + ((Leaf P × X) →ₒ T))
        (.inr (q, x)) _ l (leafFresh P) (leafCons P)).2 ⟨h.1, fun u => ?_⟩
      exact ih u c _ (by simpa [lc, leafCons] using h.2 u)

end level2

end c3

section transfer

variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

/-- **Leaf-distinctness transfer.** If `A` never asks two `some q` signing queries at the same leaf `q` (on any path),
then the derived LMS adversary `simRo (leftK A)` is leaf-distinct. -/
theorem leafDistinct_simRo_leftK (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed)
    (A : UnforgeableAdversary (lmsSlhOr h P optRand pkSeedDist)) (d₁ : LmsSig n)
    (hA : ∀ pk, IsQueryBound (A.main pk) ([] : List (Leaf P)) (af P) (ac P)) (pk : LmsPub n) :
    LeafDistinct P ((simRo (leftK ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
        (pol P) (msg₁ P) (msg₂ (P := P)) A d₁)).main pk) := by
  unfold LeafDistinct simRo
  simp only [StateT.run'_eq, isQueryBound_map_iff]
  refine roAdvImpl_bound P _ _ _ ?_
  refine isQueryBound_liftM_bind (sb := (Leaf P × List UInt8) →ₒ LmsSig n) (lf P) (lc P)
    (fun _ _ => trivial) (fun _ _ => rfl) _ _ _ fun b => ?_
  rw [isQueryBound_map_iff]
  exact leftImplK_bound P _ _ _ _ _ _ (hA _)

/-- **Headline, hypothesis on `A` itself.** Same bound as `lmsSlhOr_euf_cma`, with leaf-distinctness
stated on the adversary `A`: along every path `A` asks at most one signature per `some q` leaf. -/
theorem lmsSlhOr_euf_cma' (hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16)
    (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed)
    (A : UnforgeableAdversary (lmsSlhOr h P optRand pkSeedDist)) (d₁ : LmsSig n)
    (d₂ : GeneralScheme.SignatureCore vp128s slhCore) (qh qs : ℕ) (hb : A.RomQueryBound qh qs)
    (hA : ∀ pk, IsQueryBound (A.main pk) ([] : List (Leaf P)) (af P) (ac P)) :
    keyedAdvantage (ProbCompRuntime.rom (hashSpec slhCore)) Prod.snd A ≤
      lmsRhs h P (simRo (leftK ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
        (pol P) (msg₁ P) (msg₂ (P := P)) A d₁)) +
      securityBound vp128s.params (256 ^ 16) 2 1 qh qs :=
  lmsSlhOr_euf_cma h P hP hp16 optRand pkSeedDist A d₁ d₂ qh qs hb (leafDistinct_simRo_leftK h P optRand pkSeedDist A d₁ hA)

/-- **SHA-256 instance, hypothesis on `A` itself.** Same bound as `lmsSlhOr_euf_cma_sha256`, with
leaf-distinctness in the `hA` form of `lmsSlhOr_euf_cma'`. -/
theorem lmsSlhOr_euf_cma_sha256' (hh : ℕ) (hhh : hh = 5 ∨ hh = 10 ∨ hh = 15 ∨ hh = 20 ∨ hh = 25)
    (lw : ℕ) (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8)
    (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed)
    (A : UnforgeableAdversary (lmsSlhOr sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) optRand pkSeedDist))
    (d₁ : LmsSig 32) (d₂ : GeneralScheme.SignatureCore vp128s slhCore) (qh qs : ℕ)
    (hb : A.RomQueryBound qh qs)
    (hA : ∀ pk, IsQueryBound (A.main pk) ([] : List (Leaf (lmsSha256M32 hh (lmotsSha256N32 lw))))
      (af (lmsSha256M32 hh (lmotsSha256N32 lw))) (ac (lmsSha256M32 hh (lmotsSha256N32 lw)))) :
    keyedAdvantage (ProbCompRuntime.rom (hashSpec slhCore)) Prod.snd A ≤
      lmsRhs sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw))
        (simRo (leftK ((lmsAlg sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw))).map
          (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
          (pol (lmsSha256M32 hh (lmotsSha256N32 lw))) (msg₁ (lmsSha256M32 hh (lmotsSha256N32 lw)))
          (msg₂ (P := lmsSha256M32 hh (lmotsSha256N32 lw))) A d₁)) +
      securityBound vp128s.params (256 ^ 16) 2 1 qh qs := by
  have hP : (lmsSha256M32 hh (lmotsSha256N32 lw)).Valid := by
    rcases hhh with rfl | rfl | rfl | rfl | rfl
    · exact lms_valid_h5 lw hlw
    · exact lms_valid_h10 lw hlw
    · exact lms_valid_h15 lw hlw
    · exact lms_valid_h20 lw hlw
    · exact lms_valid_h25 lw hlw
  exact lmsSlhOr_euf_cma' sha256Hash _ hP (lms_p_le_16 lw hlw) optRand pkSeedDist A d₁ d₂ qh qs hb hA

end transfer

end Wallet.PQ.OrSlh
