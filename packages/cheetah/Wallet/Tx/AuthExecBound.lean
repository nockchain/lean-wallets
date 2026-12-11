import Wallet.Tx.AuthDomBound
import Wallet.Tx.AuthVerifyBridge
import Wallet.Tx.AuthKeygen
import Wallet.Refine.Keygen

/-! # Executable RO scheme → model-term abort signer (transport, per-key first hop)

The executable random-oracle scheme `cheetahStdRO` and the model-term abort signer `cheetahStdDet`
(same wire types) are compared on a canonical adversary:

* **verify bridge** (`verify_le_wire`): on an honest key `chScal k.val gen`, the executable strict
  verifier `verifyStrictWith H_RO` accepts only if the wire model verifier
  (`cheetahWire.verify`, i.e. `deployedDet.verify` after decoding) accepts on the same random-oracle
  cell — the hash-independent curve checks (`verifyStrictCurve_of_digest`) give a finite
  `R = s•g - c•pk` and in-range `(c, s)`, the point-limb bridge `reindexIn_xy` puts both queries on
  the same cell, and `encode_val` turns the executable challenge equation into the model one;
* **sign equality** (`rwso_RO_eq_stdDet`): with a nonzero key, the executable signing-oracle run is
  the `cheetahStdDet` run on every canonical-query adversary (`signWith_HRO_eq`);
* **keygen mixture** (`exec_le_stdDet`): the executable keygen draws `k` over all of `ZMod n`; the
  `k = 0` branch is charged `1/n` (`keygen_zero_prob`), the rest is dominated by the nonzero-key
  `cheetahStdDet` experiment.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

open OracleComp OracleSpec SignatureAlg
open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Cheetah.Schnorr Wallet.Instance Wallet.Refine
open Wallet.Refine.KeyPrefixGame Wallet.Bridge Wallet.Tx.Auth.AbortHop
open scoped ENNReal

namespace Wallet.Tx.Auth

variable [SampleableType Wallet.Refine.Dig]

omit [SampleableType Wallet.Refine.Dig] in
/-- The recomputed nonce point on an honest key is the model point `s•g - c•(k•g)`. -/
theorem toPoint_recomputeR (k : ZMod Wallet.Cheetah.Curve.n) (c s : Nat) :
    toPoint (recomputeR (chScal k.val gen) c s) =
      ((((s : ZMod Wallet.Cheetah.Curve.n) • Wallet.Instance.g -
        (c : ZMod Wallet.Cheetah.Curve.n) • (k • Wallet.Instance.g)) : Wallet.Instance.G) :
        NockchainTx.Cheetah.CheetahCurveAffine.Point) := by
  have hval : Wallet.Bridge.Valid (chScal k.val gen) := valid_chScal k.val valid_gen
  rw [recomputeR, toPoint_chAdd (valid_chScal s valid_gen) (valid_chNeg (valid_chScal c hval)),
    toPoint_chNeg (valid_chScal c hval), toPoint_chScal c hval, toPoint_chScal_gen,
    toPoint_chScal_gen, ZMod.natCast_zmod_val, AddSubgroup.coe_sub, sub_eq_add_neg,
    Nat.cast_smul_eq_nsmul, AddSubgroup.coe_nsmul,
    Nat.cast_smul_eq_nsmul (ZMod Wallet.Cheetah.Curve.n) c (k • Wallet.Instance.g),
    AddSubgroup.coe_nsmul]

/-- **Verify bridge.**  On an honest nonzero key `chScal k.val gen` and a canonical message, the
executable strict RO verifier accepts with at most the probability that the wire model verifier
`cheetahWire.verify` does, from any cache: both read the same random-oracle cell, and an accepting
executable digest is an accepting model digest. -/
theorem verify_le_wire (k : ZMod Wallet.Cheetah.Curve.n) (hk : k ≠ 0) {msg : List Nat}
    (hc : Canon msg) (σ : Nat × Nat) (cache : Cache) :
    Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
        (cheetahStdRO.verify (chScal k.val gen) msg σ)).run cache}[z.1 = true] ≤
      Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
        (cheetahWire.verify (chScal k.val gen) msg σ)).run cache}[z.1 = true] := by
  obtain ⟨c, s⟩ := σ
  change Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl (verifyStrictWith H_RO (chScal k.val gen) msg c s)).run cache}[
    z.1 = true] ≤ _
  rw [verifyStrictWith_eq_map, H_RO_query]
  simp only [map_bind, map_pure, bind_pure_comp, simulateQ_map, StateT.run_map, prEvent_map,
    simulateQ_spec_query, OracleSpec.romImpl_apply_inr]
  by_cases hcur : verifyStrictCurve (chScal k.val gen) c s = true
  swap
  · refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_not _ _ ?_)) zero_le
    intro z hz
    rw [verifyStrictDigest_eq_curve_and_chal] at hz
    simp [hcur] at hz
  have hcur' := hcur
  simp only [verifyStrictCurve, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcur'
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hRinf⟩, ⟨⟨⟨-, hcn⟩, -⟩, hsn⟩⟩ := hcur'
  have hpkd : pkEnc.decode (chScal k.val gen) = some (k • Wallet.Instance.g) := by
    rw [← pkEncode_smul]
    exact CanonicalEncoding.decode_encode pkEnc _
  have hsd : sigEnc.decode (c, s) =
      some ((c : ZMod Wallet.Cheetah.Curve.n), (s : ZMod Wallet.Cheetah.Curve.n)) := by
    simp [sigEnc, sigDecode, hcn, hsn]
  simp only [cheetahWire, SignatureAlg.Wire.scheme, hpkd, hsd, deployedDetI,
    Wallet.Refine.NonceShared.deployedDet, Wallet.Refine.SkFinder.verify_eq]
  have hval : Wallet.Bridge.Valid (chScal k.val gen) := valid_chScal k.val valid_gen
  have hR : Wallet.Bridge.Valid (recomputeR (chScal k.val gen) c s) :=
    valid_chAdd (valid_chScal s valid_gen) (valid_chNeg (valid_chScal c hval))
  have hcell : reindexIn (xy (recomputeR (chScal k.val gen) c s) ++ xy (chScal k.val gen) ++ msg) =
      limbs Wallet.Instance.ptLimbs (((k • Wallet.Instance.g : Wallet.Instance.G), msgOf msg),
        ((s : ZMod Wallet.Cheetah.Curve.n) • Wallet.Instance.g -
          (c : ZMod Wallet.Cheetah.Curve.n) • (k • Wallet.Instance.g) : Wallet.Instance.G)) := by
    rw [reindexIn_append, reindexIn_append, reindexIn_xy hR hRinf,
      reindexIn_xy hval (Wallet.Followup2.chScal_ne_inf k hk), reindexIn_canon hc,
      toPoint_recomputeR, limbs]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl ?_) rfl
    rw [toPoint_chScal_gen, ZMod.natCast_zmod_val]; rfl
  rw [hcell, simulateQ_map, StateT.run_map, prEvent_map]
  refine prEvent_mono _ _ _ fun x hx => ?_
  obtain ⟨-, hx⟩ := verifyStrictCurve_of_digest hx
  simp only [Function.comp_apply, decide_eq_true_eq]
  rw [hx, ← encode_val, ZMod.natCast_zmod_val]

omit [SampleableType Wallet.Refine.Dig] in
/-- Simulations by two handlers that agree on every query satisfying `P` coincide on a program all of
whose queries satisfy `P`. -/
theorem simulateQ_congr_allQueries {ι : Type} {spec : OracleSpec ι} {m : Type → Type}
    [Monad m] [LawfulMonad m] (impl₁ impl₂ : QueryImpl spec m) (P : ι → Prop)
    (h : ∀ t, P t → impl₁ t = impl₂ t) {α : Type} (oa : OracleComp spec α)
    (hoa : AllQueriesSatisfy oa P) : simulateQ impl₁ oa = simulateQ impl₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hoa
    simp only [simulateQ_bind, simulateQ_spec_query, h t hoa.1]
    exact bind_congr fun u => ih u (hoa.2 u)

/-- The executable secret key of scalar `k` (the `cheetahStdRO` keygen's second component). -/
def skList (k : ZMod Wallet.Cheetah.Curve.n) : List Nat :=
  List.ofFn fun i => (Wallet.Followup.deployedSkLimbs k i).val

/-- **Sign equality on a canonical message** (from `signWith_HRO_eq`). -/
theorem sign_RO_eq_stdDet (k : ZMod Wallet.Cheetah.Curve.n) (hk : k ≠ 0) (pk pk' : Pt)
    {msg : List Nat} (hc : Canon msg) :
    cheetahStdRO.sign pk (skList k) msg = cheetahStdDet.sign pk' k msg := by
  have hsk : skList k = (Wallet.Followup2.SecKey.ofScalar k).limbs := by
    rw [Wallet.Followup2.ofScalar_limbs, skList, List.map_ofFn]; rfl
  change (·.getD (0, 0)) <$> signWith H_RO (skList k) msg = cheetahStdDetSign k msg
  rw [hsk]
  exact signWith_HRO_eq k hk hc

/-- **Sign transport (signing-oracle run).**  With a nonzero key, the executable scheme's
signing-oracle run equals the `cheetahStdDet` run on every adversary that signs only canonical
messages. -/
theorem rwso_RO_eq_stdDet (k : ZMod Wallet.Cheetah.Curve.n) (hk : k ≠ 0) (pk : Pt) {α : Type}
    (oa : OracleComp ((unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)) + (List Nat →ₒ (Nat × Nat))) α)
    (hoa : AllQueriesSatisfy oa (Sum.elim (fun _ => True) Canon)) :
    cheetahStdRO.runWithSigningOracle pk (skList k) oa =
      cheetahStdDet.runWithSigningOracle pk k oa := by
  rw [runWithSigningOracle_def, runWithSigningOracle_def,
    simulateQ_congr_allQueries _ _ _ ?_ oa hoa]
  rintro (t | msg) ht
  · exact (QueryImpl.add_apply_inl _ _ t).trans (QueryImpl.add_apply_inl _ _ t).symm
  · refine (QueryImpl.add_apply_inr _ (cheetahStdRO.signingOracle pk (skList k)) msg).trans
      (Eq.trans ?_ (QueryImpl.add_apply_inr
        (unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)).passthrough
        (cheetahStdDet.signingOracle pk k) msg).symm)
    simp only [signingOracle, QueryImpl.withLogging_apply, sign_RO_eq_stdDet k hk pk pk ht]

omit [SampleableType Wallet.Refine.Dig] in
/-- `prEvent_bind_eq_sum_fintype` for an event computation in the normalized (map-pushed) form. -/
theorem prEvent_bind_sum {α : Type} [Fintype α] (mx : ProbComp α) (f : α → ProbComp Prop) :
    prEvent (mx >>= f) = ∑ a, Pr{let x ← mx}[x = a] * prEvent (f a) := by
  have h := prEvent_bind_eq_sum_fintype mx f (fun q => q)
  simpa only [id_map'] using h

omit [SampleableType Wallet.Refine.Dig] in
/-- `prEvent_bind_mono_of_forall_le_of_support` for event computations in normalized form. -/
theorem prEvent_bind_mono_supp {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (h : ∀ a ∈ support mx, prEvent (f a) ≤ prEvent (g a)) :
    prEvent (mx >>= f) ≤ prEvent (mx >>= g) := by
  have := prEvent_bind_mono_of_forall_le_of_support mx f g (fun q => q) (fun q => q)
    (fun a ha => by simpa only [id_map'] using h a ha)
  simpa only [id_map'] using this

omit [SampleableType Wallet.Refine.Dig] in
/-- **Keygen-mixture arithmetic.**  The uniform average of `P` over all of `F` is at most `1/|F|`
(the `0` point, `P ≤ 1`) plus the uniform average over the nonzero points of any pointwise upper
bound `Q` of `P` there. -/
theorem sum_all_le_nonzero {F : Type} [Fintype F] [DecidableEq F] [Zero F] (P : F → ℝ≥0∞)
    (Q : {x : F // x ≠ 0} → ℝ≥0∞) (hP : ∀ x, P x ≤ 1) (hPQ : ∀ x, P x.1 ≤ Q x) :
    ∑ x, (Fintype.card F : ℝ≥0∞)⁻¹ * P x ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ + ∑ x : {x : F // x ≠ 0},
        (Fintype.card {x : F // x ≠ 0} : ℝ≥0∞)⁻¹ * Q x := by
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
    Finset.sum_subtype (Finset.univ.erase 0) (p := fun x : F => x ≠ 0) (by simp), mul_add]
  refine add_le_add (mul_le_of_le_one_right zero_le (hP 0)) ?_
  refine mul_le_mul' ?_ (Finset.sum_le_sum fun x _ => hPQ x)
  exact ENNReal.inv_le_inv.2 (Nat.cast_le.2 (Fintype.card_subtype_le _))

theorem cheetahStdDet_verify : cheetahStdDet.verify = cheetahWire.verify := rfl

-- The `constructorNameAsVariable` linter crashes on this declaration (max recursion, whnf of a
-- support-membership hypothesis down to the `ZMod n` sampler); a linter failure, not a finding.
set_option linter.constructorNameAsVariable false in
/-- **Executable RO scheme → `cheetahStdDet` (keygen mixture + sign/verify transport).**  For a
canonical adversary, the executable scheme's forging probability is at most `1/n` (the `k = 0`
keygen branch) plus the `cheetahStdDet` forging probability: for `k ≠ 0` the signing-oracle runs
coincide (`rwso_RO_eq_stdDet`) and an accepted executable forgery is an accepted wire forgery on the
same cache (`verify_le_wire`); the nonzero-key average dominates (`sum_all_le_nonzero`). -/
theorem exec_le_stdDet (adv : UnforgeableAdversary cheetahStdRO)
    (hforge : ∀ k, ∀ x ∈ support (adv.main k), Canon x.1)
    (hquery : ∀ k, AllQueriesSatisfy (adv.main k) (Sum.elim (fun _ => True) Canon)) :
    Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
        (unforgeableTranscriptExperiment adv)).run ∅}[z.1.wins = true] ≤
      (Wallet.Cheetah.Curve.n : ℝ≥0∞)⁻¹ +
      Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
        (unforgeableTranscriptExperiment (sigAlg := cheetahStdDet) ⟨adv.main⟩)).run ∅}[
          z.1.wins = true] := by
  have hkRO : cheetahStdRO.keygen = (liftM ((fun k : ZMod Wallet.Cheetah.Curve.n =>
      (chScal k.val gen, skList k)) <$> ($ᵗ ZMod Wallet.Cheetah.Curve.n)) :
      OracleComp (unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)) _) := by
    change liftM _ = _
    simp only [bind_pure_comp]
    rfl
  rw [unforgeableTranscriptExperiment_def, unforgeableTranscriptExperiment_def, hkRO,
    cheetahStdDet_keygen, cheetahWire_keygen_eq]
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_map, StateT.run_map,
    OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left, map_bind]
  rw [prEvent_bind_sum, prEvent_bind_sum]
  simp only [SampleableType.prEvent_uniformSample_eq_singleton]
  have hcard : (Fintype.card (ZMod Wallet.Cheetah.Curve.n) : ℝ≥0∞) = Wallet.Cheetah.Curve.n := by
    rw [ZMod.card]
  rw [← hcard]
  refine sum_all_le_nonzero _ _ (fun _ => prEvent_le_one _) fun a => ?_
  rw [show pkEnc.encode ((a : ZMod Wallet.Cheetah.Curve.n) • Wallet.Instance.g) =
      chScal (a : ZMod Wallet.Cheetah.Curve.n).val gen from pkEncode_smul _,
    rwso_RO_eq_stdDet a.1 a.2 _ _ (hquery _), cheetahStdDet_verify]
  apply prEvent_bind_mono_supp
  rintro ⟨⟨⟨msg, raw⟩, log⟩, st'⟩ hmem
  have hmsg : Canon msg := by
    have hrun' : ((msg, raw), log) ∈ support
        ((simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
          (cheetahStdDet.runWithSigningOracle (chScal (a : ZMod Wallet.Cheetah.Curve.n).val gen) a.1
            (adv.main (chScal (a : ZMod Wallet.Cheetah.Curve.n).val gen)))).run' ∅) := by
      rw [StateT.run'_eq, support_map]
      exact Set.mem_image_of_mem Prod.fst hmem
    have hout1 := support_simulateQ_run'_subset _ _ _ hrun'
    exact hforge _ (msg, raw)
      (SignatureAlg.Wire.fst_mem_support_runWithSigningOracle _ _ _ _ hout1)
  simp only [simulateQ_pure, StateT.run_pure, map_pure, bind_pure_comp,
    UnforgeableTranscript.wins_eq_true_iff]
  by_cases hf : msg ∈ log.map (fun e => e.1)
  · refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_not _ _ ?_)) zero_le
    rintro z ⟨h1, -⟩
    exact h1 hf
  · have hv := verify_le_wire a.1 a.2 hmsg raw st'
    refine le_trans (prEvent_mono _ _ (fun z => z.1 = true) ?_) (le_trans hv
      (prEvent_mono _ _ _ ?_))
    · rintro z ⟨-, h2⟩
      exact h2
    · intro z hz
      exact ⟨hf, hz⟩

end Wallet.Tx.Auth

#print axioms Wallet.Tx.Auth.verify_le_wire
#print axioms Wallet.Tx.Auth.rwso_RO_eq_stdDet
#print axioms Wallet.Tx.Auth.exec_le_stdDet
