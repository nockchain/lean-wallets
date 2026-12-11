import Wallet.Tx.Exec.VerifyTx
import Wallet.Tx.Valid
import Wallet.Torsion.Torsion

set_option autoImplicit false

/-! # `verifyTx` = `Valid` + `verifyStrict` on every signature job

`sigJobs c tx` lists, for every spend of `tx`, each `(pk, message limbs, c, s)` that the chain
batch-verifies (`verify-signatures:spend-1` on the `%1` pkh witness map, `verify-signatures:spend-0` on the
legacy signature map; `%0` is included).  The message is the spend's sig-hash (`Wallet.Tx.sigHashSem`),
`c`/`s` are the reference `t8ToScalar` of the two `Belt8`s, `pk` is the reference `SchnorrPubkey` as a `Wallet.Cheetah.Pt`.
A noun that fails to decode contributes no job (then `validB` is already false: `checkSignatures = false`).

`verifyTx` then additionally runs `verifyStrict` (on-curve, `pk ∈ ⟨G⟩`, `R ≠ id`) on every job.  The pk
conclusions of `verifyTx_pk_valid` are therefore CONCLUDED from the checks of `verifyStrict`, not assumed.

## LIMIT / vacuity
Non-vacuity of `verifyTx c tx = true` for the concrete `ed1Params` is EXECUTED only, not kernel-checked: the
corpus witnesses `#guard Witness.run verifyTx Witness.bytes_h000 == true` (Wallet/Tx/Sound.lean:667) and the
`#guard`s of Wallet/Tx/Sound.lean:685, plus the
generic `verifyWithB` form proved non-vacuous at toy
parameters by `toy_verify_parts` (:144 below).  There is no kernel witness that `Valid` holds at the concrete
parameters, so the `verifyTx_*` theorems are CONDITIONALLY non-vacuous (given a passing input).  `sigJobs = []` is
possible (`%tim` locks, 0-of-n `%pkh`), then the signature conjuncts are empty (correct semantics). -/

namespace Wallet.Tx
open NockchainTx

/-! ## Converters from the reference types -/

theorem conv_f6OfBelt (b : NockchainTx.Cheetah.F6) : Wallet.Bridge.conv (f6OfBelt b) = b := by
  cases b; rfl

theorem convPt_ptOfPubkey (k : NockchainTx.Cheetah.AffinePoint) :
    Wallet.Bridge.convPt (ptOfPubkey k) = k := by
  cases k with
  | mk x y i => simp only [ptOfPubkey, Wallet.Bridge.convPt, conv_f6OfBelt]

theorem ptOfPubkey_convPt (P : Wallet.Cheetah.Pt) : ptOfPubkey (Wallet.Bridge.convPt P) = P := by
  cases P with
  | mk x y i => cases x; cases y; rfl

theorem ptOfPubkey_injective : Function.Injective ptOfPubkey := fun a b h => by
  rw [← convPt_ptOfPubkey a, ← convPt_ptOfPubkey b, h]

/-! ## Signature jobs -/

theorem mem_sigJobs {c : TxCtx} {tx : V1.RawTx} {j : Job} :
    j ∈ sigJobs c tx ↔ ∃ sp ∈ tx.spends, j ∈ spendJobs sp := by
  simp [sigJobs, List.mem_flatMap]

/-! ## `verifyTx` (generic over the parameters, then instantiated) -/

theorem verifyTx_eq (c : TxCtx) (tx : V1.RawTx) : verifyTx c tx = verifyWithB (ed1Params c) c tx := rfl

theorem verifyWithB_valid {P : V1.Parameters} {c : TxCtx} {tx : V1.RawTx}
    (h : verifyWithB P c tx = true) : ValidWith P c tx :=
  (validWithB_iff P c tx).mp (Bool.and_eq_true_iff.mp h).1

theorem verifyTx_valid {c : TxCtx} {tx : V1.RawTx} (h : verifyTx c tx = true) : Valid c tx :=
  (validB_iff c tx).mp (Bool.and_eq_true_iff.mp h).1

theorem verifyTx_strict {c : TxCtx} {tx : V1.RawTx} (h : verifyTx c tx = true) :
    ∀ j ∈ sigJobs c tx, Wallet.Cheetah.Schnorr.verifyStrict j.1 j.2.1 j.2.2.1 j.2.2.2 = true := by
  intro j hj
  have := (Bool.and_eq_true_iff.mp h).2
  exact List.all_eq_true.mp this j hj

/-! ## Consequences of `verifyStrict` on the jobs -/

/-- Public-key validity as `verifyStrict` gets it: canonical limbs, on the curve, finite, in `⟨G⟩`. -/
def PkValid (pk : Wallet.Cheetah.Pt) : Prop :=
  Wallet.Cheetah.Schnorr.basedPt pk = true ∧ Wallet.Cheetah.Curve.onCurve pk = true ∧ pk.inf = false ∧
    Wallet.Bridge.toPoint pk ≠ 0 ∧
    Wallet.Bridge.toPoint pk ∈ AddSubgroup.zmultiples NockchainTx.Cheetah.generatorCurvePoint

theorem verifyStrict_pkValid {pk : Wallet.Cheetah.Pt} {m : List Nat} {c s : Nat}
    (hv : Wallet.Cheetah.Schnorr.verifyStrict pk m c s = true) : PkValid pk := by
  have h := hv
  simp only [Wallet.Cheetah.Schnorr.verifyStrict, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hb, ho⟩, hi⟩, _⟩, _⟩, _⟩ := h
  exact ⟨hb, ho, hi, (Wallet.Canon.verifyStrict_sound' hv).2.1, Wallet.Torsion.verifyStrict_pk_mem_G hv⟩

/-- `verifyTx` CONCLUDES that every signing key is valid (on-curve, finite, in `⟨G⟩`), via `verifyStrict`. -/
theorem verifyTx_pk_valid {c : TxCtx} {tx : V1.RawTx} (h : verifyTx c tx = true) :
    ∀ j ∈ sigJobs c tx, PkValid j.1 :=
  fun j hj => verifyStrict_pkValid (verifyTx_strict h j hj)

/-- The G-form Schnorr equation (conclusion of `Wallet.Torsion.verifyStrict_sound_G''`), with `hG` an
existential witness so that it is a closed `Prop`. -/
def SchnorrG (pk : Wallet.Cheetah.Pt) (m : List Nat) (c s : Nat) : Prop :=
  ∃ hG : Wallet.Bridge.toPoint pk ∈ AddSubgroup.zmultiples NockchainTx.Cheetah.generatorCurvePoint,
    ∃ r : Wallet.Instance.G, (r : NockchainTx.Cheetah.CheetahCurveAffine.Point) =
        Wallet.Bridge.toPoint (Wallet.Cheetah.Schnorr.recomputeR pk c s) ∧ r ≠ 0 ∧
      (s : ZMod Wallet.Cheetah.Curve.n) • Wallet.Instance.g =
        r + (c : ZMod Wallet.Cheetah.Curve.n) •
          (⟨Wallet.Bridge.toPoint pk, hG⟩ : Wallet.Instance.G) ∧
      c = Wallet.Cheetah.Schnorr.truncGOrder (Wallet.Tip5.hashVarlen
        ((Wallet.Instance.ptLimbs r).map Fin.val ++
          (Wallet.Instance.ptLimbs ⟨Wallet.Bridge.toPoint pk, hG⟩).map Fin.val ++ m))

theorem verifyStrict_schnorrG {pk : Wallet.Cheetah.Pt} {m : List Nat} {c s : Nat}
    (hv : Wallet.Cheetah.Schnorr.verifyStrict pk m c s = true) : SchnorrG pk m c s :=
  ⟨Wallet.Torsion.verifyStrict_pk_mem_G hv, Wallet.Torsion.verifyStrict_sound_G'' hv⟩

/-- Every job of an accepted tx satisfies the G-form Schnorr equation. -/
theorem verifyTx_sigs {c : TxCtx} {tx : V1.RawTx} (h : verifyTx c tx = true) :
    ∀ j ∈ sigJobs c tx, SchnorrG j.1 j.2.1 j.2.2.1 j.2.2.2 :=
  fun j hj => verifyStrict_schnorrG (verifyTx_strict h j hj)

/-! ## Conservation (chain side, §4.2) -/

/-- Over the supplied notes: every spend names a supplied note and `gifts + fee = assets`; the (defaulting)
`totalInputAssets` sum equals gifts + fees (the first conjunct shows nothing was defaulted); and the built
outputs carry exactly the gifts. -/
theorem valid_conserves {c : TxCtx} {tx : V1.RawTx} (h : Valid c tx) :
    (∀ sp ∈ tx.spends, ∃ n, c.semNotes.lookup sp.input = some n ∧ sp.gifts + sp.fee = n.assets) ∧
    V1.totalInputAssets c.semNotes tx.spends = tx.totalGifts + tx.totalFees ∧
    V1.totalOutputAssets (V1.buildOutputs (ed1Params c) c.height tx) = tx.totalGifts := by
  have hc := h.1.2.2.1
  refine ⟨fun sp hsp => ?_, ?_, V1.buildOutputs_total_assets _ _ _⟩
  · have := V1.validateContext_ok_spend (ed1Params c) ⟨c.semNotes, c.height, 0⟩ tx sp hsp hc
    obtain ⟨n, hn, hv⟩ := V1.validateSpend_ok_conserves_value _ _ _ _ this
    exact ⟨n, hn, hv⟩
  · exact V1.validateContext_ok_conserves_total _ ⟨c.semNotes, c.height, 0⟩ tx hc

theorem verifyTx_conserves {c : TxCtx} {tx : V1.RawTx} (h : verifyTx c tx = true) :
    (∀ sp ∈ tx.spends, ∃ n, c.semNotes.lookup sp.input = some n ∧ sp.gifts + sp.fee = n.assets) ∧
    V1.totalInputAssets c.semNotes tx.spends = tx.totalGifts + tx.totalFees ∧
    V1.totalOutputAssets (V1.buildOutputs (ed1Params c) c.height tx) = tx.totalGifts :=
  valid_conserves (verifyTx_valid h)

/-! ## Vacuity: kernel witness for the generic form (toy parameters) -/

/-- The toy `%1` spend of `Valid.lean` carries no decodable signature, so it has no jobs. -/
theorem toy_sigJobs : sigJobs toyCtx toyTx = [] := by
  simp only [sigJobs, toyTx, toySpend, List.flatMap_cons, List.flatMap_nil, List.append_nil, spendJobs]
  have : Canonical.V1.pkhSignature? (Nock.Noun.atom 0) = some .empty := by
    decide +kernel
  simp [V1.Witness.empty, this, Cheetah.pkhEntries, Canonical.V1.ZTree.tap, Canonical.V1.ZTree.tapAcc]

/-- Toy kernel witness for the generic form: the reference part and the overlay hold and there are no signature
jobs, so the signature conjunct is vacuous.  NOTE `HashesDefined toyCtx toyTx` is FALSE (the toy tx has no
canonical id under the concrete Tip5 digests), so this is NOT a `ValidWith` witness and no satisfying
`Valid` witness exists yet (see header). -/
theorem toy_verify_parts :
    refValidB V1.Examples.params toyCtx toyTx = true ∧
    toyTx.spends.all (spendOverlayB V1.Examples.params toyCtx) = true ∧
    (sigJobs toyCtx toyTx).all strictJob = true :=
  ⟨(refValidB_iff _ _ _).mpr toy_refValid,
   List.all_eq_true.mpr fun sp hsp => (spendOverlayB_iff _ _ _).mpr (toy_overlay sp hsp),
   by simp [toy_sigJobs]⟩

end Wallet.Tx

