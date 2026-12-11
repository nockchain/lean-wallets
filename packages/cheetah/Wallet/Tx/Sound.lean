import Wallet.Tx.VerifyTx
import Wallet.Tx.Witness
import NockchainTx.CanonicalMetadataNormalization

set_option autoImplicit false

namespace Wallet.Tx.Sound
open Nock NockchainTx NockchainTx.Canonical.V1

section ZTreeLemmas
variable {α : Type}

theorem tapAcc_eq (t : ZTree α) : ∀ acc : List α, t.tapAcc acc = t.tapAcc [] ++ acc := by
  induction t with
  | empty => intro acc; simp [ZTree.tapAcc]
  | node v l r ihl ihr =>
    intro acc
    simp only [ZTree.tapAcc]
    rw [ihr (v :: l.tapAcc acc), ihr (v :: l.tapAcc []), ihl acc]
    simp

theorem tap_node (v : α) (l r : ZTree α) :
    (ZTree.node v l r).tap = r.tap ++ v :: l.tap := by
  simp only [ZTree.tap, ZTree.tapAcc]
  rw [tapAcc_eq r (v :: l.tapAcc [])]

theorem hasKey_iff_mem_tap (vn : α → Noun) (k : Noun) (t : ZTree α) :
    ZTree.HasKey vn k t ↔ k ∈ t.tap.map vn := by
  induction t with
  | empty => simp [ZTree.HasKey, ZTree.tap, ZTree.tapAcc]
  | node v l r ihl ihr =>
    rw [tap_node]
    simp only [ZTree.HasKey, ihl, ihr, List.map_append, List.map_cons, List.mem_append,
      List.mem_cons]
    tauto

theorem strictGor_ne (a b : Noun)
    (h : strictOrder? NockchainTx.Tip5.gorTip? a b = some true) : a ≠ b := by
  intro e; subst e; exact strictGor_asymm a a h h

theorem validTreap_keys_nodup (vn : α → Noun) (t : ZTree α) (hv : ZTree.ValidTreap vn t) :
    (t.tap.map vn).Nodup := by
  induction t with
  | empty => simp [ZTree.tap, ZTree.tapAcc]
  | node v l r ihl ihr =>
    obtain ⟨vl, vr, ls, rs, -, -⟩ := hv
    rw [tap_node]
    simp only [List.map_append, List.map_cons]
    rw [List.nodup_append, List.nodup_cons]
    refine ⟨ihr vr, ⟨?_, ihl vl⟩, ?_⟩
    · intro hm
      exact strictGor_ne _ _ (ls ((hasKey_iff_mem_tap vn _ l).2 hm)) rfl
    · intro a ha b hb e
      subst e
      rcases List.mem_cons.1 hb with e | hb
      · exact strictGor_ne _ _ (rs ((hasKey_iff_mem_tap vn _ r).2 ha)) e.symm
      · exact strictGor_asymm _ _
          (strictGor_trans _ _ _ (ls ((hasKey_iff_mem_tap vn _ l).2 hb))
            (rs ((hasKey_iff_mem_tap vn _ r).2 ha)))
          (strictGor_trans _ _ _ (ls ((hasKey_iff_mem_tap vn _ l).2 hb))
            (rs ((hasKey_iff_mem_tap vn _ r).2 ha)))


theorem zTree?_node_inv (pl : Noun → Option α) (noun : Noun) (v : α) (L R : ZTree α)
    (h : zTree? pl noun = some (.node v L R)) :
    ∃ p l r, noun = .cell p (.cell l r) ∧ pl p = some v ∧ zTree? pl l = some L ∧
      zTree? pl r = some R := by
  cases noun with
  | atom n => cases n <;> simp [zTree?] at h
  | cell p t =>
    cases t with
    | atom n => simp [zTree?] at h
    | cell l r =>
      cases hp : pl p with
      | none => simp [zTree?, hp] at h
      | some a =>
        cases hl : zTree? pl l with
        | none => simp [zTree?, hp, hl] at h
        | some l1 =>
          cases hr : zTree? pl r with
          | none => simp [zTree?, hp, hl, hr] at h
          | some r1 =>
            simp [zTree?, hp, hl, hr] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨p, l, r, rfl, hp, hl, hr⟩

theorem zTree?_empty_inv (pl : Noun → Option α) (noun : Noun)
    (h : zTree? pl noun = some .empty) : noun = .atom 0 := by
  cases noun with
  | atom n => cases n <;> simp [zTree?] at h ⊢
  | cell p t =>
    cases t with
    | atom n => simp [zTree?] at h
    | cell l r =>
      cases hp : pl p with
      | none => simp [zTree?, hp] at h
      | some a =>
        cases hl : zTree? pl l with
        | none => simp [zTree?, hp, hl] at h
        | some l1 =>
          cases hr : zTree? pl r with
          | none => simp [zTree?, hp, hl, hr] at h
          | some r1 => simp [zTree?, hp, hl, hr] at h

/-- Root key of a decoded child. -/
theorem rootKey_eq {pl : Noun → Option α} {keyF : α → Noun}
    (H : ∀ p a, pl p = some a → ∃ k w, p = .cell k w ∧ keyF a = k)
    (l : Noun) (L : ZTree α) (hl : zTree? pl l = some L) :
    zTreeRootKey? zMapKeyNoun? l = zTreeRootKey? some (L.toNoun keyF) := by
  cases L with
  | empty => rw [zTree?_empty_inv pl l hl]; simp [zTreeRootKey?, ZTree.toNoun]
  | node q L1 R1 =>
    obtain ⟨p, l1, r1, rfl, hp, -, -⟩ := zTree?_node_inv pl l q L1 R1 hl
    obtain ⟨k, w, rfl, hk⟩ := H p q hp
    simp [zTreeRootKey?, ZTree.toNoun, zMapKeyNoun?, hk]

theorem strip_apt {pl : Noun → Option α} {keyF : α → Noun}
    (H : ∀ p a, pl p = some a → ∃ k w, p = .cell k w ∧ keyF a = k)
    (T : ZTree α) : ∀ (noun : Noun) (lo up : Option Noun), zTree? pl noun = some T →
      zTreeAptBounds? zMapKeyNoun? lo up noun = zTreeAptBounds? some lo up (T.toNoun keyF) := by
  induction T with
  | empty =>
    intro noun lo up h
    rw [zTree?_empty_inv pl noun h]
    simp [zTreeAptBounds?, ZTree.toNoun]
  | node v L R ihl ihr =>
    intro noun lo up h
    obtain ⟨p, l, r, rfl, hp, hl, hr⟩ := zTree?_node_inv pl noun v L R h
    obtain ⟨k, w, rfl, hk⟩ := H p v hp
    have e1 := rootKey_eq H l L hl
    have e2 := rootKey_eq H r R hr
    conv_lhs => unfold zTreeAptBounds?
    conv_rhs => unfold ZTree.toNoun; unfold zTreeAptBounds?
    simp only [zMapKeyNoun?, hk, e1, e2, ihl l _ _ hl, ihr r _ _ hr]

end ZTreeLemmas

theorem zMapApt?_validTreap {κ υ : Type} (key? : Noun → Option κ) (value? : Noun → Option υ)
    (keyNoun : κ → Noun) (hk : ∀ n k, key? n = some k → keyNoun k = n) (noun : Noun)
    (T : ZMap κ υ) (dec : zMapApt? key? value? noun = some T) :
    ZTree.ValidTreap (fun e : κ × υ => keyNoun e.1) T := by
  have apt := zMapApt?_sound key? value? noun T dec
  have st : zMap? key? value? noun = some T := by
    simp [zMapApt?, apt] at dec; exact dec
  unfold zMap? at st
  have H : ∀ p a, (fun payload : Noun => match payload with
      | .cell key value => (do let k ← key? key; let v ← value? value; pure (k, v) : Option (κ × υ))
      | _ => none) p = some a → ∃ k w, p = .cell k w ∧ (fun e : κ × υ => keyNoun e.1) a = k := by
    intro p a h
    cases p with
    | atom n => simp at h
    | cell k w =>
      cases hk1 : key? k with
      | none => simp [hk1] at h
      | some k1 =>
        cases hv1 : value? w with
        | none => simp [hk1, hv1] at h
        | some v1 =>
          simp [hk1, hv1] at h
          subst h
          exact ⟨k, w, rfl, hk _ _ hk1⟩
  have e := strip_apt H T noun none none st
  refine (ZTree.zTreeApt?_toNoun_eq_true_iff_validTreap _ T).1 ?_
  show zTreeAptBounds? some none none _ = some true
  rw [← e]; exact apt

theorem pkhSignature_keys_nodup (noun : Noun) (S : PkhSignature)
    (dec : pkhSignature? noun = some S) : (S.tap.map Prod.fst).Nodup := by
  have hv := zMapApt?_validTreap digest? pkhSignatureValue? digestNoun digest?_canonical noun S dec
  have := validTreap_keys_nodup _ S hv
  have h2 : ((S.tap.map Prod.fst).map digestNoun).Nodup := by
    simpa [List.map_map, Function.comp_def] using this
  exact List.Nodup.of_map digestNoun h2


/-! ## `verifyTx_pkh_authorized` -/

/-- Fund or ordinary lock: acceptance includes the spend condition's primitives. -/
theorem lock_prims (ops : V1.LockOperations) (root : V1.Digest) (ctx : V1.LockContext)
    (h : ctx.satisfied ops root = true) : ctx.witness.spendCondition.satisfied ops ctx = true := by
  unfold V1.LockContext.satisfied at h
  split_ifs at h
  · exact (Bool.and_eq_true_iff.mp h).2
  · exact (Bool.and_eq_true_iff.mp h).2

theorem accepted_witness_lock {c : TxCtx} {tx : V1.RawTx} (h : Valid c tx)
    (sp : V1.Spend) (hmem : sp ∈ tx.spends) (w : V1.Witness)
    (hauth : sp.authorization = .witness w) :
    ∃ n, c.semNotes.lookup sp.input = some n ∧
      V1.lockSatisfied (ed1Params c) c.height n sp w = true := by
  have hsp := V1.validateContext_ok_spend _ _ tx sp hmem h.1.2.2.1
  unfold V1.validateSpend at hsp
  cases hl : c.semNotes.lookup sp.input with
  | none => simp [hl] at hsp
  | some n =>
    refine ⟨n, rfl, ?_⟩
    cases hk : n.kind with
    | legacy lock => simp [hl, hk, hauth] at hsp
    | witness =>
      simp only [hl, hk, hauth] at hsp
      split at hsp
      · simp at hsp
      · split at hsp
        · simp at hsp
        · rename_i _ h2
          simpa using h2

theorem accepted_pkh_check {c : TxCtx} {tx : V1.RawTx} (h : Valid c tx)
    (sp : V1.Spend) (hmem : sp ∈ tx.spends) (w : V1.Witness)
    (hauth : sp.authorization = .witness w) (pol : V1.Pkh)
    (hpol : V1.LockPrimitive.pkh pol ∈ w.spendCondition) :
    Cheetah.check pol (sigHashSem sp) w.pkhSignature = true := by
  obtain ⟨n, -, hl⟩ := accepted_witness_lock h sp hmem w hauth
  have hp := lock_prims _ _ _ hl
  have := List.all_eq_true.mp hp _ hpol
  exact this


/-- **`verifyTx_pkh_authorized`**.

When the function `verifyTx` accepts `(c, tx)`, then for every witness spend `sp` and every
`%pkh` policy `pol` in its revealed spend condition there is a list `es` of EXACTLY `pol.threshold`
(`check:pkh` demands `m`, not at least `m`) entries `(pubkey hash, pk, c, s)` with pairwise distinct hashes,
each hash in the policy's hash set, equal to the Tip5 hash of the entry's key, with `PkValid pk`
(on-curve, finite, in `<G>`: CONCLUDED from `verifyStrict`) and a signature that passes
`verifyStrict` on the limbs of `sigHashSem sp`.

LIMIT (m = 0): when `pol.threshold = 0` the conclusion is trivial (`es = []`).  In the model
(`Cheetah.checkTyped_zero_empty`) a `%pkh` with threshold 0 is satisfied with no signature.
LIMIT: `sigHashSem` is the semantic re-canonicalisation of the seeds; that it is the digest the chain signs
is `sigHashSem_agree` (conditions stated there).  LIMIT: ledger-relative, see `Valid`. -/
theorem verifyTx_pkh_authorized {c : TxCtx} {tx : V1.RawTx} (h : verifyTx c tx = true) :
    ∀ sp ∈ tx.spends, ∀ w, sp.authorization = .witness w →
      ∀ pol, V1.LockPrimitive.pkh pol ∈ w.spendCondition →
        ∃ es : List (V1.Digest × Wallet.Cheetah.Pt × Nat × Nat),
          es.length = pol.threshold ∧ (es.map (·.1)).Nodup ∧
          ∀ e ∈ es, e.1 ∈ pol.hashes.tap ∧
            e.1 = Cheetah.pubkeyHash (Wallet.Bridge.convPt e.2.1) ∧ PkValid e.2.1 ∧
            Wallet.Cheetah.Schnorr.verifyStrict e.2.1 (sigHashSem sp).limbs e.2.2.1 e.2.2.2 = true := by
  intro sp hmem w hauth pol hpol
  have hchk := accepted_pkh_check (verifyTx_valid h) sp hmem w hauth pol hpol
  cases hS : Canonical.V1.pkhSignature? w.pkhSignature with
  | none => simp [Cheetah.check, hS] at hchk
  | some S =>
    simp only [Cheetah.check, hS] at hchk
    obtain ⟨-, hlen, hperm, hmatch, -⟩ := (Cheetah.checkTyped_eq_true_iff _ _ _).1 hchk
    refine ⟨(Cheetah.pkhEntries S).map fun e =>
      (e.1, ptOfPubkey e.2.pubkey, Cheetah.t8ToScalar e.2.signature.chal,
        Cheetah.t8ToScalar e.2.signature.sig), ?_, ?_, ?_⟩
    · simpa using hlen
    · have := pkhSignature_keys_nodup _ S hS
      simpa [List.map_map, Function.comp_def, Cheetah.pkhEntries] using this
    · intro e he
      obtain ⟨en, hen, rfl⟩ := List.mem_map.1 he
      have hj : jobOf (sigHashSem sp).limbs en.2.pubkey en.2.signature ∈ sigJobs c tx := by
        refine mem_sigJobs.2 ⟨sp, hmem, ?_⟩
        simp only [spendJobs, hauth, hS]
        exact List.mem_map.2 ⟨en, hen, rfl⟩
      have h1 := verifyTx_pk_valid h _ hj
      have h2 := verifyTx_strict h _ hj
      simp only [jobOf] at h1 h2
      refine ⟨?_, ?_, h1, h2⟩
      · have := List.all_eq_true.mp hperm en hen
        simpa using this
      · have := List.all_eq_true.mp hmatch en hen
        have h2 : Cheetah.pubkeyHash en.2.pubkey = en.1 := by simpa using this
        simp only [convPt_ptOfPubkey]
        exact h2.symm


/-! ## `sigHashSem` is the chain's sig-hash -/

/-- What the semantic round trip needs of one canonical seed: its note-data z-map is a valid treap with
unique, field-bounded keys. -/
def SeedOK (seed : Canonical.V1.Seed) : Prop :=
  ZTree.ValidTreap (fun e : Nat × Noun => Noun.atom e.1) seed.noteData ∧
  (noteDataToSemantic seed.noteData).keys.Nodup ∧
  ∀ e ∈ noteDataToSemantic seed.noteData, e.key < NockchainTx.Tip5.prime

theorem seed_roundtrip (seed : Canonical.V1.Seed) (h : SeedOK seed) :
    Tip5Tx.seedFromSemantic? (seedToSemantic seed) = some seed := by
  have := Tip5Tx.noteDataFromSemantic?_roundtrip seed.noteData h.1 h.2.1 h.2.2
  cases seed
  simp only [Tip5Tx.seedFromSemantic?, seedToSemantic] at this ⊢
  simp [this]

theorem mapM_roundtrip (l : List Canonical.V1.Seed) (h : ∀ s ∈ l, SeedOK s) :
    (l.map seedToSemantic).mapM Tip5Tx.seedFromSemantic? = some l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.mapM_cons, seed_roundtrip a (h a (List.mem_cons_self ..))]
    rw [ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]
    rfl

theorem seedsCanonical?_eq (S : Canonical.V1.Seeds) (hS : ZTree.ValidTreap seedNoun S)
    (hok : ∀ s ∈ S.tap, SeedOK s) (r : Canonical.V1.Seeds)
    (hr : seedsCanonical? (S.tap.map seedToSemantic) = some r) : r = S := by
  unfold seedsCanonical? at hr
  rw [mapM_roundtrip _ hok] at hr
  have hr : ZTree.gasSet? seedNoun .empty S.tap = some r := by simpa using hr
  exact ZTree.ValidTreap.eq_of_hasKey_iff seedNoun seedNoun_injective r S
    (ZTree.gasSet?_empty_validTreap seedNoun _ r hr) hS
    (fun k => by
      rw [ZTree.gasSet?_empty_hasKey seedNoun _ k r hr, hasKey_iff_mem_tap])

/-- The semantic sig-hash of the projection of a canonical `%1` spend is the chain's `sig-hash:spend-1`. -/
theorem sigHashSem_agree {input : V1.Name} {sp : Canonical.V1.Spend1} {s : V1.Spend}
    (hs : spendToSemantic? input (.witness sp) = some s)
    (hS : ZTree.ValidTreap seedNoun sp.seeds) (hok : ∀ x ∈ sp.seeds.tap, SeedOK x)
    (hdef : (sigHashSem? s).isSome = true) :
    sigHashSem? s = Tip5Tx.spend1SignatureDigest? sp := by
  have hsf : s.seeds = sp.seeds.tap.map seedToSemantic ∧ s.fee = sp.fee := by
    cases hw : witnessToSemantic? sp.witness with
    | none => simp [spendToSemantic?, hw] at hs
    | some wt =>
      simp [spendToSemantic?, hw] at hs
      subst hs
      exact ⟨rfl, rfl⟩
  unfold sigHashSem? at hdef ⊢
  obtain ⟨hs1, hs2⟩ := hsf
  rw [hs1, hs2] at hdef ⊢
  cases hc : seedsCanonical? (sp.seeds.tap.map seedToSemantic) with
  | none => simp [hc] at hdef
  | some r =>
    rw [seedsCanonical?_eq _ hS hok r hc]
    cases sp
    rfl

/-! ## When do the `SeedOK` conditions hold?

* `ValidTreap` of the seed z-set and of every note-data z-map, and key-uniqueness: guaranteed by the
  decoder (`spend1?_seedsOK`), via the strict `apt` check.
* Key bound `< prime`: guaranteed whenever the chain's own digest `spend1SignatureDigest?` is defined
  (`bounded_of_digest`), because the signing preimage hashes every key as a field element. -/

theorem zMapApt?_structural {κ υ : Type} (key? : Noun → Option κ) (value? : Noun → Option υ)
    (noun : Noun) (T : ZMap κ υ) (dec : zMapApt? key? value? noun = some T) :
    zMap? key? value? noun = some T := by
  have apt := zMapApt?_sound key? value? noun T dec
  simp [zMapApt?, apt] at dec; exact dec

theorem noteData?_canonical (n : Noun) (nd : NoteData) (h : noteData? n = some nd) :
    noteDataNoun nd = n := by
  have st := zMapApt?_structural _ _ _ _ h
  unfold zMap? at st
  unfold noteDataNoun
  refine ZTree.toNoun_of_decode _ _ ?_ n nd st
  intro p a hp
  cases p with
  | atom k => simp at hp
  | cell k w =>
    cases hk : atom? k with
    | none => simp [hk] at hp
    | some k1 =>
      simp [hk] at hp
      subst hp
      cases k with
      | atom k2 => simp [atom?] at hk; subst hk; rfl
      | cell _ _ => simp [atom?] at hk

theorem optionalSource_canonical (n : Noun) (o : Option V1.Source) (h : unit? source? n = some o) :
    optionalSourceNoun o = n := by
  cases n with
  | atom k => cases k <;> simp [unit?] at h <;> subst h <;> rfl
  | cell a b =>
    cases a with
    | cell _ _ => simp [unit?] at h
    | atom k =>
      cases k with
      | succ _ => simp [unit?] at h
      | zero =>
        cases hs : source? b with
        | none => simp [unit?, hs] at h
        | some s =>
          simp [unit?, hs] at h
          subst h
          cases b with
          | atom _ => simp [source?] at hs
          | cell hh bb =>
            cases hd : digest? hh with
            | none => simp [source?, hd] at hs
            | some dd =>
              cases hb : hoonBool? bb with
              | none => simp [source?, hd, hb] at hs
              | some bv =>
                simp [source?, hd, hb] at hs
                subst hs
                cases bb with
                | atom m =>
                  cases m with
                  | zero => simp [hoonBool?] at hb; subst hb; simp [optionalSourceNoun, sourceNoun, digest?_canonical _ _ hd]
                  | succ m' =>
                    cases m' with
                    | zero => simp [hoonBool?] at hb; subst hb; simp [optionalSourceNoun, sourceNoun, digest?_canonical _ _ hd]
                    | succ _ => simp [hoonBool?] at hb
                | cell _ _ => simp [hoonBool?] at hb

theorem seed?_canonical (n : Noun) (seed : Seed) (h : seed? n = some seed) : seedNoun seed = n := by
  cases n with
  | atom _ => simp [seed?] at h
  | cell os t1 =>
    cases t1 with
    | atom _ => simp [seed?] at h
    | cell lr t2 =>
      cases t2 with
      | atom _ => simp [seed?] at h
      | cell nd t3 =>
        cases t3 with
        | atom _ => simp [seed?] at h
        | cell g pr =>
          cases g with
          | cell _ _ => simp [seed?] at h
          | atom g0 =>
            cases ho : unit? source? os with
            | none => simp [seed?, ho] at h
            | some o =>
              cases hl : digest? lr with
              | none => simp [seed?, ho, hl] at h
              | some l =>
                cases hd : noteData? nd with
                | none => simp [seed?, ho, hl, hd] at h
                | some d =>
                  cases hp : digest? pr with
                  | none => simp [seed?, ho, hl, hd, hp] at h
                  | some p =>
                    simp [seed?, ho, hl, hd, hp] at h
                    subst h
                    simp [seedNoun, optionalSource_canonical _ _ ho, digest?_canonical _ _ hl,
                      noteData?_canonical _ _ hd, digest?_canonical _ _ hp]

theorem zTree?_mem_tap {α : Type} (pl : Noun → Option α) (T : ZTree α) :
    ∀ (noun : Noun), zTree? pl noun = some T → ∀ x ∈ T.tap, ∃ p, pl p = some x := by
  induction T with
  | empty => intro noun _ x hx; simp [ZTree.tap, ZTree.tapAcc] at hx
  | node v L R ihl ihr =>
    intro noun h x hx
    obtain ⟨p, l, r, rfl, hp, hl, hr⟩ := zTree?_node_inv pl noun v L R h
    rw [tap_node] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ihr r hr x hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨p, hp⟩
      · exact ihl l hl x hx

theorem noteData_ok_of_decode (n : Noun) (nd : NoteData) (h : noteData? n = some nd) :
    ZTree.ValidTreap (fun e : Nat × Noun => Noun.atom e.1) nd ∧
      (noteDataToSemantic nd).keys.Nodup := by
  have hv := zMapApt?_validTreap atom? some (fun k => Noun.atom k)
    (fun n k hk => by cases n <;> simp_all [atom?]) n nd h
  refine ⟨hv, ?_⟩
  have := validTreap_keys_nodup _ nd hv
  have h2 : ((nd.tap.map Prod.fst).map Noun.atom).Nodup := by
    simpa [List.map_map, Function.comp_def] using this
  have h3 := List.Nodup.of_map Noun.atom h2
  simpa [noteDataToSemantic, V1.NoteData.keys, List.map_map, Function.comp_def] using h3

/-- Decoder guarantee: a decoded `%1` spend's seed z-set is a valid treap and every seed's note-data is a
valid treap with unique keys. -/
theorem spend1?_seedsOK (n : Noun) (sp : Spend1) (h : spend1? n = some sp) :
    ZTree.ValidTreap seedNoun sp.seeds ∧
      ∀ x ∈ sp.seeds.tap, ZTree.ValidTreap (fun e : Nat × Noun => Noun.atom e.1) x.noteData ∧
        (noteDataToSemantic x.noteData).keys.Nodup := by
  cases n with
  | atom _ => simp [spend1?] at h
  | cell wn t =>
    cases t with
    | atom _ => simp [spend1?] at h
    | cell sn t2 =>
      cases t2 with
      | cell _ _ => simp [spend1?] at h
      | atom fee =>
        cases hw : witness? wn with
        | none => simp [spend1?, hw] at h
        | some w =>
        cases hS : seeds? sn with
        | none => simp [spend1?, hw, hS] at h
        | some S =>
        simp [spend1?, hw, hS] at h
        subst h
        have dec : zSetApt? seed? sn = some S := hS
        refine ⟨ZTree.zSetApt?_validTreap seed? seedNoun seed?_canonical sn S dec, ?_⟩
        intro x hx
        have st : zTree? seed? sn = some S := by
          have apt := zSetApt?_sound seed? sn S dec
          simp [zSetApt?, zSet?, apt] at dec; exact dec
        obtain ⟨p, hp⟩ := zTree?_mem_tap seed? S sn st x hx
        cases p with
        | atom _ => simp [seed?] at hp
        | cell os t1 =>
          cases t1 with
          | atom _ => simp [seed?] at hp
          | cell lr t2 =>
            cases t2 with
            | atom _ => simp [seed?] at hp
            | cell nd t3 =>
              cases t3 with
              | atom _ => simp [seed?] at hp
              | cell g pr =>
                cases g with
                | cell _ _ => simp [seed?] at hp
                | atom g0 =>
                  cases ho : unit? source? os with
                  | none => simp [seed?, ho] at hp
                  | some o =>
                    cases hl : digest? lr with
                    | none => simp [seed?, ho, hl] at hp
                    | some l =>
                      cases hd : noteData? nd with
                      | none => simp [seed?, ho, hl, hd] at hp
                      | some d =>
                        cases hp2 : digest? pr with
                        | none => simp [seed?, ho, hl, hd, hp2] at hp
                        | some p2 =>
                          simp [seed?, ho, hl, hd, hp2] at hp
                          subst hp
                          exact noteData_ok_of_decode _ _ hd

theorem noteDataHashable_based_keys (nd : NoteData) (h : (Tip5Tx.noteDataHashable nd).based = true) :
    ∀ e ∈ nd.tap, e.1 < NockchainTx.Tip5.prime := by
  induction nd with
  | empty => intro e he; simp [ZTree.tap, ZTree.tapAcc] at he
  | node v l r ihl ihr =>
    intro e he
    obtain ⟨k, val⟩ := v
    simp only [Tip5Tx.noteDataHashable, NockchainTx.Tip5.Hashable.tuple, NockchainTx.Tip5.Hashable.based, Bool.and_eq_true] at h
    obtain ⟨⟨hk, -⟩, hl, hr⟩ := h
    rw [tap_node] at he
    rcases List.mem_append.1 he with he | he
    · exact ihr hr e he
    · rcases List.mem_cons.1 he with rfl | he
      · have := hk
        simp [NockchainTx.Tip5.nounHashInputBased, V1.NoteData.nounIsBased] at this
        exact this.1
      · exact ihl hl e he

theorem seedsSignatureHashable_some (S : Seeds) (H : NockchainTx.Tip5.Hashable)
    (h : Tip5Tx.seedsSignatureHashable? S = some H) :
    ∀ x ∈ S.tap, (Tip5Tx.seedSignatureHashable? x).isSome = true := by
  induction S generalizing H with
  | empty => intro x hx; simp [ZTree.tap, ZTree.tapAcc] at hx
  | node v l r ihl ihr =>
    intro x hx
    cases hv : Tip5Tx.seedSignatureHashable? v with
    | none => simp [Tip5Tx.seedsSignatureHashable?, hv] at h
    | some hv' =>
      cases hl : Tip5Tx.seedsSignatureHashable? l with
      | none => simp [Tip5Tx.seedsSignatureHashable?, hv, hl] at h
      | some hl' =>
        cases hr : Tip5Tx.seedsSignatureHashable? r with
        | none => simp [Tip5Tx.seedsSignatureHashable?, hv, hl, hr] at h
        | some hr' =>
          rw [tap_node] at hx
          rcases List.mem_append.1 hx with hx | hx
          · exact ihr hr' hr x hx
          · rcases List.mem_cons.1 hx with rfl | hx
            · simp [hv]
            · exact ihl hl' hl x hx

/-- The key bound of `SeedOK` is a consequence of the chain's own digest being defined. -/
theorem bounded_of_digest (sp : Spend1) (d : V1.Digest)
    (h : Tip5Tx.spend1SignatureDigest? sp = some d) :
    ∀ x ∈ sp.seeds.tap, ∀ e ∈ noteDataToSemantic x.noteData, e.key < NockchainTx.Tip5.prime := by
  intro x hx e he
  unfold Tip5Tx.spend1SignatureDigest? at h
  cases hs : Tip5Tx.seedsSignatureHashable? sp.seeds with
  | none => simp [hs] at h
  | some H =>
    have hx' := seedsSignatureHashable_some sp.seeds H hs x hx
    have hb : (Tip5Tx.noteDataHashable x.noteData).based = true := by
      cases hnd : (Tip5Tx.noteDataHashable x.noteData).hash? with
      | none => simp [Tip5Tx.seedSignatureHashable?, hnd] at hx'
      | some nh =>
        unfold NockchainTx.Tip5.Hashable.hash? at hnd
        split at hnd
        · assumption
        · simp at hnd
    obtain ⟨entry, hen, rfl⟩ := List.mem_map.1 he
    exact noteDataHashable_based_keys _ hb entry hen

/-- **Sig-hash agreement (decoded form).**  For a decoded `%1` spend whose projection is `s`: if the chain's own digest is
defined (`spend1SignatureDigest? sp = some d`; the chain computes it for every accepted spend) and `Valid`'s
definedness conjunct holds (`sigHashSem? s` is `some`), then `sigHashSem s = d`.  No other condition: the
`SeedOK` conditions are discharged from the decoder (`spend1?_seedsOK`) and from `d` being defined
(`bounded_of_digest`). -/
theorem sigHashSem_eq_chain {n : Noun} {input : V1.Name} {sp : Canonical.V1.Spend1} {s : V1.Spend}
    {d : V1.Digest} (hdec : spend1? n = some sp)
    (hs : spendToSemantic? input (.witness sp) = some s)
    (hd : Tip5Tx.spend1SignatureDigest? sp = some d) (hdef : (sigHashSem? s).isSome = true) :
    sigHashSem s = d := by
  obtain ⟨hv, hn⟩ := spend1?_seedsOK n sp hdec
  have hb := bounded_of_digest sp d hd
  have hok : ∀ x ∈ sp.seeds.tap, SeedOK x := fun x hx => ⟨(hn x hx).1, (hn x hx).2, hb x hx⟩
  have := sigHashSem_agree hs hv hok hdef
  rw [hd] at this
  unfold sigHashSem
  rw [this]
  rfl

/-- Legacy `%0` arm: same preimage (`spend0SignatureDigest?`), same condition. -/
theorem sigHashSem_agree_legacy {input : V1.Name} {sp : Canonical.V1.Spend0} {s : V1.Spend}
    (hs : spendToSemantic? input (.legacy sp) = some s)
    (hS : ZTree.ValidTreap seedNoun sp.seeds) (hok : ∀ x ∈ sp.seeds.tap, SeedOK x)
    (hdef : (sigHashSem? s).isSome = true) :
    sigHashSem? s = Tip5Tx.spend0SignatureDigest? sp := by
  have hsf : s.seeds = sp.seeds.tap.map seedToSemantic ∧ s.fee = sp.fee := by
    by_cases hb : legacySignatureBased NockchainTx.Tip5.prime sp.signature = true
    · simp [spendToSemantic?, hb] at hs
      subst hs
      exact ⟨rfl, rfl⟩
    · simp [spendToSemantic?, hb] at hs
  unfold sigHashSem? at hdef ⊢
  obtain ⟨hs1, hs2⟩ := hsf
  rw [hs1, hs2] at hdef ⊢
  cases hc : seedsCanonical? (sp.seeds.tap.map seedToSemantic) with
  | none => simp [hc] at hdef
  | some r =>
    rw [seedsCanonical?_eq _ hS hok r hc]
    cases sp
    rfl

/-! ## Vacuity and limits for `verifyTx_pkh_authorized` -/

/-- LIMIT (m = 0): at threshold 0 the conclusion is provable with no signature at all. -/
theorem pkh_conclusion_trivial_at_zero (pol : V1.Pkh) (hz : pol.threshold = 0) (sp : V1.Spend) :
    ∃ es : List (V1.Digest × Wallet.Cheetah.Pt × Nat × Nat),
      es.length = pol.threshold ∧ (es.map (·.1)).Nodup ∧
      ∀ e ∈ es, e.1 ∈ pol.hashes.tap ∧
        e.1 = Cheetah.pubkeyHash (Wallet.Bridge.convPt e.2.1) ∧ PkValid e.2.1 ∧
        Wallet.Cheetah.Schnorr.verifyStrict e.2.1 (sigHashSem sp).limbs e.2.2.1 e.2.2.2 = true :=
  ⟨[], by simp [hz], by simp, by simp⟩

/-- For `m ≥ 1` the conclusion is non-trivial: `es` is non-empty. -/
theorem pkh_conclusion_nonempty {α : Type} (es : List α) (m : Nat) (hm : 1 ≤ m) (h : es.length = m) :
    es ≠ [] := by
  intro e; subst e; simp at h; omega

/-- Kernel witness (toy parameters) that the HYPOTHESIS shape is satisfiable with an m = 1 `%pkh` lock:
the toy `%1` spend of `Wallet.Tx.Valid` has a `%pkh` of threshold 1 in its spend condition, and the reference part
and overlay hold for it (`toy_refValid`, `toy_overlay`).  The signature side cannot be a kernel witness
(real Tip5 and Cheetah scalar multiplication); see the executed corpus guards below. -/
theorem toy_pkh_m1 :
    ∃ w, toySpend.authorization = .witness w ∧ ∃ pol : V1.Pkh,
      V1.LockPrimitive.pkh pol ∈ w.spendCondition ∧ pol.threshold = 1 :=
  ⟨_, rfl, ⟨1, .empty⟩, by simp [toySpend, V1.Witness.empty], rfl⟩

/-- (executed, not kernel-checked) per decoded corpus row: for every witness spend and `%pkh` primitive,
`(threshold, number of entries in the revealed signature map)`. -/
def pkhShape (bytes : List Nat) : List (Nat × Nat) :=
  match Witness.decodeCase bytes with
  | none => []
  | some (_, tx) => tx.spends.flatMap fun sp =>
      match sp.authorization with
      | .legacy _ => []
      | .witness w =>
          w.spendCondition.flatMap fun prim =>
            match prim with
            | .pkh pol =>
                [(pol.threshold,
                  match Canonical.V1.pkhSignature? w.pkhSignature with
                  | none => 0
                  | some S => (Cheetah.pkhEntries S).length)]
            | _ => []

#guard pkhShape Witness.bytes_h000 != [] &&
  (pkhShape Witness.bytes_h000).all fun (m, k) => 1 ≤ m && m == k
#guard Witness.run verifyTx Witness.bytes_h000 == true

/-- (executed) sig-hash agreement on the corpus: for every `%1` / `%0` spend of the decoded raw tx, the semantic
sig-hash equals the chain digest and is defined. -/
def r4Check (bytes : List Nat) : List Bool :=
  match Nock.Jam.cueBytes bytes with
  | .ok (.cell raw _) =>
    match rawTx? raw with
    | none => []
    | some r => r.spends.tap.map fun (input, spend) =>
        match spendToSemantic? input spend with
        | none => false
        | some s =>
          match spend with
          | .witness sp => (sigHashSem? s).isSome && sigHashSem? s == Tip5Tx.spend1SignatureDigest? sp
          | .legacy sp => (sigHashSem? s).isSome && sigHashSem? s == Tip5Tx.spend0SignatureDigest? sp
  | _ => []

#guard r4Check Witness.bytes_h000 != [] && (r4Check Witness.bytes_h000).all id
#guard r4Check Witness.bytes_h003 != [] && (r4Check Witness.bytes_h003).all id
#guard r4Check Witness.bytes_h004 != [] && (r4Check Witness.bytes_h004).all id
#guard r4Check Witness.bytes_h008 != [] && (r4Check Witness.bytes_h008).all id

end Wallet.Tx.Sound
