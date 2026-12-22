---
title: "Formal Verification of Nockchain Wallet Signatures: Cheetah Schnorr and a Hash-Based Post-Quantum Spending Lock (LMS + SLH-DSA)"
---

> **Status:** Research proposal and formal-verification artifact. Neither package is deployed, integrated into a live Nockchain node, or offered as a protocol standard. **"Post-quantum"** designates the hash-based primitive class (RFC 8554 LMS and FIPS 205 SLH-DSA) only; every machine-checked security theorem in both parts assumes a **classical** adversary (no QROM claim is made).

## Overview

This report accompanies the two independently pinned Lean 4 packages under `packages/` (`leanprover/lean4:v4.35.0`) and documents every formal result, executed test, numerical evaluation, modelling assumption, and non-claim under a single auditable provenance discipline. Each part is self-contained with its own section numbering (`§n` in Part I; `Part II §n` in Part II) and its own machine-checked theorem map under `map/`.

Together, the two parts capture both halves of Nockchain's wallet signature work: formally characterizing today's deployed signature architecture while preparing the cryptographic specification and machine-checked foundations for Nockchain's upcoming post-quantum transition.

| Part | Subject | Package | Mapped theorems | Axiom rows | Security model |
|---|---|---|---|---|---|
| **Part I** | Cheetah Schnorr wallet & V1 transaction-verification stack | `packages/cheetah/` | 83 (84 indexed; 1 no-row) | 804 (720 distinct) | Classical ROM, relative to DLog |
| **Part II** | Proposed hash-based spending lock (`LMS ∨ SLH-DSA-SHA2-128s`) | `packages/pq/` | 241 (Appendix A) | 968 (912 distinct) | Classical (standard-model LMS; classical ROM SLH-DSA) |

- **Part I — Cheetah Schnorr wallet.** Formalizes the Cheetah Schnorr signature scheme and the V1 transaction-verification stack behind the extracted `wallet-verify` and `wallet-verify-tx` executables. Kernel-checked results cover an EUF-CMA reduction to discrete logarithm in the classical random-oracle model (ROM), max-ratio and Rényi loss analyses for the v1 deterministic nonce (plus an opt-in v2 two-digest variant removing the multiplicative loss), soundness and canonical parsing of the byte-level verifiers, fast-path verifier equality, per-spend sig-hash ROM collision binding, modelled BIP-39 / SLIP-10 key properties, multi-key unforgeability of the executable RO scheme on canonical five-limb messages, and functional (not timing) equality of the constant-time signer with the specification signer. Executed evidence (differential runs against the deployed Hoon engine and a Rust reimplementation, known-answer tests, `dudect` timing runs, and `valgrind` memory-taint checks) is separated from proofs and tagged `[executed]`.
- **Part II: Post-quantum spending lock (proposal).** Specifies a version-2 (`%2`) OR lock pairing a stateful **LMS** key (RFC 8554, SHA-256 N32, W4, H5 or H10) for compact routine spends with a stateless **SLH-DSA-SHA2-128s** key (FIPS 205, pure mode, empty context) for recovery after restore from a BIP-39 seed. Kernel-checked results bound the classical EUF-CMA advantage of the deployed two-branch verifier by the LMS bound plus the SLH-DSA ROM bound, equate the byte-level LMS verifier with RFC 8554 Algorithms 6a/6b and 4b, characterize the six original Lean `@[export]` ABI functions (`ABI.lean` and `SlhABI.lean`) and the nine hardened Nockchain exports (`HardenedABI.lean`, including whitelisted `verifyBip`, MA-1 gated keygen/signing/digests, slot search, tx-wide message framing, and concrete OR verification), prove canonical `pack7` `pq-bytes` bijection, prove MA-1 prefix disjointness and `nextUsableIdx` minimality/completeness, prove `hmacSha512_length = 64` (discharging `lmsKeyOf_seed`), and verify trace-level models of the signer's counter, persist-before-release, and restore-rotation discipline.

### Contents

- [Part I: Cheetah Schnorr wallet](#part-i-cheetah-schnorr-wallet-what-is-proved-and-what-is-executed) — [Tags (§0)](#0-how-to-read-this-document) · [Scope (§1)](#1-scope-and-pin) · [Headline rows (§2)](#2-headline-rows) · [Executed evidence (§3)](#3-executed-evidence) · [Limits & non-claims (§4)](#4-limits-and-non-claims) · [Theorem index (§5)](#5-theorem-index)
- [Part II: Hash-based spending lock (LMS + SLH-DSA-SHA2-128s)](#part-ii-a-hash-based-post-quantum-spending-lock-for-a-nockchain-wallet-lms-with-an-slh-dsa-sha2-128s-fallback) — Tags (§0) · Threat model (§1) · Parameters & encodings (§2) · KDF & randomiser `C` (§3) · Two-branch lock & spend rules (§4) · Security statements (§5) · Signer state (§6) · Assumptions (§7) · Limits & open items (§8) · Lean artefact (§9) · Out of scope (§10) · References (§11) · Appendix A · Appendix B
- [Build and verify](#build-and-verify) — Cross-package file comparison
- [How to verify](#how-to-verify) — Toolchain, Mathlib cache download, Lean builds, axiom-row replay, and theorem-map checks

### Claim provenance tags

Every substantive claim begins with an explicit tag defined in Part I §0 and Part II §0: `[kernel]` (checked by the Lean 4 kernel with `#print axioms` restricted to `{propext, Classical.choice, Quot.sound}`), `[kernel, in the model]`, `[kernel, by name]`, `[executed]`, `[computed]`, `[by reading]`, `[assumption]`, `[stated]`, and `[not kernel]`. **A claim without a `[kernel…]` tag is not a proof.**

### What this document is not

Neither part is a finalized protocol standard, a live deployment, or a security guarantee about an integrated node or host OS. All security bounds are classical and non-tight, with no formal bound on adversary running time. Executed tests constitute evidence on fixed inputs only. *(Note: the companion PDF `doc/CAMERA-READY.pdf` archives the initial 42-module camera-ready snapshot prior to the hardened ABI, concrete OR byte-tie, `pq-bytes` canonicality, MA-1/KDF proof extensions, and NIST ACVP SLH-DSA KAT updates recorded in this Markdown edition.)*

## Part I: Cheetah Schnorr wallet: what is proved and what is executed

Status: technical summary for outside readers, for the snapshot in `packages/cheetah/`. The Lean library formalises the Cheetah Schnorr signature and the transaction-verification stack that the two verifier binaries are extracted from. It is not a protocol standard, and it has not been run against a live node as an integrated product. The security statements are classical (classical random-oracle model where stated); no quantum-adversary claim is made.

### Abstract

- [kernel, in the model] In the classical random-oracle model (ROM), the advantage of forging a Cheetah Schnorr signature of the limb-hashing scheme is bounded in terms of the success probability of a named discrete-log (DLog) reduction in the Mathlib model of the Cheetah subgroup `G = ⟨g⟩` (`Wallet.Instance.cheetah_euf_cma`). The bound is non-tight, is relative to DLog (it is not a closed number), and says nothing about running time.
- [kernel, in the model] The deterministic nonce `r = trunc(H(pk, m, sk))` is treated in `Wallet.Instance.cheetah_det_euf_cma` and `Wallet.Instance.cheetah_det_euf_cma_closed`. The nonce map is not uniform, so the bound carries a loss factor `ρ^qS` (`ρ = 3n/p⁴ ≈ 1.441`). Under the named hypotheses `RomQueryBound`, `SignDistinct` and `qS < p⁵`, this limits the number of signatures per key to which the theorem says anything (§2.3, §4.1).
- [kernel, in the model] Multi-key unforgeability of the executable random-oracle scheme against `m+1` keys is bounded by a sum of per-key terms plus explicit slack (`Wallet.Tx.Auth.multiKey_cheetahStdRO_le`), on canonical messages only.
- [kernel, by name] The verifier functions are proved sound against the Mathlib model, and the fast byte verifier is proved equal to the specification verifier (`Wallet.Canon.verifyStrict_sound'`, `Wallet.Bytes.verifyBytes_sound`, `Wallet.Fast.SwitchProofs.verifyBytesFast_eq`).
- [executed] Byte-level agreement with the deployed Hoon reading and the Rust jet is reported on fixed corpora (verification, key vectors, signing known-answer tests). The two verifier binaries rebuild bit-identically on the same machine at this pin.
- [assumption] DLog hardness in `⟨g⟩`, Tip5 modelled as a classical random oracle, independent oracle points for the two sponge call shapes, and the ledger context of a transaction are assumptions, not theorems; see §4.

### 0. How to read this document

The tag convention mirrors Part II §0 of this document. Every claim starts with exactly one tag.

- **[kernel]**: a Lean 4 theorem checked by the kernel. Its `#print axioms` row lists a subset of `{propext, Classical.choice, Quot.sound}` (called "std3"). The declaration is named in backticks with its namespace. Explicit binders are quoted from the Lean source in this snapshot, with the source line. Where a conclusion is too long to quote, its shape is described and the Lean statement is the reference.
- **[kernel, in the model]**: as [kernel], but the theorem is about a Lean model of a procedure (Mathlib group, random oracle), not about a concrete implementation binary.
- **[kernel, by name]**: a [kernel] theorem whose statement uses a named Lean definition; that the definition matches the prose is read from its source and is not re-proved.
- **[executed]**: a test, known-answer test (KAT), differential run, scan or measurement that ran. It is evidence, not proof.
- **[computed]**: a number from an evaluated formula or a computer-algebra worksheet; the text says whether it is exact.
- **[by reading]**: read from a definition or a theorem statement that has no `#print axioms` row in this snapshot; weaker than [kernel].
- **[assumption]**: a modelling or cryptographic assumption, with the place where it enters.
  Hypotheses named in a [kernel] row's binders (e.g. `RomQueryBound`, `SignDistinct`, `qS < p^5`, `Canon`) are assumptions of that theorem; they are quoted at the site.
- **[stated]**: design or documentation text, not a kernel theorem.

Only a declaration with an `#print axioms` row in this snapshot carries a [kernel…] tag. Requirements are separated from claims. Tables without tags are specification text.

**Conventions.** `p = 2⁶⁴ − 2³² + 1` is the base-field prime. `n` is the prime order of the subgroup `⟨g⟩` (called `groupOrder` in the reference Lean model of the transaction engine). `Dig = Fin 5 → Fin p` is a five-limb digest, so `|Dig| = p⁵`. `‖` is list concatenation on limb lists. `Msg (Fin p)` is the five-limb message type of the signature games. `qS` counts signing queries, `qH` counts direct random-oracle queries.

### 1. Scope and pin

#### 1.1 What the library covers

The wallet Lean package in `packages/cheetah/` includes:

- **Signature core:** Cheetah curve and Schnorr definitions (`Wallet.Cheetah.*`); separation-based EUF-CMA in the ROM reduced to DLog (`Wallet.Sep.*`, `Wallet.Instance.*`); the limb-hashing and deterministic-nonce refinements (`Wallet.Refine.*`); canonical encoding and subgroup checks for the strict verifier `verifyStrict` (`Wallet.Canon.*`, `Wallet.Torsion.*`); the byte API behind `wallet-verify` (`Wallet.Bytes.*`); and the fast-path equalities (`Wallet.Fast.SwitchProofs.*`).
- **Sig-hash binding:** the spend digest model, signer/digest alignment, and a ROM collision bound for equal sig-hash with differing `(seeds, fee)` (`Wallet.SigHash.*`).
- **Keys:** BIP-39 mnemonic and entropy conversion and SLIP-10 Cheetah derivation, as modelled (`Wallet.Keys.*`).
- **Transaction verifier:** V1 transaction validation relative to a ledger context plus per-signature `verifyStrict` (`Wallet.Tx.*`), including multi-key ROM transport (`Wallet.Tx.Auth.*`).
- **Constant-time signer model:** functional equality of the constant-time signer to the fast and specification signers, and the C-ABI byte packaging (`Wallet.CT.*`). Timing and side-channel claims are separate and narrowly scoped (§3, §4.5).

Elaborating the axioms modules of this package prints 804 #print axioms lines (720 distinct declarations); every row is std3 or a subset; there are 0 `sorryAx`. [executed] (the build and the elaboration ran on a clean tree; the rows are in `map/rows-cheetah/`.)

#### 1.2 What is out of scope

- Live-chain integration: the binaries and models are derived from this snapshot and have not been run against a live node.
- Post-quantum security: Schnorr over Cheetah is classical; the ROM statements are not QROM statements.
- A bridge from the executable curve code to the Mathlib theorems: the EUF-CMA theorems are proved for the Mathlib group `G` and a random oracle on limb lists. The executable `Wallet.Cheetah.Curve` code is a separate transcription, and it is tied to those theorems only where a row in §2 or a KAT in §3 says so ([stated] in the header of `Wallet/Instance/Euf.lean`).
- Note selection and fee planning in the Rust wallet, governance, and the host operating system.
- Running time: no theorem here bounds the adversary's running time.

### 2. Headline rows

For each row: the fully qualified name, the source location in this snapshot, the quoted binders, the statement shape, the hypotheses, and one tag. DLog hardness and the ROM heuristic are never part of a [kernel] claim.

#### 2.1 Schnorr over Cheetah: EUF-CMA in the ROM, relative to DLog

- **[kernel, in the model]** `Wallet.Sep.SchnorrSep.schnorr_trunc_euf_cma` (`Wallet/Sep/SchnorrSep.lean:115`). This is the forking-lemma instance for Schnorr with a non-injective challenge encoding.
  Binders: `[Fintype Dig] [Inhabited Dig] (g : G) (hg : Function.Bijective (· • g : F → G)) (encode : Dig → F) (κ : ℕ) (hκ : ∀ c : F, (Finset.univ.filter fun d : Dig => encode d = c).card ≤ κ) (M : Type) [DecidableEq M] (adv : SignatureAlg.UnforgeableAdversary (scheme F G g encode M)) (qS qH : ℕ) (hQ : ∀ pk, FiatShamir.signHashQueryBound … (oa := adv.main pk) qS qH)`.
  Shape: with `eps := advantage − qS(qS+qH)/|F|`, then `eps · (eps/(qH+1) − κ/|Dig|) ≤ Pr[dlogExperiment g (dlogReductionSep …) = true]`.
  Hypotheses: `hg` (bijective scalar action), `hκ` (fibre bound of the challenge encoding), `hQ` (query bounds). The right-hand side is a DLog success probability; DLog hardness is an [assumption].

- **[kernel, in the model]** `Wallet.Refine.Deployed.deployed_euf_cma` (`Wallet/Refine/Deployed.lean:200`). The same bound for the deployed `(c, s)` signature form with a uniform nonce over a generic group.
  Binders: `[Fintype Dig] [Inhabited Dig] (hg : Function.Bijective (· • g : F → G)) (κ : ℕ) (hκ : …fibre bound…) (adv : UnforgeableAdversary (deployed F G g encode M)) (qS qH : ℕ) (hQ : ∀ pk, FiatShamir.signHashQueryBound … qS qH)`.
  Shape: with `eps := advantage − qS(qS+(qH+qS))/|F|`, then `eps · (eps/((qH+qS)+1) − κ/|Dig|) ≤ Pr[dlogExperiment … (dlogReductionSep … (reduce … adv) (qH+qS)) = true]`.

- **[kernel, in the model]** `Wallet.Instance.cheetah_euf_cma` (`Wallet/Instance/Euf.lean:36`). The theorem above at the real Cheetah group.
  Binders: `(adv : UnforgeableAdversary (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs)) (qS qH : ℕ) (hQ : adv.RomQueryBound qH qS)`. The group `G` is `↥(AddSubgroup.zmultiples generatorCurvePoint)` in Mathlib's Weierstrass point group, `ptLimbs` is the 12-limb point encoding, and the random oracle is `List (Fin p) →ₒ Dig`.
  Shape: `eps := unforgeableAdvantage … adv − (1/n + qS(qS+(qH+qS))/n)`, then `eps · (eps/((qH+qS)+1) − 3/p⁴) ≤ Pr[dlogExperiment g (…reduction of wrap adv…) = true]`.
  Hypotheses: `hQ` only. The facts that the scalar action is bijective, that `n` is prime and that `ptLimbs` is injective of length 12 are discharged inside the proof, not left as binders. The bound is non-tight and relative to DLog; it is about the Mathlib model, not about the executable curve code.

#### 2.2 Group and parameter facts

- **[kernel]** `Wallet.Params.p_prime` (`Wallet/Params/Basic.lean:13`): `Nat.Prime 18446744069414584321` (Lucas certificate).
- **[kernel]** `NockchainTx.Cheetah.groupOrder_prime` (`NockchainTx/CheetahOrder.lean:357`): `Nat.Prime groupOrder`.
- **[kernel]** `NockchainTx.Cheetah.generator_exact_order` (`NockchainTx/CheetahOrder.lean:735`): `addOrderOf generatorCurvePoint = groupOrder`.
- **[kernel]** `Wallet.Params.embedding_order` (`Wallet/Params/Embedding.lean:52`): `orderOf (((18446744069414584321 ^ 6 : Nat)) : ZMod n) = (n - 1) / 18`.
- **[kernel]** `Wallet.Params.embedding_degree_large` (`Wallet/Params/Embedding.lean:70`): `∀ j : Nat, 0 < j → j < 2 ^ 250 → ¬ (n ∣ (18446744069414584321 ^ 6) ^ j - 1)`; the embedding degree of the subgroup over the field with `p⁶` elements exceeds `2²⁵⁰`.
- **[kernel]** `Wallet.Params.cofactor_factorization`, `Wallet.Params.curveCard_eq`, `Wallet.Params.twist_factorization` (`Wallet/Params/Cofactor.lean:39`, `:45`, `:47`): `cofactor = 2 * 5 * 29 * 181 * 155833 * P97`, `curveCard = cofactor * n`, `twistCard = 2 * 3 * P95 * P287`. These are integer identities about the two ingested constants `curveCard` and `twistCard`; the identities are checked, the constants themselves are not (next bullet).
- **[computed]** The constants `curveCard` and `twistCard` are the curve and twist orders over the field with `p⁶` elements, computed by an exact computer-algebra system (Sage 9.5, point counting and factoring) outside Lean. They are not kernel-checked as curve or twist orders; the file headers say so.
- **[kernel]** `Wallet.Torsion.nTorsion_iff` (`Wallet/Torsion/Torsion.lean:109`): `groupOrder • P = 0 ↔ P ∈ AddSubgroup.zmultiples generatorCurvePoint` for every point `P`. It is proved from the bound `#E(F_q) ≤ 2(p⁶+1)` and `2(p⁶+1) < n²`, without the curve order constants.
- **[kernel]** `NockchainTx.Cheetah.sextic_irreducible` (`NockchainTx/CheetahField.lean:208`): `Irreducible (X ^ 6 - C 7)` over `ZMod prime` (`F_p`).

#### 2.3 Deterministic nonce: loss factor, closed form, Rényi and v2 variants

Common hypotheses of the rows below: `hQ : adv.RomQueryBound qH qS` (a bound on direct oracle queries and signing queries), `hD : ∀ pk, SignDistinct (adv.main pk)` (along every path the adversary never asks for a signature on a message it already had signed), and, for the closed forms, `hqS : qS < p ^ 5`. These are named hypotheses of the theorems, not consequences. DLog hardness and the ROM heuristic are [assumption]s. The v1 rows below are informative only for a bounded number of signatures per key; that bound is a usage requirement of the theorem ([stated], §4.1, per-key signing cap).

- **[kernel]** `Wallet.Refine.Nonce.rho_eq` (`Wallet/Refine/Nonce.lean:109`): `rho = 3 * (n : ℝ≥0∞) / (p : ℝ≥0∞) ^ 4`. `Wallet.Refine.Nonce.rho_bounds` (`:125`): `(14407 / 10000 : ℚ) < 3 * (n : ℚ) / (p : ℚ) ^ 4 ∧ 3 * (n : ℚ) / (p : ℚ) ^ 4 < 1441 / 1000`.
- **[kernel, in the model]** `Wallet.Refine.MaxRatio.max_ratio_trunc` (`Wallet/Refine/MaxRatio.lean:311`), the max-ratio row at the deployed parameters. Binders: `[Fact (Nat.Prime n)] (g' : G') (ptLimbs : G' → List (Fin p)) (adv : UnforgeableAdversary (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs)) (qH qS : ℕ) (hQ : adv.RomQueryBound qH qS) (E : …)`. Shape: for every event `E` of the transcript and final cache, `Pr[E | fresh-digest nonce signer] ≤ ρ^qS · Pr[E | deployedLimb]`. The generic form is `Wallet.Refine.MaxRatio.max_ratio` (`:270`, extra hypotheses `hc : 1 ≤ c` and `hdom : Dom c …`).
- **[kernel, in the model]** `Wallet.Followup.det_every_event` (`Wallet/Followup/EveryEvent.lean:31`): for a forger against `deployedDet` with `hQ` and `hD`, and every event `E`, `Pr[E | deployedDet] ≤ ρ^qS · Pr[E ∨ BAD | deployedLimb]`, where `BAD` is "the final limb cache answers a nonce point of the true key". Further binders: `(g' : G') (ptLimbs : G' → List (Fin p)) (hlen : ∀ x, (ptLimbs x).length = 12) (skLimbs : ZMod n → Fin 8 → Fin p)`.
- **[kernel, in the model]** `Wallet.Instance.cheetah_det_euf_cma` (`Wallet/Instance/Euf.lean:52`). Binders: `(skLimbs : ZMod n → Fin 8 → Fin p) (adv : UnforgeableAdversary (deployedDet (ZMod n) G g Wallet.Refine.encode ptLimbs skLimbs)) (qS qH : ℕ) (hQ : adv.RomQueryBound qH qS) (hD : ∀ pk, SignDistinct (adv.main pk))`. Shape, in two conjuncts: (1) `unforgeableAdvantage … adv ≤ ρ^qS · ε₂ + Pr[BAD]`, where `ε₂` is the advantage of the same program against `deployedLimb` and `BAD` is the event that the final cache holds a nonce preimage of the true key; (2) the forking-to-DLog inequality of §2.1 for `ε₂`.
- **[kernel, in the model]** `Wallet.Instance.cheetah_det_euf_cma_closed` (`Wallet/Instance/Euf.lean:80`). The same binders plus `(hqS : qS < p ^ 5)`. Shape: `advantage ≤ ρ^qS · ε₂ + ρ^qS · ε_F`, and both `ε₂` and `ε_F` (the advantage of the named key-finder `skFinder`, which makes `qH + 1` hash queries) satisfy the forking-to-DLog inequality against their named reductions.
- **[kernel, in the model]** `Wallet.Instance.cheetah_det_euf_cma_closed_renyi` (`Wallet/Instance/EufRenyi.lean:115`): same binders as the closed form. Shape: `unforgeableAdvantage … adv ^ 2 ≤ R₂ ^ qS · (ε₂ + ε_F)` with `R₂ = n(9m + 4(n − m))/p⁸` exactly (`m = p⁴ mod n`), and the same two forking-to-DLog conjuncts.
  Supporting exact facts about the nonce map, all [kernel]: `Wallet.Refine.NonceDist.card_fibre_eq` (`Wallet/Refine/NonceDist.lean:114`: each residue has `p·3` or `p·2` preimages), `tv_eq'` (`:248`: total variation `m(n − m)/(n·p⁴)`), `tv_lt` (`:254`: `tv < 37/1000`), `r2_eq` (`:260`), `r2_lt` (`:267`: `r2 < 10175/10000`), `one_lt_r2` (`:270`: `1 < r2`).
  Thresholds, all [kernel] integer facts in `Wallet/Instance/EufRenyi.lean`: `r2_pow_lt_two64` (`:47`) and `r2_pow_ge_two64` (`:52`) say `R₂^qS < 2⁶⁴` exactly for `qS ≤ 2571` and `R₂^2572 ≥ 2⁶⁴`; `r2_floor_lt_one` (`:57`) and `r2_floor_ge_one` (`:63`) say `R₂^qS · (2⁶⁴ + qS + 1) · 3 / p⁴ < 1` holds at `qS = 7650` and fails at `qS = 7651`; `renyi_floor_lt` (`:83`): for `qS ≤ 7650` and `qH ≤ 2⁶⁴`, `R₂^qS · ((qH + qS + 1) · 3)/p⁴ < 1`.
- **[kernel, in the model]** `Wallet.Instance.cheetah_det_euf_cma_v2` (`Wallet/Instance/EufV2.lean:45`), for the opt-in v2 signer whose nonce comes from two domain-separated digests: same hypotheses as the closed form on `deployedDetV2 …`; shape `advantage ≤ ε₂ + ε_F + qS · (n/N)` with no `ρ^qS` factor. `Wallet.Refine.NonceV2Euf.qS_mul_tv_lt` (`Wallet/Refine/NonceV2Euf.lean:345`, [kernel]): for `qS ≤ 2⁴⁰`, `qS · (n/N) < 1/2³⁰⁰`. The v2 signature is deliberately not byte-identical to the v1 signature; it is not the signer evaluated in §3.
- **[computed]** `log₂ ρ = 0.5268…`, i.e. 0.527 bits lost per signature in the max-ratio route; the smallest `qS` with `ρ^qS ≥ 2⁶⁴` is 122, and with `qH = 2⁶⁴` the smallest `qS` with `ρ^qS · (qH + qS + 1) · 3/p⁴ ≥ 1` is 362 (exact integer tests, run outside Lean; the headers of `Wallet/Refine/Nonce.lean` label them so). The Rényi route loses 0.0249 bits per signature [computed, from `R₂ ≈ 1.0174`].

#### 2.4 Verifier functional correctness (bytes and `verifyStrict`)

- **[kernel, by name]** `Wallet.Bytes.verifyBytes_spec` (`Wallet/Bytes/Verify.lean:169`). Binder: `{b : ByteArray} (h : verifyBytes b = .ok true)`. Conclusion: `∃ r, parseRequest b = .ok r ∧ verifyStrict r.pk r.m r.c r.s = true`.
- **[kernel, by name]** `Wallet.Bytes.verifyBytes_sound` (`Wallet/Bytes/Verify.lean:176`). Same binder; the conclusion adds, for that `r` and the witness `hv`, the full statement of `Wallet.Canon.verifyStrict_sound' hv` (given by `type_of%`).
- **[kernel, by name]** `Wallet.Canon.verifyStrict_sound'` (`Wallet/Canon/Canon.lean:60`). Binder: `{pk : Pt} {m : List Nat} {c s : Nat} (hv : Wallet.Cheetah.Schnorr.verifyStrict pk m c s = true)`. Conclusion, as conjuncts: `Valid pk`; `toPoint pk ≠ 0`; `n • toPoint pk = 0`; `0 < c < n`; `0 < s < n`; `toPoint (recomputeR pk c s) ≠ 0`; `s • generatorCurvePoint = toPoint (recomputeR pk c s) + c • toPoint pk`; and `c = truncGOrder (Tip5.hashVarlen (pointLimbs R ++ pointLimbs pk ++ m))`.
- **[kernel, by name]** `Wallet.Torsion.verifyStrict_pk_mem_G` (`Wallet/Torsion/Torsion.lean:118`): an accepted public key lies in `⟨generatorCurvePoint⟩`. `Wallet.Torsion.verifyStrict_sound_G''` (`:124`): the G-form soundness statement (`∃ r : G, … ∧ r ≠ 0 ∧ s • g = r + c • pk ∧ c = truncGOrder (…)`) with no explicit subgroup-membership hypothesis.
- **[kernel, by name]** `Wallet.Canon.verifyStrict_rejects_id_pk` (`Wallet/Canon/Canon.lean:148`), `verifyStrict_rejects_inf_pk` (`:152`; hypothesis `h : pk.inf = true`), `verifyStrict_rejects_offcurve` (`:156`; hypothesis `h : onCurve pk = false`), `verifyStrict_rejects_not_in_G` (`:163`; hypothesis `h : chScal n pk ≠ id`, i.e. `[n]pk ≠ O`) and `verifyStrict_rejects_R_id` (`:168`; hypothesis `h : (recomputeR pk c s).inf = true`): in each case `verifyStrict pk m c s = false`. (All in namespace `Wallet.Canon`.)
- **[kernel, by name]** `Wallet.Bytes.parseRequest_inj` (`Wallet/Bytes/Verify.lean:154`; `parseRequest b₁ = .ok r → parseRequest b₂ = .ok r → b₁ = b₂`) and `Wallet.Bytes.serialize_parseRequest` (`:164`; `parseRequest b = .ok r → serialize r = b`): an accepted request has exactly one byte form.
- **[kernel, by name]** `Wallet.Fast.SwitchProofs.verifyBytesFast_eq` (`Wallet/Fast/SwitchProofs.lean:14`): `verifyBytesFast b = verifyBytes b` for every `b : ByteArray`, no hypotheses. `Wallet.Tx.ExecFast.Proofs.verifyTxBytesFast2_eq_verifyTxBytes` (`Wallet/Tx/ExecFast/Proofs.lean:44`): the same for the transaction verifier.

Completeness is not claimed as one theorem ("every valid signature is accepted by the bytes entry point"); soundness is the operational guarantee when `wallet-verify` answers ACCEPT.

#### 2.5 Nonce preimage tie

- **[kernel]** `Wallet.Refine.Nonce.nonceLimbs_ne_limbs` (`Wallet/Refine/Nonce.lean:79`) and `nonceLimbs_injective` (`:88`): `nonceLimbs_ne_limbs` needs `hlen : ∀ x, (ptLimbs x).length = 12` and says that nonce preimages are disjoint from challenge preimages; `nonceLimbs_injective` needs `hlen` and `hinj : Function.Injective ptLimbs` and says that equal nonce preimages `nonceLimbs ptLimbs pk m sk = nonceLimbs ptLimbs pk' m' sk'` give `pk = pk' ∧ m = m' ∧ sk = sk'`.
- **[kernel, by name]** `Wallet.Followup2.nonce_preimage_tie` (`Wallet/Followup2/SignTie.lean:83`; binders `{G : Type} (ptLimbs : G → List (Fin p)) (pk : G) (k : ZMod n) (m : Fin 5 → Fin p) (hpk : xy (chScal k.val gen) = (ptLimbs pk).map Fin.val)`), `nonce_preimage_tie_bridge` (`:91`; hypothesis `hinf : (chScal k.val gen).inf = false`), `nonce_preimage_tie_bridge'` (`Wallet/Followup2/SignTie2.lean:48`; hypothesis `hk : k ≠ 0`) and `sign_preimage` (`SignTie2.lean:18`; hypothesis `hk : k ≠ 0`): the list-level hash pipeline of the executable `sign` hashes exactly `nonceLimbs … (deployedSkLimbs k)` for the typed game's nonce. This is a per-preimage statement. It does not identify the executable signer, or the deployed Hoon or Rust signer, with the signer of the security theorems (§4.3).

#### 2.6 Sig-hash binding

- **[kernel, by name]** `Wallet.SigHash.signSpend_signs_shown` (`Wallet/SigHash/Sign.lean:108`). Binders: `(sk : List Nat) (spend : Canonical.V1.Spend1) (σ : Nat × Nat) (h : signSpend sk spend = some σ)`. Conclusion: the signed message limbs are the limbs of the digest `d` with `shownDigest spend = some d`, presented as a canonical five-limb digest, and `Wallet.Cheetah.Schnorr.sign sk (toDigest5 d hb).limbs = some σ` (where `hb` says that `d` is based, i.e. every limb is below the Tip5 prime).
- **[kernel, by name]** `Wallet.SigHash.extract_sound` (`Wallet/SigHash/Binding.lean:213`). Binders: `(sp1 sp2 : Canonical.V1.Spend1) (d : V1.Digest) (h1 : spend1SignatureDigest? sp1 = some d) (h2 : spend1SignatureDigest? sp2 = some d) (hne : (sp1.seeds, sp1.fee) ≠ (sp2.seeds, sp2.fee))`. Conclusion: an explicit extractor returns two distinct canonical sponge inputs with equal sponge outputs, each a call made while hashing its own spend.
- **[kernel, in the model]** `Wallet.SigHash.Game.spend_binding'` (`Wallet/SigHash/Game.lean:210`). Binders: `(c q : ℕ) (adv : OracleComp 𝒮 (Canonical.V1.Spend1 × Canonical.V1.Spend1)) (hq : IsTotalQueryBound adv q)`. Conclusion: in the ROM game on the sponge call domain, the probability that the adversary outputs two `%1` spends that together need at most `c` sponge calls, that differ in `(seeds, fee)` and that have equal sig-hash is at most `(q+c)² / (2·p⁵)`.
- **[kernel, by name]** `Wallet.SigHash.Game.sigHash_real` (`Wallet/SigHash/Game.lean:222`): with the real sponge, the game's hashed tree gives the digest `spend1SignatureDigest?` of the reference Lean model whenever that digest is defined.

[assumption] `spend_binding'` treats the `ten` and `varlen` sponge calls as independent oracle points; domain separation of the real sponge between them is assumed (§4.1).

[stated] A signature binds its own spend's seeds and fee, not the whole transaction (§4.4).

#### 2.7 Keys (BIP-39 and SLIP-10 as modelled)

All rows are [kernel, in the model]: the statements are about the Lean transcription of the word list and the SLIP-10 HMAC layout.

- **[kernel, in the model]** `Wallet.Keys.bip39_roundtrip` (`Wallet/Keys/Theorems.lean:252`; `entropyToWords e = some ws → mnemonicToEntropyW ws = some e`), `Wallet.Keys.bip39_accept_sound` (`:281`; the converse) and `Wallet.Keys.bip39_iff` (`:319`; `mnemonicToEntropyW ws = some e ↔ entropyToWords e = some ws`).
- **[kernel, in the model]** `Wallet.Keys.derivePath_append` (`:336`): `derivePath (p₁ ++ p₂) k = (derivePath p₁ k).bind (derivePath p₂)`.
- **[kernel, in the model]** `Wallet.Keys.fromSeed_prv_lt` (`:364`): `Slip10.fromSeed s v = some k → k.prv < n`.
- **[kernel, in the model]** `Wallet.Keys.derive_valid` (`:423`): binder `(hk : k.prv ≠ 0)` and `derive k i = some k'`; conclusion `0 < k'.prv ∧ k'.prv < n ∧ k'.pub = chScal k'.prv gen`.
- **[kernel, in the model]** `Wallet.Keys.derivePath_valid` (`:431`): hypotheses `0 < k.prv`, `k.prv < n`, `derivePath p k = some k'`; conclusion `0 < k'.prv ∧ k'.prv < n`.

#### 2.8 Multi-key unforgeability of the executable scheme

- **[kernel, in the model]** `Wallet.Tx.Auth.multiKey_cheetahStdRO_le` (`Wallet/Tx/AuthHeadline.lean:115`).
  Binders: `{m : ℕ} (A : MultiKeyAdversary cheetahStdRO (m + 1)) (qH : ℕ) (qSf : Fin (m + 1) → ℕ) (hforge : ∀ i k, ∀ x ∈ support ((Tier3.single cheetahStdRO A i).main k), Canon x.1) (hquery : ∀ i k, AllQueriesSatisfy ((Tier3.single cheetahStdRO A i).main k) (Sum.elim (fun _ => True) Canon)) (hQ : ∀ i, (⟨redMain (Tier3.single cheetahStdRO A i)⟩ : UnforgeableAdversary deployedDetI).RomQueryBound qH (qSf i)) (hD : ∀ i pk, SignDistinct (redMain (Tier3.single cheetahStdRO A i) pk))`.
  Shape: `multiKeyAdvantage … A ≤ ∑ i, tier1Term (redMain (single A i)) (qSf i) + (m+1)/n + (9·∑ i qSf i + 6·(m+1)·qH)/p⁴`, and for every key `i` the forking-to-DLog inequality of §2.1 holds for the per-key adversary built from `redMain`.
  Hypotheses: `Canon` (a message is a list of five limbs each below `p`; `Wallet/Tx/AuthCanon.lean:21`), `hQ`, `hD`.
  The scheme `cheetahStdRO` is the executable signer and verifier with only its hash slot replaced by the random oracle `H_RO`. Canonical messages are necessary, not a convenience: `H_RO` reads limbs modulo `p`, so on raw natural-number lists a signature on `m` also verifies for every `m' ≡ m (mod p)` and EUF-CMA would be false.
- **[kernel, in the model]** Supporting rows: `Wallet.Tx.Auth.redMain_single_romQueryBound` (`Wallet/Tx/AuthQueryHybrid.lean:354`), which derives the per-key query bounds from a bound on the adversary `A` itself (hash budget `qH_A + 2·∑_{j≠i} qS_j`); `Wallet.Tx.Auth.headline_nonvacuous` (`Wallet/Tx/AuthHeadlineNonvac.lean:61`) and `Wallet.Tx.Auth.headline_nonvacuous_sign` (`Wallet/Tx/AuthHeadlineNonvacSign.lean:107`), which show the hypotheses are satisfiable (a zero-query adversary; a one-key adversary that makes one signing query and forges a different canonical message). `Wallet.Tx.Auth.canon_toDigest5` (`Wallet/Tx/AuthCanon.lean:28`, [kernel]): a shown digest that is based yields a canonical message.
- [assumption] DLog hardness in `⟨G⟩`: the per-key forking-to-DLog inequality turns into a small bound only under it (§4.1).
- [assumption] Matching the real Tip5 sponge to `H_RO` is prose only; it is not a Lean hypothesis. The `6·qH/p⁴`-per-key term is a looseness of the proof, not an error (§4.1).

#### 2.9 Constant-time signer: functional equality and byte ABI

All rows are [kernel]: equalities between Lean functions, saying nothing about time.

- **[kernel]** `Wallet.CT.Sign.ctSign_eq` (`Wallet/CT/SignProofs.lean:122`): `(skW : List UInt64) (m : List Nat) (hlen : skW.length = 8) : ctSign skW m = Wallet.Fast.Sign.sign (skW.map UInt64.toNat) m`.
- **[kernel]** `Wallet.CT.Sign.ctSign_eq_spec` (`:167`): the same hypothesis; `ctSign skW m = Cheetah.Schnorr.sign (skW.map UInt64.toNat) m`. `Wallet.CT.Sign.ctSignV2_eq` (`:136`) is the v2 analogue against the fast v2 signer.
- **[kernel]** `Wallet.CT.ABI.abiSignV1_eq` (`Wallet/CT/ABIProofs.lean:31`): `(sk m : ByteArray) (h1 : sk.size = 64) (h2 : m.size % 8 = 0) (h3 : ∀ w ∈ decodeWords m, w.toNat < Cheetah.p) : abiSignV1 sk m = encOut (Cheetah.Schnorr.sign … …)`. `Wallet.CT.ABI.abiSignV2_eq` (`:37`) is the v2 analogue. Return code 1 is the signer's own refusal; codes 2, 3 and 4 are refusals for key length, message length and a word at or above `p`, proved by `Wallet.CT.ABI.abiSignV1_refuse2`, `abiSignV1_refuse3`, `abiSignV1_refuse4` and `Wallet.CT.ABI.abiSignV2_refuse2`, `abiSignV2_refuse3`, `abiSignV2_refuse4` (`Wallet/CT/ABIProofs.lean:61-79`); code 5 is on the C side only (allocation failure or a malformed result buffer).

### 3. Executed evidence

All rows are [executed]. They are evidence on fixed inputs, not proofs. Counts are from an earlier build of these sources, before later comment and identifier edits; they were not re-run on this snapshot, whose check (§1.1) is a Lean build and axioms elaboration.

| Evidence | Result |
|---|---|
| Signature-verify differential against the Rust jet (fixed seed) | 525 requests: all well-formed requests agree; the other rows are deliberate differences on malformed inputs (see the line below the table). Expected values come from a Rust reimplementation of the Hoon reading, not from deployed code. |
| Verification and keys against the deployed Hoon engine (local, in-process) | 232 generated verify rows: Hoon agrees with the Rust jet on all 232, and with `wallet-verify` on every well-formed row; the other rows are deliberate differences on malformed inputs (see the line below the table). 30 of 30 key vectors (entropy to seed, derivations) agree with the deployed Hoon. |
| Signing KAT | 54 of 54 vectors (50 uniform keys and 4 edge keys) agree across deployed Hoon, the Rust jet and the Lean `sign`; the Lean side is a compiled `#guard` check with a negative control. |
| Key-derivation differential | 30 of 30 mnemonics; PBKDF2 seed check on 1 of 30; SLIP-10 paths on 5 of 30. |
| `wallet-verify` KAT | 4 of 4 vectors ACCEPT. |
| Transaction corpus, regression | 462 inputs through `wallet-verify-tx`: 83 ACCEPT, 337 REJECT in verification, 42 REJECT at parse; 0 mismatches against the verdicts recorded by the verifier's own earlier build. This is a regression check against the verifier's own recorded output, not an independent oracle. |
| Transaction corpus against the deployed engine (local, in-process) | Accept/reject outcome agrees on all 420 real transactions (249 main, 171 re-signed mutations); verdict reasons can differ. The other 42 of the 462 rows are zero-byte inputs produced by the test generator, rejected at parse; they are not verdicts of the deployed engine and are excluded from the agreement count. Of the main set, 167 gift or fee mutations stop at the transaction-id check. Agreement is on the corpus only; it is not a proof of equivalence. |
| Reproducible build | On an earlier build of these sources (not re-run on this snapshot): two clean builds of the release bundle on the same machine produce identical `SHA256SUMS`. `wallet-verify` sha256 `de83e13feb65d527db0ec2ed96d75264d1b17ec491582b9cd7df760f0a6d044c`; `wallet-verify-tx` sha256 `1e6c35ece9ce035be29bf3cbca475559d688088e969207950ae5416777b3f389`. An earlier rebuild on a second machine used the same Lean toolchain and the same Debian release. |
| Closure scan (outside the shipped package) | An environment closure scan of `wallet-verify` and `wallet-verify-tx` passed, with the Lean-core constants and the 13 `UInt64` runtime primitives on an allow-list (§4.2). The scan scripts and modules do not ship in `packages/cheetah/`. |
| Constant-time signer KAT | 54 of 54 deployed Hoon vectors through `ctSign`, plus a tampered-key test (2 of 54 tampered keys refused by both signers). Run before the last two code changes to the constant-time signer; those changes are covered by the kernel equality of §2.9, not by a re-run. |
| C ABI KAT | 223 of 223 vectors through the C functions `wallet_ct_sign_v1/v2`; the 54 v1 vectors are byte-equal to the deployed Hoon (challenge and `s`); the other expectations (tampered keys, all v2) come from our own compiled specification signers. A planted wrong vector fails. |
| Timing test (dudect) | Secret path with public inputs held fixed, 2 seeds, 20000 samples, threshold 4.5: max `|t|` 1.19 and 0.47; leaky controls cross at 16.2 and 26.5. The detection floor of those runs was about 4.9 µs and 7.2 µs at the median on an operation of about 2.8 ms. A smaller leak inside the constant-time path could go undetected. |
| Whole-signer timing | After the last two code changes, no secret-dependent timing difference was identified and none is excluded below about 10 µs. The fixed key was faster in 3 of 3 runs, which fits the roughly 14 µs timing difference of the public challenge hash alone; the runs do not separate the two effects. |
| Memory-taint run (valgrind memcheck) | 0 errors from 0 contexts over 8 keys, for harness copies of `ctSign` v1 and v2 and the shared constant-time callees on the executed paths, outside a listed declassification set (public key and nonce-point coordinates, three early-abort bits, the key-validity word). The leaky control and a planted branch both fire. |
| Static scan of the ABI binary | A multi-hop static scan with roots at the ABI symbols was reviewed with no secret operand found (a judgment, not a proof). |

The Lean verifier is intentionally stricter than the deployed verifier on malformed inputs; the differences are not listed in this document.

The dudect, taint and scan results above are for specific harness binaries. They do not carry over to the C ABI binary, to other compilers or CPUs, or to rebuilds.

### 4. Limits and non-claims

Every item below is a limit of what this document claims. Tags follow §0.

#### 4.1 Cryptographic and modelling limits

- **Classical ROM only.** The security theorems treat Tip5 as a classical random oracle ([assumption], by heuristic); this is not a quantum random-oracle model, and Schnorr over Cheetah is not post-quantum. Identifying the real Tip5 sponge, and the challenge truncation `truncGOrder`, with the random oracle is prose only.
- **Conditional on DLog; no closed numeric bound.** The unforgeability theorems are reductions to discrete log on `⟨G⟩` (a forking-lemma shape). They are not unconditional small-ε bounds. The same holds for strong unforgeability (SUF-CMA), which is also proved for the specification scheme and the v1 and v2 signers, in the same scope. DLog hardness is an [assumption] and is not a Lean axiom.
- **Per-key signing cap of the v1 nonce theorem.** The v1 nonce map `trunc(Tip5(pk, m, sk)) mod n` is not uniform: residues below `m = p⁴ mod n` have `3p` preimages and the others `2p`, with total variation below 0.037. The max-ratio route multiplies the bound by `ρ^qS` ([kernel], `ρ ≈ 1.441`, 0.527 bits per signature [computed]); the smallest `qS` with `ρ^qS ≥ 2⁶⁴` is 122, and at `qH = 2⁶⁴` the bound's floor term first reaches 1 at `qS = 362` [computed]. The Rényi route (§2.3) loses 0.0249 bits per signature, reaches a loss of `2⁶⁴` at `qS = 2572` and keeps the squared bound's floor term below 1 up to `qS = 7650` signatures per key at `qH ≤ 2⁶⁴` ([kernel] thresholds). For `qS ≤ 185` the max-ratio bound is the stronger one; both hold. Beyond the cap the theorem gives no information; any generic argument for an i.i.d. per-signature bias is multiplicative in `qS`. A bounded number of signatures per key is therefore a usage requirement of the theorem ([stated]), and "non-vacuous" here is a convention against the floor term `(qH + qS + 1)·3/p⁴` ([stated]), not a theorem about `ε₂` or `ε_F`. The opt-in v2 signer removes the multiplicative factor (§2.3). No attack-cost estimate against live keys is given; none was produced.
- **Challenge-distribution gap.** The challenge truncation `truncGOrder` uses the same four-limb-modulo-`n` map (`3p` versus `2p` preimages, total variation below 0.037), which is the source of the `3/p⁴` floor in the forking bounds. Treating the real Tip5 together with this truncation as a random oracle is part of the ROM heuristic ([assumption]).
- **Named hypotheses.** All 804 #print axioms lines (720 distinct declarations) use only std3 axioms and there is no `sorry`, but the headline theorems carry hypotheses: `RomQueryBound`, `SignDistinct` (a repeated message returns the same signature and counts once), `qS < p⁵`, and, for the multi-key transport, canonical five-limb messages `Canon` (limbs below `p`; without it the statement is false). `derive_valid` needs `k.prv ≠ 0` and `derivePath_valid` needs `0 < prv`; the constant-time equalities need `skW.length = 8` and the input bounds of §2.9.
- **Multi-key tightness is not claimed.** The multi-user advantage loses a factor of the number of keys `m + 1`, and the executable-RO bound carries the loose abort term `(9·∑ qSᵢ + 6·(m+1)·qH)/p⁴`, a proof artefact of how fresh oracle queries are charged. The qS-only union needs a primitive that the underlying library does not provide.
- **Independent oracle points for the two sponge call shapes.** `spend_binding'` models the `ten` and `varlen` sponge calls as one oracle on the sum domain `Call`; domain separation of the real sponge between them is assumed ([assumption]).
- **Single-user game.** The key-prefixed EUF-CMA game fixes one public key; a game with keys generated inside the game uses uniform secret keys and does not cover the wallet's own key derivation.
- **Curve and twist orders.** `curveCard` and `twistCard` are worksheet integers ([computed]); the kernel proves identities about them (§2.2) and not that they equal the true orders. The verification subgroup check does not depend on them (`nTorsion_iff`). The public branch of key generation proves `pub ≠ id`, not membership in the Mathlib subgroup.

#### 4.2 Trusted computing base

[stated] The following are outside the kernel's guarantee: the Lean compiler and runtime (including GMP-backed `Nat` arithmetic); the C compiler used on the emitted C (`cc` 12.2.0); the file input in `main`, which is not part of `verifyBytes`; the 13 `UInt64` C primitives of the Lean runtime that the fast layer uses (`add sub mul div mod land shiftLeft shiftRight decEq decLe decLt ofNat ofBitVec`); 77 (`wallet-verify`) and 78 (`wallet-verify-tx`) allow-listed Lean-core constants, including `panicCore` (a panic path is reachable) and a core `partial` input loop; the C ABI shim (`wallet_ct.c`); and the hardware. The closure scan follows kernel values and `implemented_by`, but not `@[csimp]` replacements, and it inspects the Lean environment, not the binary ([executed] outside the shipped package).

#### 4.3 Code outside the Lean model

- The deployed Hoon and Rust signers, the jets, the deployed sig-hash and the Rust note and fee planner are not verified. They are linked to the Lean model only by the executed KATs and corpora of §3.
- Failure and out-of-range behaviour of the deployed Hoon and Rust signer is not modelled; the ROM verify model has no `+4/n` term for it ([stated]).
- The nonce tie of §2.5 is per preimage. It is not a theorem that the security game's signer equals the deployed Hoon or Rust signer on wire bytes: that link rests on KATs and client suites only. No theorem composes these into "deployed signer output equals game signer" on wire bytes.
- Differential agreement is "on the corpus only, not a proof of equivalence with the Hoon". That `sigHashSem` equals the deployed Hoon digest is not proved against Hoon; `Wallet.Tx.Sound.sigHashSem_agree` (`Wallet/Tx/Sound.lean:308`, [kernel, by name]) proves it equal to the reference Lean model's `spend1SignatureDigest?` under four hypotheses: `hs : spendToSemantic? input (.witness sp) = some s`, `hS : ZTree.ValidTreap seedNoun sp.seeds`, `hok : ∀ x ∈ sp.seeds.tap, SeedOK x` and `hdef : (sigHashSem? s).isSome = true`. The model's agreement with Hoon is [executed] on corpus rows.
- The constant-time signer proofs exclude key derivation. BIP-39 theorems are on word lists (`mnemonicToEntropyW`), not on string splitting and joining; the `*_det` key lemmas are congruence only.
- Curve and twist orders come from computer algebra (§2.2).

#### 4.4 Transaction-model scope and per-spend binding

- `Valid` and the verifier's acceptance are relative to a ledger context `TxCtx` (notes, height). There is no global check that inputs are unspent or outputs are fresh. They are not a standalone "this transaction is valid" claim.
- The model is the V1 transaction model at commit 73877be2, plus three consensus rules that the deployed node (commit ed1edfcc) added after that commit: a non-empty revealed spend condition, the authorisation leaf of a full Merkle proof, and fund-note maturity from height 170000. Each makes acceptance stricter. A mempool-only axis check, V0 raw transactions and witness fields are outside `Valid`. Agreement with the deployed node is tested on a corpus (§3), not proved.
- Locks with no signature are accepted: time locks and hash locks, and a pubkey-hash lock with threshold 0 (a 0-of-n policy). For the last, `NockchainTx.Cheetah.checkTyped_zero_empty` is a `rfl` statement without an `#print axioms` row in this snapshot [by reading], and `Wallet.Tx.Sound.verifyTx_pkh_authorized` (`Wallet/Tx/Sound.lean:232`, [kernel, in the model]) is trivial for threshold 0. This matches the deployed 0-of-n behaviour: anyone can spend such a note.
- A signature authorises its own spend's seeds and fee only. Spends can be recombined across transactions, so "`Valid` and all signatures check" does **not** mean "the signer approved this transaction". A wallet display must show coverage per spend. Witness fields and V0 are outside the sig-hash encoding of `spend_binding'`.
- The tx-auth game statement covers keys generated inside the game with uniform secret keys. It does not cover the wallet's key derivation, side channels or recombination.
- Note selection and fee estimation in the Rust planner are out of scope.
- The package also contains planner theorems (`Wallet.Tx.Plan`, e.g. `planTx_conserves`) that this document does not claim; they assume distinct note names.

#### 4.5 Constant-time evidence

- The kernel theorems about the constant-time signer are functional equalities; they say nothing about time. A constant-time binary claim exists only as the scoped statement of §3 (memcheck taint on executed paths, v1 and v2 harness copies, a listed declassification set); there is no claim beyond it.
- Dudect can only fail to find a leak. The runs are on one CPU, one compiler build and a local timer, with no power, electromagnetic or cache-attack model, and they exclude cache and speculation channels. Their results do not carry over to the C ABI binary, which has the static-scan evidence of §3 only.
- The three early-abort cases (invalid key, zero nonce, zero `s`) were declassified because the output reveals them; on honest keys they occur with probability about 2⁻²⁵⁴.
- The static scan is single-hop over the constant-time symbols (plus a multi-hop pass whose findings were triaged by judgment, not instruction by instruction). Total signing time still depends on public data (the fast challenge hash, `msbBits`/`mulBits` on challenge bits, the `Nat` conversion of the affine output).
- Key wiping at the ABI is best effort: the ABI-side key buffer is wiped with `explicit_bzero` after the Lean call returns, except on the allocation-failure path (return code 5), where the key copy is freed without being wiped. Lean heap copies of the key (decoded words, scalars, hash state) are never wiped. The header comment documents code 5 as allocation failure only, while the code also returns 5 for a malformed result buffer.
- Side-channel resistance of the verification binaries, and PRF properties of key derivation, are not claimed.

#### 4.6 Deployment status and build provenance

- The binaries are not deployed and have not been run on a live-network node. The comparisons with the deployed Hoon engine are local, in-process runs.
- An independent-toolchain rebuild has not been done: the one rebuild on a second machine used the same Lean toolchain and the same Debian release, and the external harnesses of §3 were not re-run after packaging.
- All build and test figures in §3 are executed measurements and none is kernel-checked. The non-vacuity of the concrete transaction verifier (`verifyTx c tx = true` on corpus transactions) is executed, not a kernel witness at the concrete parameters.
- A verifier latency of about 10 s per signature verification was measured on one machine; this is a same-host figure.

#### 4.7 Minor coverage and bookkeeping

- Key-derivation differential coverage is 5 of 30 SLIP-10 paths and 1 of 30 PBKDF2 seeds (plus the 30 of 30 key vectors against the deployed Hoon).
- The irreducibility of `x⁶ − 7` (`NockchainTx.Cheetah.sextic_irreducible`) is [kernel]: its `#print axioms` row is printed by the package's root axioms file `CheetahWalletAxioms.lean`.

#### 4.8 Statements this document does not make

- It does not claim that `Valid` plus all signatures checking means the signer approved the transaction (§4.4).
- It does not claim that `Valid` is a standalone statement of transaction validity.
- It does not claim that the executable `sign`, or the deployed Hoon or Rust signer, is the signer of `cheetah_det_euf_cma_closed` (§4.3).
- It does not claim that agreement on the corpora is equivalence with the Hoon, or that `sigHashSem` is proved equal to the Hoon digest.
- It does not claim constant-time execution from the kernel theorems; the executed timing and taint results apply to the stated binaries and sets only, and do not carry over to the ABI binary.
- It does not claim multi-user tightness, and it does not give an attack-cost estimate against live keys.
- It does not claim that `curveCard` and `twistCard` are kernel-checked curve and twist orders, or that key generation proves subgroup membership.
- It does not claim a different-toolchain rebuild: every figure of the build documents is executed, and none is kernel-checked.

### 5. Theorem index

All names have an axioms row in this snapshot, except the one marked "no row" (tagged [by reading] in the text). Alphabetical by namespace.

`NockchainTx.Cheetah.checkTyped_zero_empty` (no row) · `NockchainTx.Cheetah.generator_exact_order` · `NockchainTx.Cheetah.groupOrder_prime` · `NockchainTx.Cheetah.sextic_irreducible` · `Wallet.Bytes.parseRequest_inj` · `Wallet.Bytes.serialize_parseRequest` · `Wallet.Bytes.verifyBytes_sound` · `Wallet.Bytes.verifyBytes_spec` · `Wallet.CT.ABI.abiSignV1_eq` · `Wallet.CT.ABI.abiSignV1_refuse2` · `Wallet.CT.ABI.abiSignV1_refuse3` · `Wallet.CT.ABI.abiSignV1_refuse4` · `Wallet.CT.ABI.abiSignV2_eq` · `Wallet.CT.ABI.abiSignV2_refuse2` · `Wallet.CT.ABI.abiSignV2_refuse3` · `Wallet.CT.ABI.abiSignV2_refuse4` · `Wallet.CT.Sign.ctSignV2_eq` · `Wallet.CT.Sign.ctSign_eq` · `Wallet.CT.Sign.ctSign_eq_spec` · `Wallet.Canon.verifyStrict_rejects_R_id` · `Wallet.Canon.verifyStrict_rejects_id_pk` · `Wallet.Canon.verifyStrict_rejects_inf_pk` · `Wallet.Canon.verifyStrict_rejects_not_in_G` · `Wallet.Canon.verifyStrict_rejects_offcurve` · `Wallet.Canon.verifyStrict_sound'` · `Wallet.Fast.SwitchProofs.verifyBytesFast_eq` · `Wallet.Followup.det_every_event` · `Wallet.Followup2.nonce_preimage_tie` · `Wallet.Followup2.nonce_preimage_tie_bridge` · `Wallet.Followup2.nonce_preimage_tie_bridge'` · `Wallet.Followup2.sign_preimage` · `Wallet.Instance.cheetah_det_euf_cma` · `Wallet.Instance.cheetah_det_euf_cma_closed` · `Wallet.Instance.cheetah_det_euf_cma_closed_renyi` · `Wallet.Instance.cheetah_det_euf_cma_v2` · `Wallet.Instance.cheetah_euf_cma` · `Wallet.Instance.r2_floor_ge_one` · `Wallet.Instance.r2_floor_lt_one` · `Wallet.Instance.r2_pow_ge_two64` · `Wallet.Instance.r2_pow_lt_two64` · `Wallet.Instance.renyi_floor_lt` · `Wallet.Keys.bip39_accept_sound` · `Wallet.Keys.bip39_iff` · `Wallet.Keys.bip39_roundtrip` · `Wallet.Keys.derive_valid` · `Wallet.Keys.derivePath_append` · `Wallet.Keys.derivePath_valid` · `Wallet.Keys.fromSeed_prv_lt` · `Wallet.Params.cofactor_factorization` · `Wallet.Params.curveCard_eq` · `Wallet.Params.embedding_degree_large` · `Wallet.Params.embedding_order` · `Wallet.Params.p_prime` · `Wallet.Params.twist_factorization` · `Wallet.Refine.Deployed.deployed_euf_cma` · `Wallet.Refine.MaxRatio.max_ratio` · `Wallet.Refine.MaxRatio.max_ratio_trunc` · `Wallet.Refine.Nonce.nonceLimbs_injective` · `Wallet.Refine.Nonce.nonceLimbs_ne_limbs` · `Wallet.Refine.Nonce.rho_bounds` · `Wallet.Refine.Nonce.rho_eq` · `Wallet.Refine.NonceDist.card_fibre_eq` · `Wallet.Refine.NonceDist.one_lt_r2` · `Wallet.Refine.NonceDist.r2_eq` · `Wallet.Refine.NonceDist.r2_lt` · `Wallet.Refine.NonceDist.tv_eq'` · `Wallet.Refine.NonceDist.tv_lt` · `Wallet.Refine.NonceV2Euf.qS_mul_tv_lt` · `Wallet.Sep.SchnorrSep.schnorr_trunc_euf_cma` · `Wallet.SigHash.Game.sigHash_real` · `Wallet.SigHash.Game.spend_binding'` · `Wallet.SigHash.extract_sound` · `Wallet.SigHash.signSpend_signs_shown` · `Wallet.Torsion.nTorsion_iff` · `Wallet.Torsion.verifyStrict_pk_mem_G` · `Wallet.Torsion.verifyStrict_sound_G''` · `Wallet.Tx.Auth.canon_toDigest5` · `Wallet.Tx.Auth.headline_nonvacuous` · `Wallet.Tx.Auth.headline_nonvacuous_sign` · `Wallet.Tx.Auth.multiKey_cheetahStdRO_le` · `Wallet.Tx.Auth.redMain_single_romQueryBound` · `Wallet.Tx.ExecFast.Proofs.verifyTxBytesFast2_eq_verifyTxBytes` · `Wallet.Tx.Sound.sigHashSem_agree` · `Wallet.Tx.Sound.verifyTx_pkh_authorized`


## Part II: A hash-based ("post-quantum") spending lock for a Nockchain wallet: LMS with an SLH-DSA-SHA2-128s fallback

Status: proposal. It is not a standard, has not been deployed, and has not been
tested on a real node. "Post-quantum" in the title names the primitive class (hash-based signatures) only. The security
statements are classical (classical ROM for the SLH-DSA branch, standard model for LMS); no quantum-adversary (QROM)
claim is made.

### Abstract

A coin is locked by an OR of two hash-based public keys: an LMS key (Leighton-Micali signatures, RFC 8554, with
SHA-256, tree height 5 or 10, and Winternitz width 4; "H5", "H10" and "W4" below) and an SLH-DSA-SHA2-128s key
(the stateless hash-based signature standard FIPS 205). Both keys are derived from the BIP-39 seed. This document states
which properties are proved in Lean, which are tested and which are assumed. Terms are defined in Part II §0.

- [kernel] The EUF-CMA advantage (existential unforgeability under chosen-message attack) against the deployed
  two-branch verifier at the proposed parameters is bounded by the LMS bound plus the SLH-DSA bound:
  `Wallet.PQ.OrDeploy.deployedOr_euf_cma_det_sha256` (Part II §5.3, which gives the binders). The theorem holds for an
  adversary that makes at most qh hash-oracle queries and qs signing queries (`RomQueryBound qh qs`, so the SLH-DSA
  hash is modelled as a random oracle) and that satisfies the leaf-freshness budget `IsQueryBound` on LMS signing
  queries. The bound is classical, non-tight, and says nothing about running time.
- [computed, exact, not kernel] The SLH-DSA term is about 2^-63 (log2 -62.99 at qs = 2^64; strictly above 2^-63) at
  qh = 2^64, and about 2^-47 (strictly above 2^-47) at qh = 2^80, qs = 2^10 (Part II §5.3).
- [not kernel] The lock's security level is that of its weaker branch, SLH-DSA-128s (NIST category 1). The N32 LMS
  branch does not raise it.
- [assumption] The key derivation, the domain separation of the two hash uses, the host's state handling and the node's
  consensus rules are assumptions, listed in Part II §7.

### 0. How to read this document

Every claim carries a tag, written at the start of its bullet. Where one bullet states facts of different tiers, each
fact carries its own tag inline. The Abstract restates claims of the body, with their tags; the exact statement is in
the section it cites.

**Glossary.**
- **The package** (also "the artefact"): the Lean 4 package that this document describes. Part II §9 says how to build it and
  check it.
- **LMS**: Leighton-Micali signature (RFC 8554), a stateful hash-based signature built on a Merkle tree of **LM-OTS**
  one-time keys. A tree of height h has 2^h leaves, and each leaf may sign at most one message: H5 gives 32 signatures
  per key and H10 gives 1024. **W4** is the Winternitz width 4 (see Conventions). **N32** means n = 32, a 32-byte hash
  output (SHA-256); **N24** means n = 24.
- **SLH-DSA**: the stateless hash-based digital signature algorithm of FIPS 205. **NIST category 1** means a security
  level at least that of a key search on AES-128.
- **EUF-CMA**: existential unforgeability under chosen-message attack. The adversary sees the public key, obtains
  signatures on messages it chooses, and wins by producing a valid signature on a message that was not signed.
- **ROM** and **QROM**: the classical random-oracle model, and the quantum random-oracle model (not used here).
- **qh and qs**: the numbers of hash-oracle queries and of signing queries that the adversary makes (Part II §5.3).
- **Lean, kernel, row, binder**: Lean is the proof assistant; its kernel is the small trusted program that checks proofs.
  A **row** is one line printed by `#print axioms X`, which lists the axioms that the proof of `X` uses. (The word
  "row" is also used for a test vector in a table of vectors; the context says which.) A **binder** is an argument
  in a theorem's signature, written `(x : T)` or `{x : T}`. A **section variable** is a binder declared once for a
  group of theorems.
- **The three standard axioms**: `propext` (propositional extensionality), `Classical.choice` and `Quot.sound`.
  `sorryAx` appears in a proof that uses `sorry`, an unproved placeholder. `Lean.ofReduceBool` appears in a proof that
  trusts compiled evaluation, as `native_decide` and `bv_decide` do.
- **The default build**: `lake build` of the package's default targets (Part II §9.2).

- **[kernel]**: a Lean 4 theorem checked by the kernel.
  - Its `#print axioms` row lists only axioms in {`propext`, `Classical.choice`, `Quot.sound`}.
  - The declaration is named in backticks, with its namespace.
  - Its explicit and implicit binders are quoted from the Lean source. Section variables are named as such.
  - When a conclusion is too long to quote, its shape is described and the Lean statement is the reference.
- **[kernel, in the model]**: as [kernel], but the theorem is about a Lean model of a procedure, not about an
  implementation.
- **[kernel, by name]**: a [kernel] theorem whose statement uses the named Lean definition (for example a predicate);
  that the definition matches the prose is read from its source, not proved.
- **[executed]**: a test, known-answer test (KAT), differential test or measurement that ran. It is evidence, not a
  proof.
  - Each [executed] claim names the Lean module whose `#guard` lines or `main` produce it, or says that it was
    produced outside Lean.
  - A `#guard` line runs compiled evaluation when its module is elaborated, and a failing guard fails elaboration.
  - The default build builds six targets (`lakefile.toml`): three PQ libraries (`PqWallet`, which also imports a few KAT
    modules, Part II §8; `PqWalletAxioms`, the kernel rows; and `PqWalletKat`, most of the executed KATs and
    differentials) plus three support libraries (`Nock`, `NockchainTx`, `Wallet`). A `#guard` in any of them runs
    during the default build.
  - Modules marked "run separately, not part of the default build" are not run by `lake build`. Two of them
    (`Wallet.PQ.Kat.Slh128s` and `Wallet.PQ.ABI.SlhKat`) ship in the package and are run by the commands in Part II §9.2. The
    third (`Wallet.PQ.ABI.Kat`) is not in the package. Their results are reported as they were obtained.
  - A claim that names no Lean module was produced outside Lean, by a harness that this package does not ship, and
    cannot be reproduced from the package.
- **[computed]**: a number obtained by evaluating a formula. It is stated with its status: "exact" means an exact
  rational evaluation, and "not kernel" means that no kernel theorem states the value itself. The full tag is written
  `[computed, exact, not kernel]`.
- **[by reading]**: a property read directly from a Lean definition, with no row stating it; weaker than [kernel].
- **[not kernel]**: a property read from a definition or argued on paper, with no kernel row behind it.
- **[assumption]**: a modelling or cryptographic assumption, with the place where it enters.

A **requirement** is something an implementation must do. Requirements are stated as such (Part II §6.1), are not claims, and
enter the results through the assumptions of Part II §7.

Definitions, parameter tables and encodings are specification text, not claims, and carry no tag.

**Conventions.**
- `u64(x)`, `u32(x)`, `u16(x)` and `u8(x)` are big-endian byte strings of 8, 4, 2 and 1 bytes (Lean `u32str`,
  `u16str`, `u8str`). "The big-endian value of bytes a..b" is the integer that those bytes encode.
- `‖` is concatenation.
- `lw` is the RFC 8554 Winternitz parameter `w`: the number of bits per digit, lw ∈ {1, 2, 4, 8}. "W4" means lw = 4.
  The Lean field `P.ots.w` is `2^lw`, the number of values per digit. Where a bound says `w − 1` or `w − 2`, it means
  `P.ots.w`.
- RFC heights are h ∈ {5, 10, 15, 20, 25}.

### 1. Overview and threat model

#### 1.1 What is proposed

A coin is locked by a two-branch lock. Either branch can authorise a spend.

- **Branch p (primary)**: an LMS public key (RFC 8554, SHA-256, n = 32, LM-OTS W4, tree height 5 or 10). LMS is
  stateful: each leaf q must sign at most one message.
- **Branch q (fallback)**: an SLH-DSA-SHA2-128s public key (FIPS 205, pure mode, empty context). SLH-DSA is
  stateless. It is used when the LMS state is unusable, for example after a restore from the seed.

Both keys are derived from the wallet's BIP-39 seed by a dedicated KDF (Part II §3).

The lock commits to Tip5 hashes of both public keys (Part II §2.7, Part II §4).

What is signed is not the transaction itself. It is a 56-byte message: the 40-byte encoding of the input's Tip5
signature hash `sig-hash`, followed by a 16-byte tag (Part II §2.5). Each transaction input has its own `sig-hash`.

#### 1.2 Threat model

- **Adversary.** A classical probabilistic adversary. It sees the public keys and obtains signatures on messages of
  its choice (EUF-CMA). For the SLH-DSA branch it also makes random-oracle queries.
- **Quantum adversaries** are not modelled, and no quantum claim is made, in Lean or on paper (Part II §7, A14).
- **Goal.** Produce a signature that verifies under either branch on a 56-byte message for which the wallet produced
  no signature. In the OR theorems a second signature on an already-signed message does not count as a forgery (Part II §5.3).
- **What the theorems do not cover.**
  - That a forgery on a 56-byte message is the only way to move the coin. This also needs Tip5 resistance for the
    public-key hashes, the lock root and `sig-hash` (Part II §7, A15).
  - That the consensus rules of Part II §4 hold (Part II §7, A11).
- **Signer state.** The LMS signer must never use a leaf twice. The security theorems either take this as a hypothesis
  on the adversary (`LeafDistinct`) or discharge it for a modelled wallet (Part II §5.1). The restore rule of Part II §6 is a separate
  state-safety model. It is not composed with the security theorems (Part II §8).
- **Not in the threat model.** Side channels, fault attacks, compromise of the host, the chain view (only modelled),
  and consensus bugs.

### 2. Parameters and encodings

#### 2.1 LMS / LM-OTS (RFC 8554)

**Hash instance.** A hash instance is the Lean structure `LmsHash n`, with two fields:
- `H : List UInt8 → List UInt8`;
- `H_len : ∀ x, (H x).length = n` (the output-length invariant).

`h.hd x` is `H x` viewed as an n-byte digest.

**Domain separation** (RFC 8554):

| Use | Input |
|---|---|
| chain step F | `H(I ‖ u32 q ‖ u16 i ‖ u8 j ‖ x)` |
| OTS public key | `H(I ‖ u32 q ‖ u16 0x8080 ‖ z_0 ‖ … ‖ z_{p−1})` (D_PBLC) |
| message digest Q | `H(I ‖ u32 q ‖ u16 0x8181 ‖ C ‖ msg)` (D_MESG) |
| leaf | `H(I ‖ u32 r ‖ u16 0x8282 ‖ K)` (D_LEAF) |
| interior node | `H(I ‖ u32 r ‖ u16 0x8383 ‖ left ‖ right)` (D_INTR) |
| secret element (RFC 8554 App. A) | `H(I ‖ u32 q ‖ u16 i ‖ u8 0xff ‖ SEED)` |

Symbols: I is the 16-byte key identifier; q is the leaf (one-time key) number; r is a node number in the Merkle tree;
i is the index of a hash chain and j the step within a chain; x is a chain value, and `z_0 … z_{p−1}` are the chain
ends; C is the per-signature randomiser; K is an LM-OTS public key; SEED is the secret seed from which the secret
elements are derived. `T[1]` is the tree root, `y[0..p)` the chain values of the signature, and `path[0..h)` the
authentication path.

**Parameters.**
- LM-OTS parameters are `(typecode, lw)`, with u, v, ls and p derived as in RFC 8554 §4.1. Here u and v are the numbers
  of Winternitz digits of the message digest and of the checksum, p = u + v is the number of chains, and ls is the left
  shift that aligns the checksum.
- LMS parameters are `(typecode, h, ots)`.
- `LmotsParams.Valid`: 0 < n, 0 < lw, lw ∣ 8, u(2^lw − 1) < 2^(v·lw), and v·lw ≤ 16.
- `LmsParams.Valid`: ots.Valid and h ≤ 25.
- `lmsSha256M32 hh (lmotsSha256N32 lw)` is the SHA-256, n = 32 set of height hh and width lw.

**Validity of the parameter sets.**
- [kernel] `Wallet.PQ.lms_valid_h5`, `Wallet.PQ.lms_valid_h10`, `Wallet.PQ.lms_valid_h15`, `Wallet.PQ.lms_valid_h20`
  and `Wallet.PQ.lms_valid_h25`.
  - Binders: `(lw : ℕ) (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8)`.
  - Conclusion: `(lmsSha256M32 H (lmotsSha256N32 lw)).Valid`, for H = 5, 10, 15, 20, 25 respectively.
- [kernel] `Wallet.PQ.lmots_valid_w1`, `Wallet.PQ.lmots_valid_w2`, `Wallet.PQ.lmots_valid_w4` and
  `Wallet.PQ.lmots_valid_w8`.
  - No binders.
  - Conclusion: `(lmotsSha256N32 lw).Valid` for lw = 1, 2, 4, 8.

**Sizes.**
- [kernel] `Wallet.PQ.sizes_table`. No binders. Conclusion:
  - p = [265, 133, 67, 34] for lw = [1, 2, 4, 8];
  - ls = [7, 6, 4, 0];
  - LM-OTS signature length = [8516, 4292, 2180, 1124];
  - the LMS signature is 2348 bytes at H5/W4 and 2508 bytes at H10/W4;
  - the public key is 56 bytes at H5/W4.

**Ties to RFC 8554 and correctness.**
- [kernel] `Wallet.PQ.LmotsParams.rfcDigits_eq_wotsFullDigits`.
  - Section variables: `{n : ℕ} (P : LmotsParams n)`.
  - Binders: `(hV : P.Valid) (Q : List UInt8) (hQ : Q.length = n)`.
  - Conclusion: `P.rfcDigits Q = wotsFullDigits (P.msgDigits Q) P.w P.u P.v`. The RFC 8554 `Coef`/checksum digits
    equal the Winternitz digits used in the proofs.
- [kernel] `Wallet.PQ.lmsVerify_eq_rfc`.
  - Binders: `{n : ℕ} (h : LmsHash n) (P : LmsParams n) (pk : LmsPub n) (m : List UInt8) (σ : LmsSig n)`.
  - Conclusion: `P.verify h pk m σ = P.verifyRfc h pk m σ`. The verifier used in the proofs equals the transcription of
    RFC 8554 Algorithms 6a/6b and 4b.
- [kernel] `Wallet.PQ.ots_correct`.
  - Binders: `{n : ℕ} (h : LmsHash n) (P : LmotsParams n) (I : Ident) (seed : Dig n) (q : ℕ) (C : Dig n)
    (m : List UInt8)`.
  - Conclusion: `P.candidate h I q m (P.sign h I seed q C m) = some (P.pubKey h I seed q)`. An honest LM-OTS
    signature recomputes the OTS public key.
- [kernel] `Wallet.PQ.lmsScheme_correct`.
  - Binders: `{n : ℕ} (h : LmsHash n) (P : LmsParams n) (_hP : P.Valid)`.
  - Conclusion: `(lmsScheme h P).Correct`.
- [kernel] `Wallet.PQ.lmsAlg_perfectlyComplete`.
  - Section variables: `{n : ℕ} (h : LmsHash n) (P : LmsParams n)`.
  - No other binders.
  - Conclusion: `(lmsAlg h P).PerfectlyComplete ProbCompRuntime.probComp`.

#### 2.2 Parameter whitelist

| Set | LMS typecode | LM-OTS typecode | pk | sig |
|---|---|---|---|---|
| LMS_SHA256_M32_H5 / LMOTS_SHA256_N32_W4 | 5 | 3 | 56 B | 2348 B |
| LMS_SHA256_M32_H10 / LMOTS_SHA256_N32_W4 | 6 | 3 | 56 B | 2508 B |
| SLH-DSA-SHA2-128s | — | — | 32 B | 7856 B |

The LMS whitelist is coupled to the MA-1 key rule of Part II §3.2: that rule separates the two hash domains only for h ≤ 10
and p ≤ 83.

In the Lean artefact, the name `verifyBip` denotes the byte verifier restricted to this H5/H10 W4 profile.

- [kernel] `Wallet.PQ.ABI.verifyBip_iff_sets`.
  - Binders: `(pk sig msg : List UInt8)`.
  - Conclusion: `verifyBip pk sig msg = true ↔ ∃ hh ∈ [5, 10], ∃ (pub : LmsPub 32) (σ : LmsSig 32),
    pk = Signer.encodeLmsPub pub ∧ sig = Signer.encodeLmsSig σ ∧
    (lmsSha256M32 hh (lmotsSha256N32 4)).verify sha256Hash pub msg σ = true`.
- [kernel] `Wallet.PQ.ABI.verifyBip_lengths`.
  - Binders: `(pk sig msg : List UInt8) (h : verifyBip pk sig msg = true)`.
  - Conclusion: `pk.length = 56 ∧ (sig.length = 2348 ∨ sig.length = 2508)`.

The legacy `wallet_pq_lms_verify` export calls RFC-wide `verifyBytes`, while the hardened export `wallet_pq_lms_verify_bip` calls `verifyBip` directly in unified `(pub, sig, msg)` order (Part II §2.8, Part II §8).

#### 2.3 SLH-DSA-SHA2-128s

**Parameters** (FIPS 205 Table 2): n = 16 (hash output bytes), h = 63 (total hypertree height), d = 7 (tree layers),
h′ = 9 (height of one layer, h/d), a = 12 and k = 14 (FORS tree height and number of trees), lg w = 4 (Winternitz
width in bits) and m = 30 (bytes of message digest). The functions are instantiated with SHA-2 as in FIPS 205 §11.2.1.
Names used below: `PK.seed` and `PK.root` are the two halves of the public key; `SK.seed` and `SK.prf` are the secret
seeds; `opt_rand` is the optional randomness of signing; `H_msg` is the message-digest hash and `PRF_msg` the PRF that
derives the signature randomiser, both defined in FIPS 205; `MGF1` is the mask generation function that `H_msg` uses.

**Mode.**
- Pure signing (FIPS 205 Algorithm 22, `slh_sign`) and pure verification (Algorithm 24, `slh_verify`), with an empty
  context. Verification calls `slh_verify_internal` (Algorithm 20).
- The internal message is `0x00 ‖ 0x00 ‖ msg`.

**Sizes.** The public key is `PK.seed ‖ PK.root`, 32 bytes. The signature is 7856 bytes.

**Claims.**
- [kernel] `Wallet.PQ.ABI.slhVerifyBytes_iff`.
  - Binders: `(pk sig msg : List UInt8)`.
  - Conclusion: `slhVerifyBytes pk sig msg = true ↔ pk.length = 32 ∧ sig.length = 7856 ∧ ∃ key s,
    pk = encodePublicKey wire128s key ∧ sig = encodeSignature vp128s wire128s s ∧
    GeneralScheme.verifyInternal vp128s prims128s (0x00 :: 0x00 :: msg) s key = true`.
- [kernel] `Wallet.PQ.ABI.slhVerifyBytes_iff_verifyPure`.
  - Binders: `(pk sig msg : List UInt8)`.
  - Conclusion: acceptance iff `decodePublicKey wire128s pk = .ok key`, `decodeSignature vp128s wire128s sig = .ok s`
    and `verifyPure vp128s prims128s msg s [] key = true`, for some `key` and `s`.
- [kernel] `Wallet.PQ.ABI.verifyPure_nil_eq`.
  - Binders: `(msg : List UInt8) (s : GeneralScheme.SignatureCore vp128s prims128s.core)
    (key : PublicKeyCore prims128s.core)`.
  - Conclusion: `verifyPure vp128s prims128s msg s [] key =
    GeneralScheme.verifyInternal vp128s prims128s (0x00 :: 0x00 :: msg) s key`.
- [kernel] `Wallet.PQ.ABI.slhVerifyBytes_badPk`.
  - Binders: `(pk sig msg : List UInt8) (h : pk.length ≠ 32)`.
  - Conclusion: `slhVerifyBytes pk sig msg = false`.
- [kernel] `Wallet.PQ.ABI.slhVerifyBytes_badSig`.
  - Binders: `(pk sig msg : List UInt8) (h : sig.length ≠ 7856)`.
  - Conclusion: `slhVerifyBytes pk sig msg = false`.

**Evidence.**
- [executed] SLH-DSA-SHA2-128s keygen, one deterministic pure-mode sign (`opt_rand = PK.seed`) and verify, against one
  vector in ACVP format (the JSON test-vector format of NIST's Automated Cryptographic Validation Protocol) for the
  BIP-39 test mnemonic, slot (0, 0). The vector was produced by a separate Python
  implementation; it is not a NIST publication. The seeds are constants in the module: the KDF of Part II §3.1 is not run
  there. Module: `Wallet.PQ.Kat.Slh128s`, in its own Lake library `PqWalletKatSlh`, which is not a default target.
  A plain `lake build` does not run it; run it with `lake build PqWalletKatSlh`. Elaborating it runs one interpreted
  SLH-DSA sign and takes about 22 minutes. Its `#guard` lines check:
  - the `PK.root` from keygen matches;
  - the Lean-signed signature is byte-equal to the vector;
  - the valid signature verifies;
  - a signature with a flipped byte is rejected.
- [executed] Official NIST FIPS 205 ACVP `SLH-DSA-SHA2-128s` pure empty-context vectors (`tcId=159` accept, `tcId=471` accept, `tcId=266` invalid-signature reject), cross-key negative vectors (valid signature under one real key presented against a different real public key, for both LMS and SLH-DSA), valid-and-four-reject checks on the BIP-39 test vector (flipped signature byte, flipped public-key byte, truncated signature, flipped message byte), and hardened ABI / 56-byte `pqkMsg` / `pqkTxMsg` / LMS message-flip checks through the compiled executable `lake exe slh_kat`. Module: `Wallet.PQ.ABI.SlhKat`; `main` exits 1 on any failure. It is not part of the default build.

#### 2.4 LMS byte encodings and the byte-level verifier

**Wire format** (RFC 8554 §5.3, §5.4, §4.5):
- public key: `u32(lms_type) ‖ u32(ots_type) ‖ I ‖ T[1]`;
- signature: `u32(q) ‖ u32(ots_type) ‖ C ‖ y[0..p) ‖ u32(lms_type) ‖ path[0..h)`.

**`verifyBytes pk sig msg`** works in four steps:
1. Decode the public key; reject on trailing bytes.
2. Decode the signature; reject on trailing bytes.
3. Look up the parameter set from the two public-key typecodes among the 20 SHA-256 N32 sets of RFC 8554
   (h ∈ {5, 10, 15, 20, 25}, lw ∈ {1, 2, 4, 8}).
4. Return `P.verify sha256Hash pub msg σ`.

**Characterisation.**
- [kernel] `Wallet.PQ.ABI.verifyBytes_iff`.
  - Binders: `(pk sig msg : List UInt8)`.
  - Conclusion: acceptance iff `∃ (pub : LmsPub 32) (σ : LmsSig 32) (P : LmsParams 32)` with:
    - `lmsSha256M32OfTypecodes pub.lmsType pub.otsType = some P`;
    - `pk = Signer.encodeLmsPub pub`;
    - `sig = Signer.encodeLmsSig σ`;
    - `P.verify sha256Hash pub msg σ = true`.
- [kernel] `Wallet.PQ.ABI.verifyBytes_iff_decode`.
  - Binders: `(pk sig msg : List UInt8)`.
  - Conclusion: the same, stated with `decodeLmsPub pk = some (pub, [])` and `decodeLmsSig sig = some (σ, [])`.
- [kernel] `Wallet.PQ.ABI.verifyBytes_iff_sha256P`.
  - Binders: `(pk sig msg : List UInt8)`.
  - Conclusion: acceptance iff
    `∃ hh lw : ℕ, (hh = 5 ∨ hh = 10 ∨ hh = 15 ∨ hh = 20 ∨ hh = 25) ∧ (lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8) ∧ …`,
    with the public key and signature encoded as above, the typecodes selecting `sha256P hh lw`, and
    `(sha256P hh lw).verify sha256Hash pub msg σ = true`.
- [kernel] `Wallet.PQ.lmsSha256M32OfTypecodes_rfc`.
  - Binders: `(lc oc : ℕ) (P : LmsParams 32)`.
  - Conclusion: `lmsSha256M32OfTypecodes lc oc = some P ↔ ∃ i < 5, ∃ j < 4, lc = 5 + i ∧ oc = 1 + j ∧
    P = lmsSha256M32 ([5, 10, 15, 20, 25].getD i 0) (lmotsSha256N32 ([1, 2, 4, 8].getD j 0))`.
- [kernel] `Wallet.PQ.lmotsSha256N32OfTypecode_rfc`.
  - Binders: `(c : ℕ) (o : LmotsParams 32)`.
  - Conclusion: `lmotsSha256N32OfTypecode c = some o ↔ ∃ j < 4, c = 1 + j ∧
    o = lmotsSha256N32 ([1, 2, 4, 8].getD j 0)`.
- [kernel] `Wallet.PQ.Wire.verifyBytesN_iff`.
  - Binders: `{n : ℕ} (T : LmsTable n) (hT : TableOk T) (h : LmsHash n) (pk sig msg : List UInt8)`.
  - Conclusion: the same characterisation for the generic-n verifier `verifyBytesN T h` over a parameter table `T`.

**Unique byte form.**
- [kernel] `Wallet.PQ.Wire.decodePub_injective`.
  - Binders: `{n : ℕ} (bs bs' : List UInt8) (pk : LmsPub n) (h : decodePub n bs = some (pk, []))
    (h' : decodePub n bs' = some (pk, []))`.
  - Conclusion: `bs = bs'`.
- [kernel] `Wallet.PQ.Wire.decodeSig_injective`.
  - Binders: `{n : ℕ} (T : LmsTable n) (hT : TableOk T) (bs bs' : List UInt8) (σ : LmsSig n)
    (h : decodeSig T bs = some (σ, [])) (h' : decodeSig T bs' = some (σ, []))`.
  - Conclusion: `bs = bs'`.
- [kernel] `Wallet.PQ.ABI.decodeLmsPub_canonical`.
  - Binders: `(bs r : List UInt8) (pub : LmsPub 32) (h : decodeLmsPub bs = some (pub, r))`.
  - Conclusion: `Signer.encodeLmsPub pub ++ r = bs`.
- [kernel] `Wallet.PQ.ABI.decodeLmsSig_canonical`.
  - Binders: `(bs r : List UInt8) (σ : LmsSig 32) (h : decodeLmsSig bs = some (σ, r))`.
  - Conclusion: `Signer.encodeLmsSig σ ++ r = bs`.

**Rejection rows.** Each concludes `verifyBytes … = false`, unless another conclusion is given.
- [kernel] `Wallet.PQ.ABI.verifyBytes_trailing_sig`.
  - Binders: `(pk sig msg t : List UInt8) (h : verifyBytes pk sig msg = true) (ht : t ≠ [])`.
  - Conclusion: `verifyBytes pk (sig ++ t) msg = false`.
- [kernel] `Wallet.PQ.ABI.verifyBytes_trailing_pk`.
  - Binders: `(pk sig msg t : List UInt8) (ht : t ≠ []) (h : verifyBytes pk sig msg = true)`.
  - Conclusion: `verifyBytes (pk ++ t) sig msg = false`.
- [kernel] `Wallet.PQ.ABI.verifyBytes_short_sig`.
  - Binders: `(pk sig msg : List UInt8) (k : ℕ) (h : verifyBytes pk sig msg = true) (hk : k < sig.length)`.
  - Conclusion: `verifyBytes pk (sig.take k) msg = false`.
- [kernel] `Wallet.PQ.ABI.verifyBytes_wrong_path_length`.
  - Binders: `(pub : LmsPub 32) (σ : LmsSig 32) (msg : List UInt8) (P : LmsParams 32)
    (hP : lmsSha256M32OfTypecodes pub.lmsType pub.otsType = some P) (hy : σ.ots.y.length = P.ots.p)
    (hpath : σ.path.length ≠ P.h)`.
  - Conclusion: `verifyBytes (Signer.encodeLmsPub pub) (Signer.encodeLmsSig σ) msg = false`.
- [kernel] `Wallet.PQ.ABI.verifyBytes_unknown_typecode`.
  - Binders: `(pk sig msg : List UInt8) (h : lmsSha256M32OfTypecodes (Wallet.Bytes.fromBE (pk.take 4))
    (Wallet.Bytes.fromBE ((pk.drop 4).take 4)) = none)`.
- [kernel] `Wallet.PQ.ABI.verifyBytes_typecode_mismatch`.
  - Binders: `(pk sig msg : List UInt8) (pub : LmsPub 32) (σ : LmsSig 32) (r : List UInt8)
    (hp : decodeLmsPub pk = some (pub, r)) (hs : decodeLmsSig sig = some (σ, []))
    (hne : σ.lmsType ≠ pub.lmsType ∨ σ.ots.typecode ≠ pub.otsType)`.
- [kernel] `Wallet.PQ.ABI.verifyBytes_ots_typecode_mismatch`.
  - Binders: `(pk sig msg : List UInt8)
    (h : Wallet.Bytes.fromBE ((sig.drop 4).take 4) ≠ Wallet.Bytes.fromBE ((pk.drop 4).take 4))`.
- [kernel] `Wallet.PQ.ABI.verifyBytes_lms_typecode_mismatch_w4`.
  - Binders: `(pk sig msg : List UInt8) (hw : (pk.drop 4).take 4 = u32str 3)
    (h : Wallet.Bytes.fromBE ((sig.drop 2184).take 4) ≠ Wallet.Bytes.fromBE (pk.take 4))`.
- [kernel] `Wallet.PQ.ABI.verifyBytes_pk_length`.
  - Binders: `(pk sig msg : List UInt8) (h : verifyBytes pk sig msg = true)`.
  - Conclusion: `pk.length = 56`.
- [kernel] `Wallet.PQ.ABI.verifyBytes_sig_length_w4`.
  - Binders: `(pk sig msg : List UInt8) (h : verifyBytes pk sig msg = true) (hw : (pk.drop 4).take 4 = u32str 3)`.
  - Conclusion: `∃ hh ∈ [5, 10, 15, 20, 25], sig.length = 12 + 32 * 68 + 32 * hh`.
- [kernel] `Wallet.PQ.LmsParams.verify_shape`.
  - Binders: `{n : ℕ} (P : LmsParams n) (h : LmsHash n) (pk : LmsPub n) (m : List UInt8) (σ : LmsSig n)
    (hv : P.verify h pk m σ = true)`.
  - Conclusion: `pk.lmsType = P.typecode ∧ pk.otsType = P.ots.typecode ∧ P.SigShape σ`.
- [kernel] `Wallet.PQ.LmsParams.verify_typecode_ne`.
  - Binders: `{n : ℕ} (P : LmsParams n) (h : LmsHash n) (pk : LmsPub n) (m : List UInt8) (σ : LmsSig n)
    (hne : σ.lmsType ≠ P.typecode ∨ σ.ots.typecode ≠ P.ots.typecode)`.
  - Conclusion: `P.verify h pk m σ = false`.

**Leaf index range.** There are two copies of this lemma: one is stated for the RFC interface section, the other with
explicit binders for use in the deployed OR proof.
- [kernel] `Wallet.PQ.verify_q_lt`.
  - Section variables: `{n : ℕ} (h : LmsHash n) (P : LmsParams n)`.
  - Binders: `(pk : LmsPub n) (m : List UInt8) (σ : LmsSig n) (hv : P.verify h pk m σ = true)`.
  - Conclusion: `σ.q < 2 ^ P.h`.
- [kernel] `Wallet.PQ.OrDeploy.verify_q_lt`.
  - Binders: `{n : ℕ} (h : LmsHash n) (P : LmsParams n) (pk : LmsPub n) (b : List UInt8) (σ : LmsSig n)
    (hv : P.verify h pk b σ = true)`.
  - Conclusion: `σ.q < 2 ^ P.h`.

**Executed vectors.**
- [executed] RFC 8554 Appendix F, test cases 1 and 2 (HSS, the hierarchical signature system of RFC 8554 §6, with two
  levels), through an HSS wrapper. Module: `Wallet.PQ.Kat.Rfc8554` (library `PqWalletKat`, built in the default build).
  - Both test cases verify.
  - Single-byte flips reject at each of these positions: the public key (byte 0 and identifier I), the message, q,
    both typecodes, C, y[0], y[p−1] and path[0].
- [executed] NIST ACVP LMS-sigVer vectors at the SHA-256/192 N24 sets, through a separate N24 verifier. These are not
  tied to `verifyBytes` by any theorem. Module: `Wallet.PQ.Kat.Acvp` (library `PqWalletKat`, built in the default
  build). ("sigVer" is signature verification and "sigGen" signature generation, as named in ACVP.)
- [executed] NIST ACVP vectors at the SHA-256 N32 H5/W4 and H10/W4 sets. Module: `Wallet.PQ.Kat.AcvpH5` (library
  `PqWallet`, imported by its root, Part II §8).
  - A sigVer extract of 8 cases (1 accept and 3 rejects per height).
  - A sigGen extract of 4 accepts.
  - All verdicts are as expected.
- [executed] Sign-and-verify vectors at H5 and H10 produced by a separate Python LMS implementation (not an external
  publication). Module: `Wallet.PQ.Kat.BipS2` (library `PqWalletKat`, built in the default build; its three wire
  encoders live in `Wallet.PQ.Kat.BipS2Enc`, Part II §8).
  - The signatures are byte-equal.
  - Eight invalid vectors reject: flip C, flip y[0], flip path[0], q = 2^5, q = 2^10, wrong LMS type, wrong OTS type,
    and truncation by one byte.
- [kernel] `Wallet.PQ.ABI.verifyLmsBytes_iff_sha256P`.
  - Binders: `(pk sig msg : List UInt8)`.
  - Conclusion: the N32 verifier used by the N32 KAT modules (`Wallet.PQ.Kat.AcvpH5.verifyLmsBytes`) satisfies the
    same iff as `verifyBytes_iff_sha256P`. So the N32 verdicts above are verdicts of a verifier with the same
    acceptance set as `verifyBytes`. This does not extend to the N24 vectors.

#### 2.5 The signed message

`msg = encode40(sig-hash) ‖ "nockchain-pqk-v1"`, 56 bytes.

- `sig-hash` is the per-input transaction signature hash: a Tip5 digest of 5 base-field limbs d0..d4.
- `encode40([d0..d4]) = u64(d0) ‖ … ‖ u64(d4)`, each limb as 8 big-endian bytes, limb d0 first.
- The tag is the 16 ASCII bytes `6e 6f 63 6b 63 68 61 69 6e 2d 70 71 6b 2d 76 31`, with no terminator.
- A limb is canonical iff it is < P = 2^64 − 2^32 + 1, the Goldilocks prime (Lean `Wallet.Tip5.P`). This P is not an
  LMS parameter set `P`.
- LMS signs `msg` as in RFC 8554. SLH-DSA signs `msg` in pure mode with an empty context.

**Claims.**
- [kernel] `Wallet.PQ.Signer.pqkMsg_length`.
  - Binders: `(sighash : List ℕ) (h : sighash.length = 5)`.
  - Conclusion: `(pqkMsg sighash).length = 56`.
- [kernel] `Wallet.PQ.ABI.abiPqkMsg_eq`.
  - Binders: `(sh : ByteArray) (hs : sh.size = 40) (hc : ∀ i < 5, limbAt sh i < Wallet.Tip5.P)`.
  - Conclusion: `abiPqkMsg sh = ofList (pqkMsg ((List.range 5).map (limbAt sh)))`. Here `limbAt sh i` reads bytes
    8i..8i+7 big-endian.
- [kernel] `Wallet.PQ.ABI.abiPqkMsg_noncanon`.
  - Binders: `(sh : ByteArray) (hs : sh.size = 40) (i : Nat) (hi : i < 5) (hc : Wallet.Tip5.P ≤ limbAt sh i)`.
  - Conclusion: `abiPqkMsg sh = ByteArray.empty`.
- [kernel] `Wallet.PQ.ABI.abiPqkMsg_bad`.
  - Binders: `(sh : ByteArray) (hs : sh.size ≠ 40)`.
  - Conclusion: `abiPqkMsg sh = ByteArray.empty`.

**Transaction-wide signing payload (reserved; not yet specified in consensus §4).** For future transactions deduplicating a single PQ signature across multiple inputs, the hardened ABI also frames a domain-separated 56-byte message `tx_msg = encode40(tx-sighash) ‖ "nockchain-pqk-t1"`, where the tag is the 16 ASCII bytes `6e 6f 63 6b 63 68 61 69 6e 2d 70 71 6b 2d 74 31` (`txTagBytes`). No consensus spend rule in Part II §4 defines `tx-sighash` or `%tx` deduplication yet; production `%2` wallets must use per-input `"nockchain-pqk-v1"` (`isTxWide = 0`) until a consensus specification activates tx-wide spends.
- [kernel] `Wallet.PQ.Signer.pqkTxMsg_length`.
  - Binders: `(sighash : List ℕ) (h : sighash.length = 5)`.
  - Conclusion: `(pqkTxMsg sighash).length = 56`.
- [kernel] `Wallet.PQ.Signer.pqkMsg_ne_pqkTxMsg`.
  - Binders: `(s1 s2 : List ℕ) (h1 : s1.length = 5) (h2 : s2.length = 5)`.
  - Conclusion: `pqkMsg s1 ≠ pqkTxMsg s2` (unconditional byte-level domain separation between per-input and tx-wide signing payloads).
- [kernel] `Wallet.PQ.ABI.abiPqkTxMsg_eq`, `Wallet.PQ.ABI.abiPqkTxMsg_noncanon`, `Wallet.PQ.ABI.abiPqkTxMsg_bad`, `Wallet.PQ.ABI.abiPqkTxMsg_length`, `Wallet.PQ.ABI.abiPqkTxMsg_bytes`, and `Wallet.PQ.ABI.abiPqkMsg_ne_abiPqkTxMsg`.
  - Conclusions: `abiPqkTxMsg` validates 40-byte canonical Tip5 limbs identically to `abiPqkMsg`, returns `sh ++ ofList txTagBytes` (56 bytes) on canonical input, returns `ByteArray.empty` on wrong length or any limb `≥ Wallet.Tip5.P`, and never collides with `abiPqkMsg` on any pair of canonical 40-byte digests.

#### 2.6 Tip5 digests: the canonical-digest subtype

A Tip5 digest is 5 limbs, each < P (the Goldilocks prime of Part II §2.5). Its 40-byte image is 5 × u64. A 40-byte string is a *canonical digest* iff every
8-byte word is < P.

- [kernel] `NockchainTx.Tip5Canon.ofList?_isSome_iff`.
  - Binders: `(l : List Nat)`.
  - Conclusion: `(ofList? l).isSome = true ↔ l.length = 5 ∧ ∀ x ∈ l, x < P`.
- [kernel] `Wallet.PQ.Tip5Canon.tip5_hd_canonical`.
  - Binders: `(x : List UInt8)`.
  - Conclusion: `canonical (tip5Hash.hd x)`.
  - Scope: `tip5Hash` is the Tip5 instance of `LmsHash 40` (the byte-input variable-length sponge of the non-proposed
    Tip5 LMS sets, Appendix B). The theorem is about that function only. It says nothing about the noun hash of Part II §2.7.
- [kernel] `Wallet.PQ.Tip5Canon.card_cdigest`.
  - No binders.
  - Conclusion: `Fintype.card CDigest = NockchainTx.Tip5Canon.P ^ 5`.
- [executed] Byte KATs: accept and reject vectors for canonical digests (a word equal to P, a word equal to 2^64 − 1,
  wrong lengths). Two independent Lean Tip5 sponges agree on fixed inputs. Module: `Wallet.PQ.Kat.Tip5Canon` (library `PqWallet`,
  imported by its root, Part II §8).

#### 2.7 Public-key hashes, lock root and first-name

**Hashables.** These are Tip5 noun-hash terms:
- `leaf+x` is the leaf hashable of atom x;
- `[a b]` is a pair;
- `hash+d` is an already-computed digest d.

A name such as `%pqk` is the atom whose bytes are the ASCII letters, first letter least significant, as for a Hoon
`@tas` constant: `%pqk` is 0x6b7170 and `%lms-sha` is 0x6168732d736d6c.

**pq-bytes** (byte strings carried as base-field elements). For a byte string B of length L, with k = ⌈L/7⌉:
- `pack(B) = (len = L, dat = [b_0 … b_{k−1}])`;
- `b_j` is the big-endian value of bytes 7j..7j+6;
- a final short chunk is right-padded with zero bytes;
- so every `b_j < 2^56`.

**Canonicality rule for pq-bytes.** `(len, dat)` is canonical for an expected length E iff all of these hold:
1. `len = E` (56 for an LMS public key, 32 for an SLH public key, the Part II §2.2 lengths for signatures);
2. `|dat| = ⌈len/7⌉`, and `dat` is a proper null-terminated list;
3. every `dat[j] < 2^56`;
4. the padding bytes of the last element are zero. Let `len ≥ 1`, `k = ⌈len/7⌉` and `r = len − 7(k−1)`, so
   `1 ≤ r ≤ 7`. If `r < 7`, then `dat[k−1] mod 256^(7−r) = 0`. If `r = 7`, there is no padding.

Equivalently, `pack(unpack(len, dat)) = (len, dat)` and `len = E`.

**Hashes.**
- `H(pk) = hash [leaf+tag [leaf+len leaf+dat]]`, where:
  - `tag` is `%lms-sha` (atom 0x6168732d736d6c) or `%slh-sha` (atom 0x6168732d686c73);
  - `dat` is the Hoon list noun of the pq-bytes elements.
- The algorithm is bound by the hash: the tag is inside `H(pk)`.
- Lock root (Part II §4.1): the hash of `[leaf+2 [S(H(lms-pk)) S(H(slh-pk))]]`, where
  `S(d) = [[leaf+%pqk [leaf+1 [hash+d leaf+0 leaf+0]]] leaf+0]` is a one-element `%pqk` spend condition with
  threshold 1.
- First-name: `hash [leaf+0 hash+root]`.

**Claims.**
- [kernel] `Wallet.PQ.ABI.pqBytesCanon_pack7`, `Wallet.PQ.ABI.unpack7_pack7`, `Wallet.PQ.ABI.pack7_of_unpack7`, `Wallet.PQ.ABI.pqBytesCanon_iff_unpack7`, `Wallet.PQ.ABI.unpack7Canonical_pack7`, `Wallet.PQ.ABI.pack7_of_unpack7Canonical`, and `Wallet.PQ.ABI.pqBytesCanon_iff_unpack7Canonical`.
  - Conclusions: formalize the canonical `pq-bytes` predicate `pqBytesCanon` (`len ≤ 7856 ∧ ∃ bs, bs.length = len ∧ limbs = pack7 bs`) and prove that `unpack7` and the consensus-bounded decoder `unpack7Canonical` (`len ≤ 7856`, every limb `< 2^56`, trailing padding bytes zero) form an exact bijection with `pack7` characterizing `pqBytesCanon`.
- [kernel] `Wallet.PQ.ABI.abiPqkDigests_eq`.
  - Binders: `(lms slh : ByteArray) (hl : lms.size = 56) (hs : slh.size = 32)`.
  - Conclusion: `abiPqkDigests lms slh` equals the 160-byte concatenation of `H(lms-pk)`, `H(slh-pk)`, the lock root
    and the first-name, each as 5 × u64, computed by the Lean definitions above.
  - This legacy export hashes any 56-byte and any 32-byte input without checking the MA-1 whitelist.
- [kernel] `Wallet.PQ.ABI.abiPqkDigestsNock_eq`, `Wallet.PQ.ABI.abiPqkDigestsNock_refuse_size`, `Wallet.PQ.ABI.abiPqkDigestsNock_refuse_bip`, and `Wallet.PQ.ABI.abiPqkDigestsNock_refuse_ma1`.
  - Conclusions: the hardened export `wallet_pq_pqk_digests_nock` (`abiPqkDigestsNock`) equals `abiPqkDigests` when `lmsPub.size = 56`, `slhPub.size = 32`, `bipAllowed lmsPub = true`, and `ma1RejectW16 (slhPub.take 16) = false`, and returns `ByteArray.empty` whenever any length, LMS whitelist, or MA-1 check fails.
- [executed] The four digests equal pinned values computed by an independent Rust implementation of the node's
  hashing. Module: `Wallet.PQ.Kat.PqkDigest` (library `PqWalletKat`, built in the default build). The Rust
  implementation and the pinned values come from outside the package.
- [executed] Flipping one public-key byte changes `H(lms-pk)`, and swapping p and q changes the root and the
  first-name. Module: `Wallet.PQ.Kat.PqkDigest`.
- [executed] Wrong input lengths (55 bytes for LMS, 33 bytes for SLH) return an empty result on legacy `abiPqkDigests`. Module: `Wallet.PQ.Kat.PqkDigest` (on hardened `abiPqkDigestsNock`, wrong-length refusal is proved by `abiPqkDigestsNock_refuse_size`).

#### 2.8 Exported functions (ABI)

The Lean library exports six original functions in `Wallet.PQ.ABI` (five in `ABI.lean` plus `wallet_pq_slh_verify` in `SlhABI.lean`) and nine hardened Nockchain production exports in `Wallet.PQ.ABI` (`HardenedABI.lean`) over byte arrays (`ByteArray`; integers as `UInt32`, heights/flags as `UInt8`).
These are Lean 4 `@[export]` functions: their arguments and results are Lean `ByteArray` objects, not raw C pointers
with lengths. A caller (C or Rust) needs a shim that builds and reads Lean `ByteArray` objects, and the Lean runtime
must be initialised before the first call.

**Warning: legacy argument order.** Legacy `wallet_pq_lms_verify` takes `(pub, msg, sig)`, whereas `wallet_pq_slh_verify` and all hardened verification exports (`wallet_pq_lms_verify_bip`, `wallet_pq_or_verify`) use unified `(pub, sig, msg)` order. Production callers should use the hardened Nockchain exports alongside `wallet_pq_slh_verify` and `wallet_pq_pqk_msg`.

**Original exports (`ABI.lean` and `SlhABI.lean`; `wallet_pq_slh_verify` and `wallet_pq_pqk_msg` remain active production exports, while the other four are retained for backwards compatibility):**

| Export | Inputs | Output |
|---|---|---|
| `wallet_pq_keygen` (`abiKeygen`, `ABI.lean`) | tag, seed (64 B), acct, idx, h ∈ {5, 10} | the 56-byte LMS public key ‖ 1 byte: 1 if the slot is usable under MA-1 (Part II §3.2), else 0. Empty array if h ∉ {5, 10} or the seed is not 64 bytes |
| `wallet_pq_lms_sign` (`abiLmsSign`, `ABI.lean`) | tag, seed, acct, idx, h, q, msg | status byte ‖ signature. Status 0 = ok, followed by the RFC 8554 signature; 1 = self-verify failed; 2 = q ≥ 2^h; 3 = h ∉ {5, 10} or the seed is not 64 bytes |
| `wallet_pq_lms_verify` (`abiLmsVerify`, `ABI.lean`) | pub, msg, sig | 1 byte: 1 = valid under all 20 RFC SHA-256 N32 sets (`verifyBytes`), 0 = invalid or undecodable |
| `wallet_pq_slh_verify` (`abiSlhVerify`, `SlhABI.lean`) | pub, sig, msg | 1 byte: 1 = valid, 0 = invalid or undecodable |
| `wallet_pq_pqk_msg` (`abiPqkMsg`, `ABI.lean`) | sig-hash (40 B) | the 56-byte per-input message, or the empty array |
| `wallet_pq_pqk_digests` (`abiPqkDigests`, `ABI.lean`) | LMS pk (56 B), SLH pk (32 B) | 160 bytes (Part II §2.7), or the empty array (does not check whitelist or MA-1) |

**Hardened Nockchain production exports (`HardenedABI.lean`, pinned KDF tag `"nockchain-pq-v1"`, unified `(pub, sig, msg)` order, MA-1 & whitelist enforced):**

| Export | Inputs | Output |
|---|---|---|
| `wallet_pq_lms_verify_bip` (`abiLmsVerifyBip`) | pub, sig, msg | 1 byte: 1 = valid under whitelisted `verifyBip` (`H5`/`H10` W4 only), 0 = invalid |
| `wallet_pq_or_verify` (`abiOrVerify`) | branch (`0`=LMS, `1`=SLH), pub, sig, msg | 1 byte: 1 = valid under `verifyOrBytes`, 0 = invalid or unknown branch |
| `wallet_pq_slot_usable_nock` (`abiSlotUsableNock`) | seed (64 B), acct, idx | 1 byte: 1 if `slotUsable` under `"nockchain-pq-v1"`, 0 if unusable or `seed.size ≠ 64` |
| `wallet_pq_next_usable_idx_nock` (`abiNextUsableIdxNock`) | seed (64 B), acct, idx, fuel | `0 ‖ u32(i)` on success; `[4]` if no usable slot found in `fuel` / `< 2^32`; `[3]` if `seed.size ≠ 64` |
| `wallet_pq_keygen_nock` (`abiKeygenNock`) | seed (64 B), acct, idx, h ∈ {5, 10} | 56-byte LMS pubkey if slot is MA-1 usable, else empty array |
| `wallet_pq_pqk_digests_nock` (`abiPqkDigestsNock`) | LMS pk (56 B), SLH pk (32 B) | 160 bytes (Part II §2.7) iff sizes, `bipAllowed`, and `!ma1RejectW16` hold, else empty array |
| `wallet_pq_lms_sign_nock` (`abiLmsSignNock`) | seed (64 B), acct, idx, h, q, msg | `0 ‖ sig` if MA-1 usable & `q < 2^h`; `[1]` if self-verify failed (unreachable by `abiLmsSignNock_eq`); `[2]` if `q ≥ 2^h`; `[3]` if bad `h` or seed length; `[4]` if slot fails MA-1 |
| `wallet_pq_pqk_tx_msg` (`abiPqkTxMsg`) *(reserved; not yet in §4)* | tx-sighash (40 B) | 56-byte `encode40(tx-sighash) ‖ "nockchain-pqk-t1"`, or empty array |
| `wallet_pq_lms_sign_pqk_nock` (`abiLmsSignPqkNock`) | seed (64 B), acct, idx, h, q, isTxWide (`0`=per-input / `1`=reserved), sh (40 B) | frames `abiPqkMsg` (`0`) or reserved `abiPqkTxMsg` (`1`) and calls `abiLmsSignNock`; `[6]` if `isTxWide ∉ {0, 1}`; `[5]` if `sh` is wrong length or non-canonical |

**Keygen.**
- [kernel] `Wallet.PQ.ABI.abiKeygen_eq`.
  - Binders: `(tag seed : ByteArray) (acct idx : UInt32) (h : UInt8) (P : LmsParams 32 × List UInt8)
    (hP : paramsOf h = some P) (hs : seed.size = 64)`.
  - Conclusion: the output is `encodeLmsPub (lmsPubOf (lmsKeyOf … P.2 P.1))`, followed by the byte
    `if slotUsable … then 1 else 0`.
  - `paramsOf` maps 5 to H5/W4 and 10 to H10/W4; every other value maps to `none`.
- [kernel] `Wallet.PQ.ABI.abiKeygen_bad`.
  - Binders: `(tag seed : ByteArray) (acct idx : UInt32) (h : UInt8) (hP : paramsOf h = none)`.
  - Conclusion: the empty array.
- [kernel] `Wallet.PQ.ABI.abiKeygen_badSeed`.
  - Binders: `(tag seed : ByteArray) (acct idx : UInt32) (h : UInt8) (P : LmsParams 32 × List UInt8)
    (hP : paramsOf h = some P) (hs : seed.size ≠ 64)`.
  - Conclusion: the empty array.
- [kernel] `Wallet.PQ.ABI.abiSlotUsableNock_eq`, `Wallet.PQ.ABI.abiSlotUsableNock_bad_seed`, `Wallet.PQ.ABI.abiNextUsableIdxNock_some`, `Wallet.PQ.ABI.abiNextUsableIdxNock_none`, `Wallet.PQ.ABI.abiNextUsableIdxNock_bad_seed`, `Wallet.PQ.ABI.abiKeygenNock_eq`, `Wallet.PQ.ABI.abiKeygenNock_refuse_ma1`, `Wallet.PQ.ABI.abiKeygenNock_refuse_params`, and `Wallet.PQ.ABI.abiKeygenNock_refuse_seed`.
  - Conclusions: characterize the hardened slot-usability, slot-search, and MA-1-gated keygen exports under the pinned tag `tagNockchain = "nockchain-pq-v1"`, including exact refusal outputs for wrong seed length, non-whitelisted height, exhausted fuel, and MA-1-rejected slots.

**LMS signing.**
- [kernel] `Wallet.PQ.ABI.abiLmsSign_eq`.
  - Binders: `(tag seed : ByteArray) (acct idx : UInt32) (h : UInt8) (q : UInt32) (msg : ByteArray)
    (P : LmsParams 32 × List UInt8) (hP : paramsOf h = some P) (hs : seed.size = 64) (hq : q.toNat < 2 ^ P.1.h)`.
  - Conclusion: `abiLmsSign … = ofList (0 :: encodeLmsSig (lmsSignDet (lmsKeyOf …) q.toNat msg.data.toList))`.
  - So under these hypotheses status 1 never occurs.
- [kernel] `Wallet.PQ.ABI.abiLmsSign_refuse2`.
  - Binders: as `abiLmsSign_eq`, with `(hq : 2 ^ P.1.h ≤ q.toNat)` in place of the range hypothesis.
  - Conclusion: `ofList [2]`.
- [kernel] `Wallet.PQ.ABI.abiLmsSign_refuse3`.
  - Binders: `(tag seed : ByteArray) (acct idx : UInt32) (h : UInt8) (q : UInt32) (msg : ByteArray)
    (hP : paramsOf h = none)`.
  - Conclusion: `ofList [3]`.
- [kernel] `Wallet.PQ.ABI.abiLmsSign_refuse3'`.
  - Binders: `(tag seed : ByteArray) (acct idx : UInt32) (h : UInt8) (q : UInt32) (msg : ByteArray)
    (P : LmsParams 32 × List UInt8) (hP : paramsOf h = some P) (hs : seed.size ≠ 64)`.
  - Conclusion: `ofList [3]`.
- [kernel] `Wallet.PQ.ABI.abiLmsSignNock_eq`, `Wallet.PQ.ABI.abiLmsSignNock_refuse_ma1`, `Wallet.PQ.ABI.abiLmsSignNock_refuse_q`, `Wallet.PQ.ABI.abiLmsSignNock_refuse_params`, `Wallet.PQ.ABI.abiLmsSignNock_refuse_seed`, `Wallet.PQ.ABI.abiLmsSignPqkNock_perInput_eq`, `Wallet.PQ.ABI.abiLmsSignPqkNock_txWide_eq`, `Wallet.PQ.ABI.abiLmsSignPqkNock_refuse_mode`, `Wallet.PQ.ABI.abiLmsSignPqkNock_refuse_bad_len`, and `Wallet.PQ.ABI.abiLmsSignPqkNock_refuse_noncanon`.
  - Conclusions: characterize hardened MA-1-gated LMS signing (`abiLmsSignNock`, refusing MA-1-rejected slots with `[4]`) and domain-framed signing (`abiLmsSignPqkNock`, signing `abiPqkMsg sh` for `isTxWide = 0` or `abiPqkTxMsg sh` for `isTxWide = 1`, refusing invalid mode with `[6]` and non-canonical or wrong-length sighashes with `[5]`).

**Verification.**
- [kernel] `Wallet.PQ.ABI.abiLmsVerify_eq`.
  - Binders: `(pub msg sig : ByteArray)`.
  - Conclusion: `abiLmsVerify pub msg sig = ofList [if verifyBytes pub.data.toList sig.data.toList msg.data.toList
    then 1 else 0]`.
  - Note: this legacy export calls RFC-wide `verifyBytes` (all 20 RFC SHA-256 N32 sets) in `(pub, msg, sig)` order.
- [kernel] `Wallet.PQ.ABI.abiLmsVerifyBip_eq` and `Wallet.PQ.ABI.abiLmsVerifyBip_iff_sets`.
  - Binders: `(pub sig msg : ByteArray)`.
  - Conclusion: the hardened export `wallet_pq_lms_verify_bip` (`abiLmsVerifyBip`) runs in unified `(pub, sig, msg)` order and returns `ofList [1]` iff `pub` and `sig` are canonical encodings of a whitelisted `H5` or `H10` W4 LMS key and valid signature.
- [kernel] `Wallet.PQ.ABI.abiSlhVerify_eq`.
  - Binders: `(pub sig msg : ByteArray)`.
  - Conclusion: `abiSlhVerify pub sig msg = ofList [if slhVerifyBytes … then 1 else 0]`.
- [kernel] `Wallet.PQ.ABI.abiSlhVerify_badLen`.
  - Binders: `(pub sig msg : ByteArray) (h : pub.size ≠ 32 ∨ sig.size ≠ 7856)`.
  - Conclusion: `abiSlhVerify pub sig msg = ofList [0]`.
- [kernel] `Wallet.PQ.ABI.abiOrVerify_eq`, `Wallet.PQ.ABI.verifyOrBytes_iff`, `Wallet.PQ.ABI.verifyOrBytes_iff_decoded`, `Wallet.PQ.ABI.abiOrVerify_badBranch`, and `Wallet.PQ.ABI.verifyOrLockBytes_iff`.
  - Conclusions: characterize the concrete byte-level OR verifier (`wallet_pq_or_verify` / `verifyOrBytes`) dispatching branch `0` to whitelisted `verifyBip` and branch `1` to `slhVerifyBytes` (rejecting all other branch bytes), equate acceptance with canonical decoded LMS (`H5`/`H10` W4) or FIPS 205 pure SLH-DSA-SHA2-128s verification, and characterize `verifyOrLockBytes`—an unexported Lean wallet-side predicate, neither a C ABI export nor a consensus single-branch verifier—which also checks `bipAllowed pkLms`, `!ma1RejectW16 (pkSlh.take 16)`, and Tip5 `lockRootV2` equality. (Scope note: these theorems characterize the concrete byte-level verifiers; a formal bridge from `verifyOrBytes` to the abstract ROM game `deployedVerify` remains open in Part II §8.)

**Evidence.**
- [executed] The LMS keygen and sign exports reproduce deterministic-C signatures from a separate Python
  implementation on the BIP-39 test seed. Module: `Wallet.PQ.ABI.Kat` (`main`; run separately, not part of the default
  build). This module is not in the package, so the result cannot be reproduced from it (Part II §8).

### 3. Key derivation and the randomiser C

#### 3.1 KDF

The input is the 64-byte BIP-39 seed. Keys are never taken from a SLIP-10 node (SLIP-10 is the SatoshiLabs scheme for
hierarchical key derivation from a seed).

```
pq_root = HMAC-SHA-512(key = "nockchain-pq-v1" (15 ASCII bytes), data = seed64)
out     = HMAC-SHA-512(key = pq_root, data = tc8 ‖ u32(acct) ‖ u32(idx))        (out: 64 bytes)
tc8     = 00000005 00000003     LMS H5/W4
          00000006 00000003     LMS H10/W4
          "SLH-128s"            SLH-DSA-SHA2-128s (53 4C 48 2D 31 32 38 73)
LMS:    SEED = out[0..32),    I = out[32..48)
SLH:    SK.seed = out[0..16), SK.prf = out[16..32), PK.seed = out[32..48)
```

`acct` and `idx` are 32-bit, with no hardened bit. The derivation is flat.

**Claims.** The slicing lemmas take the KDF output as an arbitrary byte list `out` with a length hypothesis.
- [kernel] `Wallet.PQ.Kdf.tc_lengths`.
  - No binders.
  - Conclusion: `tcLmsH5W4.length = 8 ∧ tcLmsH10W4.length = 8 ∧ tcSlh128s.length = 8`.
- [kernel] `Wallet.PQ.Kdf.lmsSeed_length`.
  - Binders: `(out : List UInt8) (h : 32 ≤ out.length)`.
  - Conclusion: `(lmsSeed out).length = 32`.
- [kernel] `Wallet.PQ.Kdf.lmsI_length`.
  - Binders: `(out : List UInt8) (h : 48 ≤ out.length)`.
  - Conclusion: `(lmsI out).length = 16`.
- [kernel] `Wallet.PQ.Kdf.slhSkSeed_length`.
  - Binders: `(out : List UInt8) (h : 16 ≤ out.length)`.
  - Conclusion: `(slhSkSeed out).length = 16`.
- [kernel] `Wallet.PQ.Kdf.slhSkPrf_length`.
  - Binders: `(out : List UInt8) (h : 32 ≤ out.length)`.
  - Conclusion: `(slhSkPrf out).length = 16`.
- [kernel] `Wallet.PQ.Kdf.slhPkSeed_length`.
  - Binders: `(out : List UInt8) (h : 48 ≤ out.length)`.
  - Conclusion: `(slhPkSeed out).length = 16`.
- [kernel] `Wallet.PQ.Kdf.kdf_msg_length`.
  - Binders: `(tc8 : List UInt8) (h : tc8.length = 8) (a i : Nat)`.
  - Conclusion: `(tc8 ++ toBE 4 a ++ toBE 4 i).length = 16`.
- [kernel] `Wallet.PQ.Signer.lmsKeyOf_seed`.
  - Binders: `(tag seed : List UInt8) (acct idx : ℕ) (tc8 : List UInt8) (P : LmsParams 32)
    (h : (kdfOut tag seed acct idx tc8).length ≥ 48)`.
  - Conclusion: the signer key's SEED and I are `lmsSeed` and `lmsI` of `kdfOut tag seed acct idx tc8`.
- [kernel] `Wallet.PQ.ABI.hmacSha512_length`, `Wallet.PQ.ABI.slhPkSeed_kdfOut_length`, and `Wallet.PQ.ABI.lmsKeyOf_seed_uncond`.
  - Conclusions: `(Wallet.Keys.hmacSha512 key msg).length = 64` (via `VCVio.Algorithms.Sha2.sha512_size`), `(slhPkSeed (kdfOut tag seed acct idx tc8)).length = 16`, and the unconditional form of `lmsKeyOf_seed` discharging the `≥ 48` length hypothesis.

No theorem states anything about the KDF's output distribution.

**Evidence.**
- [executed] 24 derivations under the tag "nockchain-pq-v1" match vectors produced by a separate Python implementation
  of this KDF (not an external publication). The inputs include the BIP-39 test mnemonic "abandon … about" with the
  passphrase "TREZOR". Module: `Wallet.PQ.Kat.KdfNock` (library `PqWalletKat`, built in the default build).
- [assumption] **KDF output is uniform** (A5). The security theorems take SEED and I (LMS), and SK.seed and SK.prf
  (SLH), as uniform and independent per key. PK.seed is drawn from the parameter `pkSeedDist`; the deployed
  distribution is uniform conditioned on `ma1RejectW` being false (Part II §3.2, Part II §5.3, A4). The KDF is outside every theorem.
  - A PRF assumption on HMAC-SHA-512 keyed by `pq_root` covers only the second HMAC.
  - The first HMAC uses the public tag as its key and the seed as its data. It needs a dual-PRF or
    randomness-extractor assumption on HMAC-SHA-512, plus enough min-entropy in the BIP-39 seed.

#### 3.2 Slots and the MA-1 key rule

The file `Wallet/PQ/Wallet/Kdf.lean` holds two kinds of content: the KDF definitions, which are outside every security theorem
(Part II §3.1, A5), and the kernel slot-search lemmas cited below.

**Slots.** A slot is a pair `(acct, idx)`. One slot gives one LMS key (with tc8 = H5/W4 or H10/W4) and one SLH key
(with tc8 = "SLH-128s"), from the same `(acct, idx)`. The lock of Part II §4 pairs the LMS key and the SLH key of the same
slot.

**Reject rule `ma1Reject(PK.seed, p_max)`.** It holds iff both of the following hold:
- the big-endian value of `PK.seed[0..4)` is < 2^11;
- the big-endian value of `PK.seed[4..6)` is in `{0, …, p_max − 1} ∪ {0x8080, 0x8181, 0x8282, 0x8383, 0xFFFD, 0xFFFE, 0xFFFF}`.

The proposal fixes **p_max = 83**. A slot is *usable* iff `ma1Reject(PK.seed of its SLH key, 83)` is false.

**Rationale.** In SLH-DSA-SHA2, the inner `H_msg` hash input begins `R ‖ PK.seed ‖ …`, and its MGF1 input begins
`R ‖ PK.seed ‖ …`. R is the signature randomiser (the output of `PRF_msg`); it is 16 bytes and partly under the
adversary's influence. Every LMS hash input begins
`I ‖ u32(q or r) ‖ u16(i or D-code) ‖ …`, where I is also 16 bytes. So `PK.seed[0..4)` sits where LMS puts the leaf or
node index, and `PK.seed[4..6)` where LMS puts the chain index or domain code. The rule keeps `PK.seed[0..6)` off
every pattern that an LMS input of a whitelisted set can take:
- node index r < 2^(h+1) ≤ 2^11 for h ≤ 10;
- chain index i < p ≤ 83;
- the four D-codes;
- the C tag 0xFFFD and the reserved tags 0xFFFE and 0xFFFF (Part II §3.3).

The other SLH-DSA hash inputs are argued to be disjoint from LMS inputs by their length and layout. The tweakable
hashes have a 48-byte zero block after PK.seed, and PRF_msg is an HMAC with its 0x36 and 0x5c padding bytes (the fixed bytes that HMAC XORs into the key). That argument is a paper
check (A3).

**Coupling.**
- The rule separates domains only for LMS sets with h ≤ 10 and p ≤ 83. That covers the whitelisted H5/W4 and H10/W4
  (p = 67) and the non-proposed Tip5 W4 sets (p = 83, Appendix B).
- It does not cover H15, H20 or H25, or W1 and W2 (p = 265, 133). Legacy `wallet_pq_lms_verify` accepts those sets; hardened `wallet_pq_lms_verify_bip` rejects them (Part II §2.8, Part II §8).
- The same rule with p_max = 67 (SHA-256 W4 only) has rejection probability ≈ 2^−30.8; the proposal does not use it.
  `Wallet.PQ.Kat.Ma1` tests the predicate at both p_max = 83 and p_max = 67.

**Rejection probability.** [computed, not kernel] Assuming a uniform PK.seed, it is
2^11/2^32 × (83 + 7)/2^16 ≈ 2^−30.5. This is an arithmetic computation; it relies on A5. The deployed PK.seed is not
uniform: it is the KDF output conditioned on `ma1Reject` being false (Part II §5.3, MA-3).

**Search procedure (requirement).**
- Start at the requested idx.
- If the slot is unusable, move to idx + 1. The whole slot is skipped, for LMS and SLH alike, so both keys of a lock
  come from the same idx.
- Search at most 64 consecutive slots. If none of them is usable, fail with no key.
- Fail if idx would exceed 2^32 − 1.
- A restore applies the same procedure, so it derives the same slots and the same lock roots.

**Lean definitions.** The Lean function `nextUsableIdx tag seed acct idx fuel` implements the search with a budget of
`fuel` slots. It returns `none` when the budget is spent, and it returns `none` at the first idx with `2^32 ≤ idx`
before testing that slot, so an index never wraps through the 4-byte encoding.
- [kernel] `Wallet.PQ.Kdf.nextUsableIdx_zero`.
  - Binders: `(tag seed : List UInt8) (a i : Nat)`.
  - Conclusion: `nextUsableIdx tag seed a i 0 = none`.
- [kernel] `Wallet.PQ.Kdf.nextUsableIdx_lt`.
  - Binders: `(tag seed : List UInt8) (acct : Nat)`, then `∀ (fuel idx i : Nat)`.
  - Hypothesis: `nextUsableIdx tag seed acct idx fuel = some i`.
  - Conclusion: `i < 2 ^ 32`.
- [kernel] `Wallet.PQ.Kdf.nextUsableIdx_usable`.
  - Binders and hypothesis: as `nextUsableIdx_lt`.
  - Conclusion: `slotUsable tag seed acct i = true`.
- [kernel] `Wallet.PQ.Kdf.nextUsableIdx_ge`.
  - Binders and hypothesis: as `nextUsableIdx_lt`.
  - Conclusion: `idx ≤ i ∧ i < idx + fuel`.
- [kernel] `Wallet.Keys.toBE_four_injective`.
  - Binders: `{a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : toBE 4 a = toBE 4 b)`.
  - Conclusion: `a = b`.
  - Reading (not a row): with `nextUsableIdx_lt`, two different returned indices have different 4-byte encodings in
    the KDF input. No theorem composes the two; this step is on paper (Part II §8).
- [kernel] `Wallet.PQ.ABI.nextUsableIdx_minimal`, `Wallet.PQ.ABI.nextUsableIdx_ge_2_32`, and `Wallet.PQ.ABI.nextUsableIdx_none_complete`.
  - Conclusions: `nextUsableIdx` never skips a usable slot (every `j` with `idx ≤ j < i` has `slotUsable = false` when `some i` is returned), returns `none` whenever `2^32 ≤ idx`, and returns `none` only when every slot in `[idx, min (idx + fuel) 2^32)` has `slotUsable = false`.
- [kernel] `Wallet.PQ.ABI.ma1Reject_iff`, `Wallet.PQ.ABI.ma1Reject16_iff`, `Wallet.PQ.ABI.ma1Reject16_short`, `Wallet.PQ.ABI.ma1Reject_false_disjoint`, and `Wallet.PQ.ABI.slotUsable_eq_ma1RejectW16`.
  - Conclusions: equate `ma1Reject` with the mathematical predicate of Part II §3.2 (`ofBE (pkSeed.take 4) < 2^11` and `ofBE ((pkSeed.drop 4).take 2)` in `< p` or the 7 LMS/reserved tags), prove concrete 6-byte prefix disjointness against `u32str r ++ u16str tag` when `ma1Reject pkSeed p = false`, characterize the length-checked `ma1Reject16` used by hardened `abiPqkDigestsNock` and `verifyOrLockBytes`, and prove `slotUsable` equals `!ma1RejectW16 (slhPkSeed (kdfOut ...))`.
- Remaining [not kernel] scope notes on slot search:
  - the host policy budget `fuel = 64` is a caller-supplied `UInt32` argument to `wallet_pq_next_usable_idx_nock` (hardened `wallet_pq_keygen_nock` checks one slot and refuses MA-1-rejected slots);
  - distinct-message injectivity across accounts relies on `acct < 2^32` (enforced by the `UInt32` ABI parameter) and on combining `nextUsableIdx_lt` with `toBE_four_injective` on paper (Part II §8).
- [executed] Boundary guards: a search started at `2^32` returns `none`; slot `2^32 − 1` of the test seed is usable,
  and a search started there returns it. Module: `Wallet.PQ.Kat.Ma1`.

**Evidence.**
- [executed] 30 boundary vectors for the predicate (at p_max = 83 and at p = 67), and the derived-slot usability bit,
  match vectors produced by a separate Python implementation (not an external publication). Module:
  `Wallet.PQ.Kat.Ma1` (library `PqWalletKat`, built in the default build). The module also keeps 8 derived rows under a
  second KDF tag next to the 8 under `nockchain-pq-v1`; they serve the domain-separation guards.
- [assumption] MA-1 (A3): see Part II §5.3.

#### 3.3 The randomiser C

RFC 8554 draws the LM-OTS randomiser C at random. This proposal derives it deterministically:

```
C_q = H(I ‖ u32(q) ‖ u16(0xFFFD) ‖ u8(0xff) ‖ SEED)        (Lean: LmsHash.prfC, cTag = 0xFFFD)
```

- The tags 0xFFFE and 0xFFFF are reserved: RFC 8554 Test Case 2 uses them for the HSS child SEED and I.
- A retried signature on the same (q, msg) is byte-identical.
- The parameter limit is p ≤ 0xFFFD.

**Claims.**
- [kernel] `Wallet.PQ.LmsHash.prfC_bytes`.
  - Section variables: `{n : ℕ} (h : LmsHash n)`.
  - Binders: `(I : Ident) (seed : Dig n) (q : ℕ)`.
  - Conclusion: `h.prfC I seed q = h.hd (I.toList ++ u32str q ++ [0xFF, 0xFD] ++ [0xFF] ++ seed.toList)`.
- [kernel] `Wallet.PQ.reserved_tag_ne_cTag`.
  - No binders.
  - Conclusion: `(0xFFFE : ℕ) ≠ cTag ∧ (0xFFFF : ℕ) ≠ cTag ∧ (0xFFFE : ℕ) ≠ 0xFFFF`.
- [kernel] `Wallet.PQ.reserved_tag_cell_ne`.
  - Section variables: `{n : ℕ} (P : LmsParams n)`.
  - Binders: `(hpC : P.ots.p ≤ cTag) {t : ℕ} (ht : t = 0xFFFE ∨ t = 0xFFFF) (q q' : ℕ)`.
  - Conclusion: `(∀ i, i < P.ots.p → cell q i ≠ cell q' t) ∧ cell q cTag ≠ cell q' t`.
- [kernel] `Wallet.PQ.lms_p_le_cTag`.
  - Binders: `(lw : ℕ) (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8)`.
  - Conclusion: `(lmotsSha256N32 lw).p ≤ cTag`.
- [kernel] `Wallet.PQ.lms_p_le_16`.
  - Binders: `(lw : ℕ) (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8)`.
  - Conclusion: `(lmotsSha256N32 lw).p ≤ 2 ^ 16`.

**Evidence.**
- [executed] `prfC` reproduces both C values of RFC 8554 Test Case 2 (top level q = 3, child q = 4). This shows that
  the test case was generated with this derivation. Module: `Wallet.PQ.Kat.PrfC` (library `PqWalletKat`, built in
  the default build).
- [executed] Deterministic-C signatures from the Lean signer (H5, keys derived by the Part II §3.1 KDF under the tag
  `nockchain-pq-v1` from the standard BIP-39 test seed) match a separate Python implementation byte for byte
  (self-generated vectors, not an external publication). Module: `Wallet.PQ.Kat.Signer` (library `PqWalletKat`, built
  in the default build).
- [executed] A mutation check (a deliberately altered input whose outcome is guarded; such identifiers are named
  `tooth…` in the KAT modules): with the tag 0xFFFE in place of 0xFFFD the signature changes, and the changed signature
  still verifies. Module: `Wallet.PQ.Kat.Signer` (library `PqWalletKat`, built in the default build).

**Random C.** [assumption] Uniform C (A6). The random-C theorems (`lms_euf_cma`, `rfc_euf_cma` and their corollaries)
assume that the signing oracle draws C uniformly. The proposed signer does not draw C; its theorems are the `*_det`
ones. An implementation that draws C must use the OS RNG.

### 4. The two-branch lock and its spend rules

This section is a consensus proposal, stated at the level of rules. It does not fix the exact noun layout of the
witness map. No [kernel] claim in this document is about a node.

#### 4.1 Lock

```
[%2 p=~[[%pqk 1 {H(lms-pk)}]] q=~[[%pqk 1 {H(slh-pk)}]]]
```

- `%2` is the version-2 lock: two spend conditions, p and q, and either may be satisfied.
- `[%pqk m {h …}]` is an m-of-n condition over a set of public-key hashes. Here m = 1 and the set has one element.
- `%pqk` is the atom 0x6b7170.
- The algorithm of each entry is bound by the tag inside `H(pk)` (Part II §2.7). Consensus does not fix "p = LMS". The wallet
  places the LMS key in p and the SLH key in q, and the lock root depends on that order. A restore must derive the same
  order.
- [executed] Swapping p and q changes the lock root and the first-name (Part II §2.7). Module: `Wallet.PQ.Kat.PqkDigest`.

**Optional hybrid.** The same Schnorr key hash `hp` is ANDed into both branches:

```
[%2 p=~[[%pkh 1 {hp}] [%pqk 1 {H(lms-pk)}]] q=~[[%pkh 1 {hp}] [%pqk 1 {H(slh-pk)}]]]
```

No branch is `%pkh`-only, and no branch is OR-ed with `%pkh`. "No `%pkh` branch" in the plain lock means that
neither branch consists of `%pkh` alone. No Lean statement covers the hybrid.

#### 4.2 Witness

A version-2 spend (`%2` spend) carries the version-1 witness plus a map `pqk`. The map goes from a key hash to an
entry `(pk, sig)`. Each of `pk` and `sig` is tagged `%lms-sha` or `%slh-sha` and carries pq-bytes (Part II §2.7).

#### 4.3 Spend rules

Terms:
- **reveal**: the spend condition that the spend satisfies is shown in the witness.
- **H_act**: the activation height of version-2 spends.
- **parent hash**: the hash of the input note, committed in each seed of the spend.

Rules:
- **V1.** A `%1` (version-1) spend never reveals a `%pqk` condition.
- **V2.** A `%2` spend must reveal at least one `%pqk` condition. With V1, an authorisation fits exactly one spend
  version, so it cannot be re-wrapped to change the transaction id.
- **P.** A `%2` spend that reveals no `%pkh` condition must carry no `%pkh` witness entries, so a relayer cannot add
  any. The hybrid lock reveals `%pkh` and is unaffected.
- **G.** Every `%2` spend is rejected before H_act.
- **A.** A `%2` spend checks the parent hashes of its inputs unconditionally.
- **`check:pqk`** for a condition `[%pqk m h]` and witness map `wit`, in this order:
  1. m ≥ 1;
  2. `|wit| = m`;
  3. the keys of `wit` are a subset of h;
  4. for each entry:
     - the pk tag equals the sig tag;
     - `H(pk)` equals the key;
     - the pq-bytes are canonical (Part II §2.7) with the exact lengths of the whitelist (Part II §2.2);
     - signature verification runs last.
- `sig-hash` is per input, so a transaction with n inputs on one LMS key consumes n leaves. The tx-wide `"nockchain-pqk-t1"` framing in Part II §2.5 (`wallet_pq_pqk_tx_msg` / `isTxWide = 1`) is reserved for a future consensus specification; §4 spend rules reject it.

**Chain splits.** [assumption] (A16) After a chain split, a `%2` signature on a pre-split note is valid on both sides,
exactly as a Schnorr signature is. This rests on `sig-hash` being the same on both sides. No consensus change is
proposed.

**Enforcement.** [assumption] (A11) The consensus implementation enforces these rules independently of any external ABI. The hardened Lean exports (`wallet_pq_lms_verify_bip`, `wallet_pq_or_verify`, `wallet_pq_pqk_digests_nock`) also enforce the H5/H10 W4 whitelist and MA-1 checks, whereas legacy `wallet_pq_lms_verify` accepts all 20 RFC SHA-256 N32 sets (Part II §2.8).

### 5. Security statements

All theorems in this section are classical (no QROM). Their reductions are non-tight. They bound success
probabilities and state nothing about running time.

**Reduction cost.** Each bound has the form Adv(A) ≤ Σ Adv(B(A)).
- [not kernel] For each reduction B, B makes the same oracle queries as A plus the local work listed here; by inspection, not
  kernel. The local work is: bookkeeping per signing query for `Bmsg` and `BprfDet`; one evaluation of the chain, public-key,
  leaf or interior hash per challenge target for `Bchain`, `Bpk`, `Bleaf` and `Bintr`; and the extraction of one
  forgery witness from A's output for every B.
- [assumption] (A10) Events that a reduction decides under `open scoped Classical` (in `ReducePrf`, `PrfC`,
  `MemoCounter`, `DetWallet`, `RfcEuf` and `Games`) are assumed to be efficiently decidable. This is by inspection of the source; no
  theorem states it.

[assumption] (A10) The reductions `Bpre` and `Bud` sample a uniform table `Cell → Dig n` over 2^48 cells at the start of
their choose phase, and the hybrid games use such a table as the PRF key. They are efficient only if the table is
sampled lazily, cell by cell on first use. `Bprf`, `BprfDet` and `BprfWin` query the PRF oracle instead of sampling a
table. The lazy-sampling step is stated, not formalised.

#### 5.1 LMS EUF-CMA

**Section variables.** The generic theorems below have the section variables `{n : ℕ} (h : LmsHash n)
(P : LmsParams n)`. The `*_sha256` theorems instead fix `n = 32` and `h = sha256Hash`, and take the height `hh` and
width `lw` as explicit binders with `P = lmsSha256M32 hh (lmotsSha256N32 lw)`. `bytesFreshAdvantage_le` uses only the
generic section variables.

**Bound shape `RHS(B)`** for a reduction family B (`lmsRhs` in Lean):

```
prfAdvantage (seedPrf h) (Bprf)
+ SM_DT_RTCR(Bmsg)
+ SM_DT_TCR(Bchain) + SM_DT_TCR(Bpk) + SM_DT_TCR(Bleaf) + SM_DT_TCR(Bintr)
+ Σ_{q < 2^h} Σ_{i < p} ( Σ_{α < P.ots.w − 1} SM_DT_PRE(Bpre q i α) + Σ_{k < P.ots.w − 2} SM_DT_UD(Bud q i k) )
```

- Notation. `prfAdvantage` is the advantage of a distinguisher against a pseudorandom function (PRF). The terms
  `SM_DT_*` are advantages against hash-function security notions, each for a single function, many targets and
  distinct tweaks (domain separation): `TCR` is target collision resistance, `RTCR` its randomised variant (for the
  message hash, which takes the randomiser C), `PRE` is preimage resistance and `UD` is undetectability. The `B…` are
  the reductions, which turn the adversary A into an adversary against one such notion. `p` is the number of chains and
  `w = P.ots.w`.
- `seedPrf h` is the PRF `SEED, (I, (q, i)) ↦ H(I ‖ u32 q ‖ u16 i ‖ u8 0xff ‖ SEED)`, on cells `(q, i)` with
  q < 2^32 and i < 2^16. Its domain includes the C tag cells `(q, 0xFFFD)`, which the `*_det` theorems query.
- The SM-DT notions are the multi-target, domain-separated notions of HK22 Def. 4 and DKKW25 Def. 5, as cited in the
  VCVio source. HRS16 defines the multi-function notions. References are listed in Part II §11.
- `unforgeableAdvantage ProbCompRuntime.probComp A` is the EUF-CMA success probability of A.
- Query counts: Bprf makes 2^h·p PRF queries, BprfDet makes 2^h·p + 2^h, and BprfWin makes 2^h·p. These counts are
  read from the reduction definitions; no theorem states them. They are given as context, not as a claim.
- Target counts, read from the problem definitions in the reductions (`chainProb`, `mkProb`, `msgProb`, `preProb`,
  `udProb`); no theorem states them. With p the number of chains and w = `P.ots.w`:

  | Term | Reduction | Targets of one reduction | Number of such terms |
  |---|---|---|---|
  | `SM_DT_TCR(Bchain)` | `Bchain` | 2^h · p · (w − 1) | 1 |
  | `SM_DT_TCR(Bpk)` | `Bpk` | 2^h | 1 |
  | `SM_DT_TCR(Bleaf)` | `Bleaf` | 2^h | 1 |
  | `SM_DT_TCR(Bintr)` | `Bintr` | 2^h (declared; 2^h − 1 interior nodes occur) | 1 |
  | `SM_DT_RTCR(Bmsg)` | `Bmsg` | 2^h, with one retry | 1 |
  | `SM_DT_PRE(Bpre q i α)` | `Bpre` | 1 | 2^h · p · (w − 1) |
  | `SM_DT_UD(Bud q i k)` | `Bud` | 1 | 2^h · p · (w − 2) |

- [computed] At H10/W4 (h = 10, p = 67, w = 16): `Bchain` has 2^10 · 67 · 15 = 1,029,120 ≈ 2^20 targets; `Bpk`,
  `Bleaf`, `Bintr` and `Bmsg` have 1024 targets each; and the PRE and UD terms number
  2^10 · 67 · (15 + 14) = 2^10 · 67 · 29 = 1,989,632, about 2^21 (2^20.9). At H5/W4 they number
  2^5 · 67 · 29 = 62,176, about 2^16. This is the sense in which the bound is non-tight: it contains about 2^21
  single-target PRE and UD terms at the proposed height. The bound is a sum of such terms; it does not state a
  bit-security level for the LMS branch.

**Adversary classes and wrappers.**
- `UnforgeableAdversary (lmsAlg h P)`: a general EUF-CMA adversary. Its messages are `(leaf, bytes)` pairs, so the
  adversary picks the leaf.
- `LeafDistinct P (A.main pk)`: along every path, the adversary never asks for a signature at a leaf it has already
  used.
- `CounterAdversary`: supplies only messages. `counterWrap h P A` lets the wallet pick the leaf by its counter.
- `WalletAdversary`: also issues restore operations. `walletWrap` lets the modelled wallet answer them.
  - `WalletReleased P A` is the storage hypothesis. At every restore, every leaf released so far is below the restored
    counter.
- `CapAdversary` with `CapViewHonest P K A`: the capped wallet of Part II §6.2. At every restore, every confirmed leaf is in
  the restore's on-chain set.

**Random C.**
- [kernel] `Wallet.PQ.lms_euf_cma`.
  - Section variables: `{n} h P` and `(A : UnforgeableAdversary (lmsAlg h P))`.
  - Binders: `(hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16) (hA : ∀ pk, LeafDistinct P (A.main pk))`.
  - Conclusion: `unforgeableAdvantage ProbCompRuntime.probComp A ≤ RHS` at A.
- [kernel] `Wallet.PQ.lms_euf_cma_residual`.
  - Section variables: as `lms_euf_cma`.
  - Binders: `(hP : P.Valid) (hA : ∀ pk, LeafDistinct P (A.main pk))`.
  - Conclusion: the advantage is at most `SM_DT_RTCR(Bmsg) + the four TCR terms + Σ_q Σ_i chainPreAdv h P A q i`.
- [kernel] `Wallet.PQ.chainPre_sum_le`.
  - Section variables: as `lms_euf_cma`.
  - Binders: `(hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16)`.
  - Conclusion: `Σ_q Σ_i chainPreAdv h P A q i ≤ prfAdvantage (seedPrf h) (Bprf h P A) + Σ_q Σ_i (PRE and UD terms)`.
- [kernel] `Wallet.PQ.lms_euf_cma_counter`.
  - Binders: `(hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16) (A : CounterAdversary (n := n))`.
  - Conclusion: the advantage of `counterWrap h P A` is at most RHS at `counterWrap h P A`.
- [kernel] `Wallet.PQ.counterWrap_leafDistinct`.
  - Binders: `(A : CounterAdversary (n := n)) (pk : LmsPub n)`.
  - Conclusion: `LeafDistinct P ((counterWrap h P A).main pk)`.
- [kernel] `Wallet.PQ.lms_euf_cma_wallet`.
  - Binders: `(hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16) (A : WalletAdversary (n := n)) (hR : WalletReleased P A)`.
  - Conclusion: the same bound for `walletWrap h P A`.
- [kernel] `Wallet.PQ.walletWrap_leafDistinct`.
  - Binders: `(A : WalletAdversary (n := n)) (hA : WalletReleased P A) (pk : LmsPub n)`.
  - Conclusion: `LeafDistinct P ((walletWrap h P A).main pk)`.
- [kernel] `Wallet.PQ.lms_euf_cma_residual_counter`.
  - Binders: `(hP : P.Valid) (A : CounterAdversary (n := n))`.
  - Conclusion: the residual bound for `counterWrap h P A`.
- [kernel] `Wallet.PQ.lms_euf_cma_residual_wallet`.
  - Binders: `(hP : P.Valid) (A : WalletAdversary (n := n)) (hR : WalletReleased P A)`.
  - Conclusion: the residual bound for `walletWrap h P A`.
- [kernel] `Wallet.PQ.lms_euf_cma_sha256`.
  - Binders: `(hh : ℕ) (hhh : hh = 5 ∨ hh = 10 ∨ hh = 15 ∨ hh = 20 ∨ hh = 25) (lw : ℕ)
    (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8)
    (A : UnforgeableAdversary (lmsAlg sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw))))
    (hA : ∀ pk, LeafDistinct (lmsSha256M32 hh (lmotsSha256N32 lw)) (A.main pk))`.
  - Conclusion: RHS at the SHA-256 instance.
- [kernel] `Wallet.PQ.lms_euf_cma_sha256_counter`.
  - Binders: `(hh : ℕ) (hhh : …) (lw : ℕ) (hlw : …) (A : CounterAdversary (n := 32))`, with `hhh` and `hlw` as in
    `lms_euf_cma_sha256`.
  - Conclusion: `unforgeableAdvantage ProbCompRuntime.probComp (counterWrap sha256Hash P A) ≤` RHS at
    `counterWrap sha256Hash P A`, with `P = lmsSha256M32 hh (lmotsSha256N32 lw)`.
- [kernel] `Wallet.PQ.lms_euf_cma_sha256_wallet`.
  - Binders: `(hh : ℕ) (hhh : …) (lw : ℕ) (hlw : …) (A : WalletAdversary (n := 32)) (hR : WalletReleased …)`, with
    `WalletReleased` at `lmsSha256M32 hh (lmotsSha256N32 lw)`.
  - Conclusion: `unforgeableAdvantage ProbCompRuntime.probComp (walletWrap sha256Hash P A) ≤` RHS at `walletWrap sha256Hash P A`,
    with `P = lmsSha256M32 hh (lmotsSha256N32 lw)`.

**Deterministic C (the proposed signer).** `lmsAlgDet h P` signs with `C = h.prfC I SEED q`. `toRand h P A` is the
same adversary run against the uniform-C scheme, and `toDet` the converse.
- [kernel] `Wallet.PQ.lms_euf_cma_det`.
  - Section variables: `{n} h P`.
  - Binders: `(hP : P.Valid) (hpC : P.ots.p ≤ cTag) (A : UnforgeableAdversary (lmsAlgDet h P))
    (hA : ∀ pk, LeafDistinct P (A.main pk))`.
  - Conclusion: `adv ≤ prfAdvantage (seedPrf h) (BprfDet h P A) + prfAdvantage (seedPrf h) (BprfWin h P (toRand h P A))
    + RHS(toRand h P A)`.
- [kernel] `Wallet.PQ.lms_euf_cma_det_counter`.
  - Binders: `(hP : P.Valid) (hpC : P.ots.p ≤ cTag) (A : CounterAdversary (n := n))`.
  - Conclusion: the same bound for `toDet h P (counterWrap h P A)`.
- [kernel] `Wallet.PQ.lms_euf_cma_det_wallet`.
  - Binders: `(hP : P.Valid) (hpC : P.ots.p ≤ cTag) (A : WalletAdversary (n := n)) (hR : WalletReleased P A)`.
  - Conclusion: the same bound for `walletWrapDet h P A`.
- [kernel] `Wallet.PQ.lms_euf_cma_det_sha256`.
  - Section variables: `(hh lw : ℕ)`, with `P₀ := lmsSha256M32 hh (lmotsSha256N32 lw)`.
  - Binders: `(hhh : hh = 5 ∨ hh = 10 ∨ hh = 15 ∨ hh = 20 ∨ hh = 25) (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8)
    (A : UnforgeableAdversary (lmsAlgDet sha256Hash P₀)) (hA : ∀ pk, LeafDistinct P₀ (A.main pk))`.
  - Conclusion: `unforgeableAdvantage ProbCompRuntime.probComp A ≤ prfAdvantage (seedPrf sha256Hash)
    (BprfDet sha256Hash P₀ A) + prfAdvantage (seedPrf sha256Hash) (BprfWin sha256Hash P₀ (toRand sha256Hash P₀ A)) +
    RHS(toRand sha256Hash P₀ A)`.
- [kernel] `Wallet.PQ.lms_euf_cma_det_memo`.
  - Binders: `(hP : P.Valid) (hpC : P.ots.p ≤ cTag) (A : UnforgeableAdversary (lmsAlgDet h P))
    (hA : ∀ pk, NoLeafConflict P (A.main pk))`.
  - Conclusion: the `lms_euf_cma_det` bound at `memoWrap h P A`.
  - `NoLeafConflict` allows repeated queries of the same (leaf, bytes) pair and forbids two different byte strings on
    one leaf. `memoWrap` answers a repeated query from a cache.

**Memo-counter host model.** `MemoPolicy (LmsSig n)` is an abstract signature cache: a state, a lookup by message
bytes and a store, with no hypothesis relating them. `memoCounterWrap h P M A` answers each request from the cache if
the lookup hits; otherwise it signs at the next counter value. `memoCounterWrapR` is the same with random C.
- [kernel] `Wallet.PQ.lms_euf_cma_det_memoCounter`.
  - Binders: `(M : MemoPolicy (LmsSig n)) (hP : P.Valid) (hpC : P.ots.p ≤ cTag) (A : CounterAdversary (n := n))`.
  - Conclusion: the advantage of `memoCounterWrap h P M A` is at most
    `prfAdvantage (BprfDet …) + prfAdvantage (BprfWin (memoCounterWrapR …)) + RHS(memoCounterWrapR h P M A)`.
- [kernel] `Wallet.PQ.lms_euf_cma_memoCounter`.
  - Binders: `(M : MemoPolicy (LmsSig n)) (hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16) (A : CounterAdversary (n := n))`.
  - Conclusion: the advantage of `memoCounterWrapR h P M A` is at most RHS at it.
- [kernel] `Wallet.PQ.lms_euf_cma_det_memo_counter`.
  - Binders: `(M : MemoPolicy (LmsSig n)) (hP : P.Valid) (hpC : P.ots.p ≤ cTag) (A : CounterAdversary (n := n))`.
  - Conclusion: a bound on the advantage of `memoCounterWrap h P M A` whose reductions run at
    `memoWrap h P (memoCounterWrap h P M A)`. It is obtained through `lms_euf_cma_det_memo`.
- [kernel] `Wallet.PQ.lms_euf_cma_det_memoCounter_bytes`.
  - Binders: `(M : MemoPolicy (LmsSig n)) (hP : P.Valid) (hpC : P.ots.p ≤ cTag) (A : CounterAdversary (n := n))`.
  - Conclusion: `bytesFreshAdvantage h P (memoCounterWrap h P M A)` is at most the `lms_euf_cma_det_memoCounter`
    bound.
  - `bytesFreshAdvantage` counts a forgery only if its bytes were never signed at any leaf.
- [kernel] `Wallet.PQ.bytesFreshAdvantage_le`.
  - Section variables: `{n} h P`.
  - Binders: `(adv : UnforgeableAdversary (lmsAlgDet h P))`.
  - Conclusion: `bytesFreshAdvantage h P adv ≤ unforgeableAdvantage ProbCompRuntime.probComp adv`.
- [kernel] `Wallet.PQ.memoCounterWrap_leafDistinct`.
  - Binders: `(M : MemoPolicy (LmsSig n)) (A : CounterAdversary (n := n)) (pk : LmsPub n)`.
  - Conclusion: `LeafDistinct P ((memoCounterWrap h P M A).main pk)`.
- [kernel] `Wallet.PQ.memoCounterWrap_noLeafConflict`.
  - Binders: `(M : MemoPolicy (LmsSig n)) (A : CounterAdversary (n := n))`.
  - Conclusion: `∀ pk, NoLeafConflict P ((memoCounterWrap h P M A).main pk)`.

**Capped state** (Part II §6.2).
- [kernel] `Wallet.PQ.lms_euf_cma_cap`.
  - Section variables: `{n} h P (K : ℕ)`.
  - Binders: `(hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16) (A : CapAdversary (n := n)) (hR : CapViewHonest P K A)`.
  - Conclusion: RHS for `capWrap h P K A`.
- [kernel] `Wallet.PQ.lms_euf_cma_det_cap`.
  - Binders: `(hP : P.Valid) (hpC : P.ots.p ≤ cTag) (A : CapAdversary (n := n)) (hR : CapViewHonest P K A)`.
  - Conclusion: the deterministic-C bound for `capWrapDet h P K A`.

**Parameter hypotheses at the proposed sets.** At lw = 4:
- `hP` is discharged by `lms_valid_h5` and `lms_valid_h10` (Part II §2.1);
- `hp16` by `lms_p_le_16`;
- `hpC` by `lms_p_le_cTag` (Part II §3.3).

#### 5.2 RFC 8554 interface statements

In the RFC 8554 game the adversary queries messages, and the signer chooses the leaf by its counter.
`rfcAdvantage h P Sc A` is the success probability of a counter adversary A against a scheme `Sc` in that game.

- [kernel] `Wallet.PQ.rfc_euf_cma`.
  - Binders: `(hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16) (A : CounterAdversary (n := n))`.
  - Conclusion: `rfcAdvantage h P (lmsAlg h P) A ≤` RHS at `counterWrap h P A`. This uses random C, so it is not the
    proposed signer.
- [kernel] `Wallet.PQ.rfc_euf_cma_det`.
  - Binders: `(hP : P.Valid) (hpC : P.ots.p ≤ cTag) (A : CounterAdversary (n := n))`.
  - Conclusion: `rfcAdvantage h P (lmsAlgDet h P) A ≤` the deterministic-C bound at `toDet h P (counterWrap h P A)`.
- [kernel] `Wallet.PQ.rfc_euf_cma_wallet`.
  - Binders: `(hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16) (A : WalletAdversary (n := n)) (hR : WalletReleased P A)`.
  - Conclusion: `rfcAdvantageW h P (lmsAlg h P) A ≤` RHS at `walletWrap h P A`.
- [kernel] `Wallet.PQ.rfc_euf_cma_det_wallet`.
  - Binders: `(hP : P.Valid) (hpC : P.ots.p ≤ cTag) (A : WalletAdversary (n := n)) (hR : WalletReleased P A)`.
  - Conclusion: `rfcAdvantageW h P (lmsAlgDet h P) A ≤` the deterministic-C bound at `walletWrapDet h P A`: the
    `BprfDet` term is at `walletWrapDet h P A`, and every other term is at `toRand h P (walletWrapDet h P A)`.
- [kernel] `Wallet.PQ.rfc_euf_cma_sha256`.
  - Binders: `(hh : ℕ) (hhh : hh = 5 ∨ hh = 10 ∨ hh = 15 ∨ hh = 20 ∨ hh = 25) (lw : ℕ)
    (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8) (A : CounterAdversary (n := 32))`.
  - Conclusion: `rfcAdvantage sha256Hash (sha256P hh lw) (lmsAlg sha256Hash (sha256P hh lw)) A ≤` RHS at
    `counterWrap sha256Hash (sha256P hh lw) A`. Random C, so not the proposed signer.
- [kernel] `Wallet.PQ.rfc_euf_cma_det_sha256`.
  - Binders: the same as `rfc_euf_cma_sha256`.
  - Conclusion: `rfcAdvantage sha256Hash (sha256P hh lw) (lmsAlgDet sha256Hash (sha256P hh lw)) A ≤` the deterministic-C
    bound at `toDet sha256Hash (sha256P hh lw) (counterWrap sha256Hash (sha256P hh lw) A)`.
- [kernel] `Wallet.PQ.rfc_le_counter`.
  - Binders: `(Sc : SignatureAlg ProbComp (Leaf P × List UInt8) (LmsPub n) (LmsSec n) (LmsSig n))
    (hv : Sc.verify = (lmsAlg h P).verify) (A : CounterAdversary (n := n))`.
  - Conclusion: `rfcAdvantage h P Sc A ≤ unforgeableAdvantage ProbCompRuntime.probComp (counterWrapS h P Sc A)`.
- [kernel] `Wallet.PQ.rfcQ_eq_counter`.
  - Binders: as `rfc_le_counter`.
  - Conclusion: `rfcQAdvantage h P Sc A = unforgeableAdvantage ProbCompRuntime.probComp (counterWrapS h P Sc A)`.

**Byte level.**
- `verifyBytes_iff_sha256P` (Part II §2.4) has exactly the parameter hypotheses of `rfc_euf_cma_det_sha256`: every accepting
  byte triple is an accepting `(pub, msg, σ)` at an RFC SHA-256 set.
- No composed byte-level EUF-CMA theorem is proved (Part II §8).

#### 5.3 The OR lock in the random-oracle model

**Notation.** These names come from the Lean source and from VCVio, the probabilistic-computation library that the
package builds on. `ProbComp` is a computation that samples from a distribution; `OracleComp spec` is a computation
that may also query the oracles of `spec`. `SignatureAlg` is a signature scheme (keygen, sign, verify), and
`UnforgeableAdversary` an adversary in its EUF-CMA game. `KeygenSwap S₁ S₂ rt` says that running the two key
generations in either order gives the same distribution. `slhCore` is the SLH-DSA-SHA2-128s instance of the VCVio
primitives; `slhCore.PkSeed` is the type of `PK.seed` and `slhCore.Y` the type of the values that `optRand` returns (the `addrnd` of FIPS 205, Part II §5.3 below).
`simRo A` runs A and answers its random-oracle queries lazily. `liftD`, `polOf`, `af` and `ac` are explained where
they are used below. `getD 0` is "the value, or 0 when absent".

**Generic combiners.**
- [kernel] `Wallet.PQ.Or.orAlg_euf_cma`.
  - Section variables: `{ι : Type} {spec : OracleSpec ι}`;
    `(S₁ : SignatureAlg (OracleComp spec) M PK₁ SK₁ T₁) (S₂ : SignatureAlg (OracleComp spec) M PK₂ SK₂ T₂)
    (pol : M → Bool)`; `(A : UnforgeableAdversary (orAlg S₁ S₂ pol))`;
    `(v₁ : PK₁ → M → T₁ → Bool) (v₂ : PK₂ → M → T₂ → Bool) (d₁ : T₁) (d₂ : T₂)`;
    `(hv₁ : ∀ pk m s, S₁.verify pk m s = pure (v₁ pk m s))`; `(hv₂ : ∀ pk m s, S₂.verify pk m s = pure (v₂ pk m s))`.
  - Binders: `(rt : ProbCompRuntime (OracleComp spec)) (hswap : KeygenSwap S₁ S₂ rt)`.
  - Conclusion: `unforgeableAdvantage rt A ≤ unforgeableAdvantage rt (left S₁ S₂ pol A d₁) +
    unforgeableAdvantage rt (right S₁ S₂ pol A d₂)`.
  - `left … A d₁` is the adversary against S₁ that runs A, answers S₂ itself, and outputs its S₁ forgery (or the dummy
    signature d₁). `right … A d₂` is symmetric.
  - The hypotheses `hv₁` and `hv₂` require pure verifiers, so it does not apply to SLH-DSA, whose verifier queries the
    random oracle.
- [kernel] `Wallet.PQ.OrProb.orAlg_euf_cma_probComp`.
  - Binders: `(S₁ : SignatureAlg ProbComp M PK₁ SK₁ T₁) (S₂ : SignatureAlg ProbComp M PK₂ SK₂ T₂) (pol : M → Bool)
    (A : UnforgeableAdversary (orAlg S₁ S₂ pol)) (v₁ : PK₁ → M → T₁ → Bool) (v₂ : PK₂ → M → T₂ → Bool) (d₁ : T₁)
    (d₂ : T₂) (hv₁ : ∀ pk m σ, S₁.verify pk m σ = pure (v₁ pk m σ)) (hv₂ : ∀ pk m σ, S₂.verify pk m σ = pure (v₂ pk m σ))`.
  - Conclusion: the same bound in the `ProbComp` runtime, with `KeygenSwap` discharged.
- [kernel] `Wallet.PQ.RomRt.orK_euf_cma_rom`.
  - Binders: `(hs : OracleSpec ι) [DecidableEq ι] [∀ t : hs.Domain, SampleableType (hs.Range t)]
    (S₁ : SignatureAlg (OracleComp (unifSpec + hs)) M₁ PK₁ SK₁ T₁) (S₂ : SignatureAlg (OracleComp (unifSpec + hs)) M₂ PK₂ SK₂ T₂)
    (pol : M → Bool) (msg₁ : M → M₁) (msg₂ : M → M₂) (A : UnforgeableAdversary (orAlgK S₁ S₂ pol msg₁ msg₂))
    (key : M → K) (k₁ : M₁ → K) (k₂ : M₂ → K) (hk₁ : ∀ m, key m = k₁ (msg₁ m)) (hk₂ : ∀ m, key m = k₂ (msg₂ m))
    (d₁ : T₁) (d₂ : T₂) (hswap : KeygenSwap S₁ S₂ (ProbCompRuntime.rom hs))`.
  - Conclusion: `keyedAdvantage (ProbCompRuntime.rom hs) key A ≤
    unforgeableAdvantage (rom hs) (leftK … A d₁) + unforgeableAdvantage (rom hs) (rightK … A d₂)`.
  - `leftK` and `rightK` are the keyed analogues of `left` and `right`: the branch messages are `msg₁ m` and `msg₂ m`.
- [kernel] `Wallet.PQ.RomLift.romLift_adv_eq`.
  - Section variables: `{ι} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]`.
  - Binders: `(S : SignatureAlg ProbComp M PK SK T) (A : UnforgeableAdversary (S.map (liftRom hs)))`.
  - Conclusion: `unforgeableAdvantage (ProbCompRuntime.rom hs) A = unforgeableAdvantage ProbCompRuntime.probComp
    (simRo A)`. Here `simRo A` is the `ProbComp` adversary that runs A and simulates the random oracle lazily, from an
    empty cache.
- [kernel] `Wallet.PQ.OrKey.keyedAdvantage_le_unforgeableAdvantage`.
  - Binders: `{sigAlg : SignatureAlg (OracleComp spec) M PK SK T} (rt : ProbCompRuntime (OracleComp spec)) (key : M → K)
    (adv : UnforgeableAdversary sigAlg)`.
  - Conclusion: `keyedAdvantage rt key adv ≤ unforgeableAdvantage rt adv`.
  - `keyedAdvantage rt key adv` counts a forgery only if `key msg` differs from `key` of every signed message.

**LMS ∨ SLH-DSA-SHA2-128s: definitions.**
- Wallet messages are `M P = Option (Leaf P) × List UInt8`: an optional LMS leaf and the 56-byte message.
  - The branch policy is `pol m = m.1.isSome`.
  - The LMS side signs `(m.1.getD 0, m.2)`; the SLH side signs `0x00 :: 0x00 :: m.2`.
  - Freshness is keyed on `Prod.snd` (the 56 bytes).
- `slhS optRand pkSeedDist` is SLH-DSA-SHA2-128s as `romScheme` in the three-oracle ROM. `pkSeedDist : ProbComp
  slhCore.PkSeed` is the distribution from which keygen draws `PK.seed`; the headlines take it as a parameter, and the
  bound does not depend on it. `Wallet.PQ.OrSlh.slhSU optRand` is the instance with `PK.seed` uniform
  (`slhS optRand ($ᵗ slhCore.PkSeed)`).
  - `optRand : PublicKeyCore slhCore → ProbComp slhCore.Y` is evaluated once per signing call, on the public key, and
    gives `addrnd`.
  - It may depend on the public key and on fresh randomness. It may not depend on the secret key or the message.
  - So both `fun pk => pure pk.seed` (FIPS 205 deterministic signing) and a fresh uniform draw per call (hedged
    signing) are instances. The model covers both modes. The deployed C signer is hedged: `opt_rand` is 16 fresh bytes
    from the OS RNG, with no deterministic fallback. Deterministic signing (`opt_rand = PK.seed`) is used only by the
    known-answer tests (Part II §2.3).
- `lmsSlhOr h P optRand pkSeedDist := orAlgK ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist) (pol P) (msg₁ P)
  (msg₂ (P := P))`. `lmsSlhOrDet` is the same with `lmsAlgDet`.
- `d₁ : LmsSig n` and `d₂` are fixed dummy signatures that the reductions output when A's forgery is on the other
  branch. `d₂` does not appear in the bound; `d₁` is fixed and appears inside `leftK … A d₁` in the LMS reduction terms on the RHS.
- `A.RomQueryBound qh qs`: along every path, A makes at most `qh` queries to the hash oracles and at most `qs` queries
  to the signing oracle (both branches). Hash queries made inside signing and verification are not counted in `qh`.
- `IsQueryBound (A.main pk) [] (af P) (ac P)`: the leaf-freshness budget on LMS-branch signing queries. `af` and `ac`
  track the set of leaves asked so far; the budget holds iff no leaf `q` is asked twice in `some q` queries.
- `securityBound p card c r qh qs` is the formal SLH-DSA bound:
  `(qh + 1) · weightedTargetCoverBound p.h p.a p.k qs qh (qs / card) + (c · qh + (r + 1) · verifyInternalQueryBound p) / card`.
  - Here it is used with `p = vp128s.params`, `card = 256^16` (16-byte node values), `c = 2` and `r = 1`.
  - `c / card` is charged per adversary hash query, and `(r + 1) / card` per hash query of the verifier.
  - The first term bounds the chance that a forged message digest is covered by the digests of the `qs` signatures.

**LMS ∨ SLH-DSA-SHA2-128s: theorems.**
- [kernel] `Wallet.PQ.OrSlh.lmsSlhOr_euf_cma'`.
  - Section variables: `{n} h P`.
  - Binders: `(hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16) (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed) (A : UnforgeableAdversary (lmsSlhOr h P optRand pkSeedDist)) (d₁ : LmsSig n) (d₂ : GeneralScheme.SignatureCore vp128s slhCore)
    (qh qs : ℕ) (hb : A.RomQueryBound qh qs) (hA : ∀ pk, IsQueryBound (A.main pk) ([] : List (Leaf P)) (af P) (ac P))`.
  - Conclusion: `keyedAdvantage (ProbCompRuntime.rom (hashSpec slhCore)) Prod.snd A ≤
    lmsRhs h P (simRo (leftK … A d₁)) + securityBound vp128s.params (256 ^ 16) 2 1 qh qs`.
- [kernel] `Wallet.PQ.OrSlh.lmsSlhOr_euf_cma`.
  - Binders: as `lmsSlhOr_euf_cma'`, except that `hA` is
    `∀ pk, LeafDistinct P ((simRo (leftK ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist) (pol P)
    (msg₁ P) (msg₂ (P := P)) A d₁)).main pk)`.
  - Conclusion: the same.
  - The primed form replaces this hypothesis on the derived adversary with the budget `IsQueryBound … (af P) (ac P)` on
    A itself.
- [kernel] `Wallet.PQ.OrSlh.lmsSlhOr_euf_cma_sha256'` and `Wallet.PQ.OrSlh.lmsSlhOr_euf_cma_sha256`.
  - Binders: `(hh : ℕ) (hhh : hh = 5 ∨ hh = 10 ∨ hh = 15 ∨ hh = 20 ∨ hh = 25) (lw : ℕ)
    (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8) (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed) (A : UnforgeableAdversary (lmsSlhOr sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) optRand pkSeedDist)) (d₁ : LmsSig 32)
    (d₂ : GeneralScheme.SignatureCore vp128s slhCore) (qh qs : ℕ) (hb : A.RomQueryBound qh qs) (hA : …)`.
  - `hA` is the respective form above, at `P = lmsSha256M32 hh (lmotsSha256N32 lw)`.
- [kernel] `Wallet.PQ.OrSlhDet.lmsSlhOrDet_euf_cma'`.
  - Binders: as `lmsSlhOr_euf_cma'`, with `(hpC : P.ots.p ≤ cTag)` for `hp16` and `lmsSlhOrDet` for `lmsSlhOr`.
  - Conclusion: the deterministic-C LMS bound plus the same SLH term.
- [kernel] `Wallet.PQ.OrSlhDet.lmsSlhOrDet_euf_cma_sha256'`.
  - Binders: as `lmsSlhOr_euf_cma_sha256'`, with A against `lmsSlhOrDet sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw))
    optRand pkSeedDist`.

**Deployed verifier.** The deployed verifier takes the leaf from the LMS signature itself. `DeployedAdv P S₂` outputs
`(bytes, σ)` with `σ : LmsSig n ⊕ T₂`. `liftD P S₁ S₂ A` turns it into a keyed adversary that outputs
`((polOf σ, bytes), σ)`. `polOf σ` is `some σ.q` for an in-range LMS signature, and `none` otherwise. A pair
`(none, inl σ)` (no leaf, LMS signature) is verified as LMS at leaf 0 by the keyed scheme; see "Model artefact" below.
`deployedAdvantage` is the success probability against the deployed verifier, with freshness on the bytes.
- [kernel] `Wallet.PQ.OrDeploy.deployedOr_euf_cma`.
  - Section variables: `{n} h P`.
  - Binders: `(hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16) (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed) (A : DeployedAdv P (slhS optRand pkSeedDist)) (d₁ : LmsSig n) (d₂ : GeneralScheme.SignatureCore vp128s slhCore) (qh qs : ℕ)
    (hb : (liftD P ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist) A).RomQueryBound qh qs)
    (hA : ∀ pk, IsQueryBound ((liftD P ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist) A).main pk)
    ([] : List (Leaf P)) (af P) (ac P))`.
  - Conclusion: `deployedAdvantage …` is at most the LMS bound plus `securityBound vp128s.params (256 ^ 16) 2 1 qh qs`.
- [kernel] `Wallet.PQ.OrDeploy.deployedOr_euf_cma_det`.
  - Binders: as `deployedOr_euf_cma`, with `(hpC : P.ots.p ≤ cTag)` for `hp16` and `lmsAlgDet` for `lmsAlg`.
- [kernel] `Wallet.PQ.OrDeploy.deployed_le_keyed`.
  - Section variables: `{ι} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)] {n} h P`;
    `(S₁ : SignatureAlg (OracleComp (unifSpec + hs)) (Leaf P × List UInt8) (LmsPub n) SK₁ (LmsSig n))`;
    `(S₂ : SignatureAlg (OracleComp (unifSpec + hs)) (List UInt8) PK₂ SK₂ T₂)`;
    `(hv : ∀ (pk : LmsPub n) (q : Leaf P) (b : List UInt8) (σ : LmsSig n),
    S₁.verify pk (q, b) σ = pure (decide (σ.q = q.val) && P.verify h pk b σ))`.
  - `hv` is a section variable brought in by `include hv`; it is not a binder of the theorem as written. It says that
    the LMS branch verifies by `P.verify` and a leaf check. In the compiled statement it becomes a leading argument,
    so a caller supplies it, as `deployedOr_euf_cma` does (next sub-bullet).
  - `deployedOr_euf_cma` discharges `hv` with `lmsAlg_map_verify`, and `deployedOr_euf_cma_det` with
    `lmsAlgDet_map_verify`; both are proved in the source for the ROM lift of `lmsAlg` and of `lmsAlgDet`.
  - Binders: `(A : DeployedAdv P S₂)`.
  - Conclusion: `deployedAdvantage h P S₁ S₂ (ProbCompRuntime.rom hs) A ≤
    keyedAdvantage (ProbCompRuntime.rom hs) Prod.snd (liftD P S₁ S₂ A)`.

**Proposed parameters and the deployed key distribution.**
- [kernel] `Wallet.PQ.OrDeploy.deployedOr_euf_cma_det_sha256`: the headline at the proposed parameters.
  - Binders: `(hh : ℕ) (hhh : hh = 5 ∨ hh = 10) (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed)
    (A : DeployedAdv (lmsSha256M32 hh (lmotsSha256N32 4)) (slhS optRand pkSeedDist)) (d₁ : LmsSig 32)
    (d₂ : GeneralScheme.SignatureCore vp128s slhCore) (qh qs : ℕ)`, then `hb` and `hA` as in `deployedOr_euf_cma_det`
    at `P = lmsSha256M32 hh (lmotsSha256N32 4)` and `sha256Hash`.
  - Conclusion: `deployedAdvantage …` is at most the `lms_euf_cma_det` bound at `sha256Hash` plus
    `securityBound vp128s.params (256 ^ 16) 2 1 qh qs`. `P.Valid` and `p ≤ cTag` are discharged; `pkSeedDist` stays
    general.
- Definition `Wallet.PQ.OrSlhMa1.ma1PkSeedDist`: the modelled distribution of the deployed `PK.seed`, uniform on
  `{s : slhCore.PkSeed // ma1RejectW s.toList = false}` (`Subtype.val` of a uniform draw on the subtype). It is a
  definition, not a claim: that it is uniform on that subtype is read from the definition (see the tie below), and
  its `#print axioms` row only shows the axioms of the definition.
- [kernel] `Wallet.PQ.OrSlhMa1.ma1PkSeedDist_support`.
  - No binders.
  - Conclusion: `∀ s ∈ support ma1PkSeedDist, ma1RejectW s.toList = false`.
- [kernel] `Wallet.PQ.OrSlhMa1.deployedOr_euf_cma_det_ma1`: `deployedOr_euf_cma_det` at `pkSeedDist := ma1PkSeedDist`.
  - Binders: `{n : ℕ} (h : LmsHash n) (P : LmsParams n) (hP : P.Valid) (hpC : P.ots.p ≤ cTag)
    (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y) (A : DeployedAdv P (slhS optRand ma1PkSeedDist))
    (d₁ : LmsSig n) (d₂ : GeneralScheme.SignatureCore vp128s slhCore) (qh qs : ℕ)`, then `hb` and `hA` at
    `slhS optRand ma1PkSeedDist`.
  - Conclusion: as `deployedOr_euf_cma_det`, with `slhS optRand ma1PkSeedDist`.
- Definition `Wallet.PQ.OrSlh.slhSU`: the uniform-`PK.seed` instance of `slhS`. It is a definition, not a claim; its
  row shows the axioms of the definition.
- The headlines hold for every `pkSeedDist`, so the bound is the same at the uniform and at the deployed distribution.
  Instantiating `deployedOr_euf_cma_det_sha256` with `pkSeedDist := ma1PkSeedDist` gives the bound at the proposed
  SHA-256 H5/H10 W4 sets and the modelled deployed `PK.seed` distribution together (an instance of that theorem; no separate row).
  What is not covered is how the deployed `PK.seed` comes to have that distribution (MA-3 below).
- The MA-1 tie has three parts, with three different labels:
  - [kernel] The predicate: `ma1PkSeedDist_support` is stated with `ma1RejectW`, and `ma1Reject_iff`, `ma1Reject_false_disjoint`, and `slotUsable_eq_ma1RejectW16` (Part II §3.2) formally equate `ma1Reject` to the Part II §3.2 predicate, prove 6-byte prefix disjointness, and link `slotUsable` to `ma1RejectW16`.
  - [by reading] The byte conversion `PkSeed → List UInt8` (`s.toList`), and the uniformity of the subtype sampler
    (`SampleableType.subtype`), are read from the definitions; no row states them.
  - [assumption] The KDF as a PRF: that the deployed PK.seed is distributed as `ma1PkSeedDist` (MA-3).

**Memo-counter OR host.** `OrCounterAdv P S₂` asks for a branch and bytes, never a leaf. `orMemoCounterWrap` answers
an LMS request from a full memo of released signatures, or else at the next counter value. `orMemoCounterWrapPol`
does the same for an arbitrary memo policy `mpol : MemoPolicy (LmsSig n ⊕ _)`. All eight theorems below have no
leaf-budget hypothesis; only `hb` remains.
- [kernel] `Wallet.PQ.OrMemo.deployedOr_euf_cma_det_memo`.
  - Section variables: `{n : ℕ} (h : LmsHash n) (P : LmsParams n)`.
  - Binders: `(hP : P.Valid) (hpC : P.ots.p ≤ cTag) (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed) (A : OrCounterAdv P (slhS optRand pkSeedDist)) (d₁ : LmsSig n) (d₂ : GeneralScheme.SignatureCore vp128s slhCore) (qh qs : ℕ)
    (hb : (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
    (orMemoCounterWrap P (slhS optRand pkSeedDist) A)).RomQueryBound qh qs)`.
  - Conclusion: the deployed advantage of `orMemoCounterWrap P (slhS optRand pkSeedDist) A` is at most the deterministic-C LMS
    bound plus the SLH term.
- [kernel] `Wallet.PQ.OrMemo.deployedOr_euf_cma_memo`.
  - Section variables: `{n : ℕ} (h : LmsHash n) (P : LmsParams n)`.
  - Binders: as above, with `(hp16 : P.ots.p ≤ 2 ^ 16)` for `hpC` and `lmsAlg` for `lmsAlgDet`.
- [kernel] `Wallet.PQ.OrMemo.lmsSlhOrDet_euf_cma'_memo`.
  - Section variables: `{n : ℕ} (h : LmsHash n) (P : LmsParams n)`.
  - Binders: as `deployedOr_euf_cma_det_memo`.
  - Conclusion: on `keyedAdvantage … Prod.snd`.
- [kernel] `Wallet.PQ.OrMemo.lmsSlhOr_euf_cma'_memo`.
  - Section variables: `{n : ℕ} (h : LmsHash n) (P : LmsParams n)`.
  - Binders: as `deployedOr_euf_cma_memo`.
  - Conclusion: on `keyedAdvantage`.
- [kernel] `Wallet.PQ.OrMemo.deployedOr_euf_cma_det_memoPol`.
  - Section variables: `{n : ℕ} (h : LmsHash n) (P : LmsParams n)`.
  - Binders: `(hP : P.Valid) (hpC : P.ots.p ≤ cTag) (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed) (mpol : MemoPolicy (LmsSig n ⊕ _)) (A : OrCounterAdv P (slhS optRand pkSeedDist)) (d₁ : LmsSig n)
    (d₂ : GeneralScheme.SignatureCore vp128s slhCore) (qh qs : ℕ)
    (hb : (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
    (orMemoCounterWrapPol P (slhS optRand pkSeedDist) mpol A)).RomQueryBound qh qs)`.
- [kernel] `Wallet.PQ.OrMemo.deployedOr_euf_cma_memoPol`.
  - Section variables: `{n : ℕ} (h : LmsHash n) (P : LmsParams n)`.
  - Binders: as `deployedOr_euf_cma_det_memoPol`, with `(hp16 : P.ots.p ≤ 2 ^ 16)` and `lmsAlg`.
- [kernel] `Wallet.PQ.OrMemo.lmsSlhOrDet_euf_cma'_memoPol`.
  - Section variables: `{n : ℕ} (h : LmsHash n) (P : LmsParams n)`.
  - Binders: as `deployedOr_euf_cma_det_memoPol`, including `mpol`.
  - Conclusion: on `keyedAdvantage`.
- [kernel] `Wallet.PQ.OrMemo.lmsSlhOr_euf_cma'_memoPol`.
  - Section variables: `{n : ℕ} (h : LmsHash n) (P : LmsParams n)`.
  - Binders: as `deployedOr_euf_cma_memoPol`, including `mpol`.
  - Conclusion: on `keyedAdvantage`.
- [kernel] `Wallet.PQ.OrMemo.orMemoCounterWrap_af`.
  - Section variables: `{ι} {spec} {n} (P : LmsParams n)`;
    `(S₁ : SignatureAlg (OracleComp spec) (Leaf P × List UInt8) (LmsPub n) SK₁ (LmsSig n))`;
    `(S₂ : SignatureAlg (OracleComp spec) (List UInt8) PK₂ SK₂ T₂)`.
  - Binders: `(A : OrCounterAdv P S₂)`.
  - Conclusion: `∀ pk, IsQueryBound ((liftD P S₁ S₂ (orMemoCounterWrap P S₂ A)).main pk) ([] : List (Leaf P)) (af P)
    (ac P)`.
- [kernel] `Wallet.PQ.OrMemo.orMemoCounterWrapPol_af`.
  - Binders: `(pol : MemoPolicy (LmsSig n ⊕ T₂)) (A : OrCounterAdv P S₂)`.
  - Conclusion: the same, for `orMemoCounterWrapPol P S₂ pol A`.

**Query-budget transport.**
- [kernel] `Wallet.PQ.RomQB.romQueryBound_rightK`.
  - Section variables: `{ι : Type} {hs : OracleSpec ι}`.
  - Binders: `(S₁ : SignatureAlg (OracleComp (unifSpec + hs)) M₁ PK₁ SK₁ T₁)
    (S₂ : SignatureAlg (OracleComp (unifSpec + hs)) M₂ PK₂ SK₂ T₂) (pol : M → Bool) (msg₁ : M → M₁) (msg₂ : M → M₂)
    (hkg : IsQueryBoundP S₁.keygen (fun t => t.isRight) 0)
    (hsg : ∀ pk sk m, IsQueryBoundP (S₁.sign pk sk m) (fun t => t.isRight) 0)
    (A : UnforgeableAdversary (orAlgK S₁ S₂ pol msg₁ msg₂)) (d₂ : T₂) {qh qs : ℕ} (hA : A.RomQueryBound qh qs)`.
  - Conclusion: `(rightK S₁ S₂ pol msg₁ msg₂ A d₂).RomQueryBound qh qs`.
- [kernel] `Wallet.PQ.RomQB.romQueryBound_rightK_lift`.
  - Section variables: `{ι : Type} {hs : OracleSpec ι}`.
  - Binders: `[DecidableEq ι] [∀ t, SampleableType (hs.Range t)] (S : SignatureAlg ProbComp M₁ PK₁ SK₁ T₁)
    (S₂ : SignatureAlg (OracleComp (unifSpec + hs)) M₂ PK₂ SK₂ T₂) (pol : M → Bool) (msg₁ : M → M₁) (msg₂ : M → M₂)
    (A : UnforgeableAdversary (orAlgK (S.map (Wallet.PQ.RomLift.liftRom hs)) S₂ pol msg₁ msg₂))
    (d₂ : T₂) {qh qs : ℕ} (hA : A.RomQueryBound qh qs)`.
  - Conclusion: the same, for a lifted `ProbComp` first scheme.

**Numeric reading of the SLH term.** The term is `securityBound vp128s.params (256^16) 2 1 qh qs`.
- [computed, exact, not kernel] The SLH term is:
  - about 2^-63 (log2 -62.99 at qs = 2^64; strictly above 2^-63) at qh = 2^64, for qs ∈ {2^10, 2^20, 2^64};
  - about 2^-47 (strictly above 2^-47) at qh = 2^80, qs = 2^10.
  - Formula. For a given (qh, qs), the exact value is the rational
    `v = rationalValue (securityBoundEval vp128s.params (256 ^ 16) 2 1 qh qs)`, which `slhFloor_eq` (below) equals
    `securityBound vp128s.params (256^16) 2 1 qh qs`; log2 v is the base-2 logarithm of that rational. The "about"
    values above are v at the listed (qh, qs), rounded to the power of two shown.
  - Reproduction. The package contains no command that prints v or log2 v. The figure log2 = -62.99 is not checked by
    any guard or theorem of the package. To recompute it, evaluate the expression for v at qh = 2^64, qs = 2^64 in a
    Lean file that imports `Wallet.PQ.Kat.SlhFloor`, and take the base-2 logarithm of the resulting fraction. The
    guards below check only the brackets.
- [executed] The default build checks the bracket 2^-63 < v ≤ 2^-62 (resp. 2^-47 < v ≤ 2^-46) by `#guard`s in
  `Wallet/PQ/Kat/SlhFloor.lean`, on VCVio's exact evaluator `securityBoundEval`. The guard is a conservative bracket,
  not the value. It checks (qh, qs) = (2^64, 2^10), (2^64, 2^20) and (2^64, 2^64) against the first bracket, and
  (2^80, 2^10) against the second.
- [kernel] `Wallet.PQ.Kat.SlhFloor.slhFloor_eq`.
  - Binders: `(qh qs : ℕ)`.
  - Conclusion: `rationalValue (securityBoundEval vp128s.params (256 ^ 16) 2 1 qh qs) =
    securityBound vp128s.params (256 ^ 16) 2 1 qh qs`. It ties the evaluator that the guards run to the symbolic
    `securityBound` of the theorems.
- [not kernel] **Security level.** The lock is as strong as its weaker branch. That is SLH-DSA-SHA2-128s (NIST
  category 1). The N32 LMS branch does not raise the level of the lock.

**Modelling assumptions of the OR theorems.** They enter at the model definitions `lmsSlhOr`, `slhS` and keygen.
- [assumption] **MA-1** (A3). The LMS hash calls (SHA-256 with RFC 8554 prefixes) and the SLH-DSA hash calls are
  modelled as independent. This is a ROM heuristic, argued on paper with the key rule of Part II §3.2.
- [assumption] **MA-2** (A2). SHA-256 inside SLH-DSA is modelled by three random oracles. In `romScheme`, secret-value
  derivation and `PRF_msg` are oracle queries too, and SHA-256 is one monolithic oracle. In the OR theorems the same
  SHA-256 is a fixed function on the LMS side and a random oracle on the SLH side.
- [assumption] **MA-3** (A4). The LMS keys (SEED, I) and the SLH keys (SK.seed, SK.prf) are independent and uniform, and
  the deployed PK.seed is the KDF output, modelled as uniform conditioned on ¬ma1RejectW; this treats the KDF as a PRF
  and is not kernel-checked. `ma1PkSeedDist` covers the conditioning only. This rests on A5 (Part II §3.1).

**Model artefact.** In the keyed OR scheme, the message `(none, b)` paired with an LMS signature is verified as LMS at
leaf 0 (`getD 0`). The theorems cover this case. The deployed verifier dispatches by `polOf` instead, and the deployed
theorems are about that verifier.

#### 5.4 Byte-level ties for signing

- [kernel] `Wallet.PQ.Signer.lmsSignDet_eq_alg`.
  - Binders: `(key : LmsKey) (q : ℕ) (hq : q < 2 ^ key.P.h) (msg : List UInt8)`.
  - Conclusion: `(lmsAlgDet sha256Hash key.P).sign (lmsPubOf key) (lmsSecOf key q) (⟨q, hq⟩, msg) =
    pure (lmsSignDet key q msg)`.
- [kernel] `Wallet.PQ.Signer.selfVerify_signDet`.
  - Binders: `(key : LmsKey) (q : ℕ) (hq : q < 2 ^ key.P.h) (msg : List UInt8)`.
  - Conclusion: `selfVerify key q msg (lmsSignDet key q msg) = true`.
- The exported keygen and sign functions are tied to these definitions by the rows of Part II §2.8.

**SLH-DSA signing.**
- The proposal signs with a C implementation of FIPS 205 and checks every SLH signature with the Lean verifier before
  release. The C signer is hedged, pure-mode: `opt_rand` is 16 fresh bytes from the OS RNG, with no deterministic
  fallback. The SLH-DSA signer of the formal Lean library, run in deterministic mode, is used only in the KAT of Part II §2.3;
  no theorem ties any signer to the model's signing oracle.
- [executed] A 200-sample verify-only differential: every signature from the C signer was accepted by the Lean
  verifier. Produced outside the Lean library by a host test (no Lean module). The host test and the C signer are
  not part of this package, so the result cannot be reproduced from it.
- The C signer is not the model's signing oracle. Its correctness and key confidentiality are assumptions (A17).
- The tie between the SLH byte verifier (concrete SHA-2) and the ROM model `slhS` is only the KATs of Part II §2.3
  (`Wallet.PQ.Kat.Slh128s` in `PqWalletKatSlh`, and `Wallet.PQ.ABI.SlhKat`). Neither is part of the default build; run them with `lake build PqWalletKatSlh` and `lake exe slh_kat` (Part II §9.2).

### 6. State: counter, persist-before-release, restore and key caps

The results in this section are in the model. Host conformance is out of scope (Part II §10).

Terms. The **journal** is the host's durable record of the `(leaf, message)` pairs that it has reserved. A **restore**
rebuilds the wallet from the seed alone. A **sweep** moves funds from the old keys to keys of a new seed, and a
**rotation** is the whole sequence of a new mnemonic, its acknowledgement and the sweep (Part II §6.1). The Lean models are
lists of operations of four types: `KOp` (the ROT and key-cap models), `WOp` (the counter wallet), `COp` (the capped counter)
and `VOp` (operations against chain views). `Nodup` says that a list has no repeated element. A reported leaf list that
is `Nodup` means that no leaf was used twice.

#### 6.1 Requirements on the signer host

These requirements enter the results through assumptions A7 and A8 (Part II §7).

**Persist-before-release.** To sign the request `msg`:
1. Reserve the pair `(q, msg)` durably, with q the next unused leaf. The journal records the planned message together
   with the leaf.
2. Sign `msg` at q with deterministic C.
3. Self-verify, including `σ.q = q`.
4. Persist σ (fsync: force the data to stable storage).
5. Release σ.

Retries:
- A request whose bytes were already signed returns the stored σ from a byte-keyed memo.
- After a crash between steps 1 and 4, the host may only re-sign the recorded `(q, msg)`. It must never sign other
  bytes at that q.

**One-way restore lock (rule ROT).**
- Any restore from the seed locks the LMS branch for that seed before any other action.
- The lock is persistent and fail-closed: a missing or corrupt state file reads as locked.
- LMS signing resumes only under a new seed: a new mnemonic is created and acknowledged, and the funds are swept to it.
- SLH-DSA still signs while LMS is locked.
- **Bootstrap.** Creating a new wallet writes a fresh state file. That file records origin = created and LMS enabled,
  and it is fsynced before the first key is handed out. A restore writes a locked file instead. The fail-closed rule
  applies only to an existing directory whose state file is missing or corrupt.

**Fresh hand-out.** A newly opened LMS key index is fresh with respect to a never-cleared list of every index ever
opened.

**Entropy.** A new seed comes from the OS RNG.

**No rollback.** There is no hand edit, copy or rollback of a live wallet directory, and one process runs per
directory.

**Stored public key.** The stored LMS public key is trusted state. Before reserving a leaf, the host compares the
caller's verify key with the stored public key (the pre-reserve check).

#### 6.2 Model results

**ROT, the proposed restore rule.**

The model is a list of operations `KOp`:
- `fund k`;
- `sign k m`;
- `confirm k l`;
- `lose keep`: drop the journals not kept;
- `restore d oc ma`: a restore with per-key disk counters d, on-chain leaves oc and MA-1 predicate ma;
- `handout ma`: open a new key.

`rrun h K pick ops` runs them from the empty state. Each key keeps a capped counter with tree height h and in-flight cap
K. `pick` chooses the next key to open from the list of indices opened so far. `issued` is the list of (key, leaf) pairs
signed.

- [kernel, in the model] `Wallet.PQ.rot_no_sign_after_restore`.
  - Binders: `(h K : ℕ) (pick : List ℕ → (ℕ → Bool) → ℕ) (pre post : List KOp) (d : ℕ → ℕ) (oc : ℕ → List ℕ)
    (ma : ℕ → Bool)`.
  - Conclusion: `(rrun h K pick (pre ++ KOp.restore d oc ma :: post)).issued = (rrun h K pick pre).issued`. After any
    restore, nothing more is issued.
- [kernel, in the model] `Wallet.PQ.rot_key_leaves_nodup`.
  - Binders: `(h K : ℕ) (R : RRule) (ops : List KOp)`.
  - `RRule` is a pick function with `fresh : ∀ l j, pick l j ∉ l`.
  - Conclusion: `(rrun h K R.pick ops).issued.Nodup`.
  - There is no chain or view hypothesis. K enters only through the per-key counter step.
- [kernel, in the model] `Wallet.PQ.rotTrace_nonvacuous`.
  - No binders.
  - Conclusion: on a fixed trace at h = 4, K = 4 with pick = `maxPick` (one above the largest listed index), `issued`
    is non-empty, and it equals the `issued` of the trace's first seven operations (`rotTracePre = rotTrace.take 7`,
    which ends with the restore). So the sign after the restore issues nothing.
- [kernel, in the model] `Wallet.PQ.keycap_reopen_dup`.
  - No binders.
  - Conclusion: `¬ (krun 4 4 maxKRule.pick reopenTrace).issued.Nodup`.
  - What the row shows. `reopenTrace` is `handout; sign 1 []; lose all; handout; sign 1 [1]`. It signs key 1 without
    funding it, so it violates `SignDeep`, the hypothesis of `key_leaves_nodup` (rule C, below). On it, `krun` issues
    `[(1, 0), (1, 0)]` (also checked by an executed `#guard` in `Wallet.PQ.RotWitness`, library `PqWallet`). So the row shows that `SignDeep` cannot be dropped from
    `key_leaves_nodup`: under freshness against chain-seen keys alone, a duplicate is reachable. It does not refute
    `key_leaves_nodup`, whose hypotheses the trace does not meet.
  - ROT's never-cleared `listed` set removes the need for `SignDeep`: `rot_key_leaves_nodup` has no trace hypothesis.
    The row does not run `reopenTrace` under ROT.
  - `maxKRule` is built from the freshness lemma of `maxPick`, so that lemma is in this row's axiom closure.

**Counter wallet.**
- [kernel, in the model] `Wallet.PQ.wallet_leaves_nodup`.
  - Binders: `(h : ℕ) (ops : List WOp) (hno : ∀ op ∈ ops, ¬ op.IsRestore)`.
  - Conclusion: `(issuedLeaves (WState.run h ops)).Nodup ∧ ∀ x ∈ issuedLeaves (WState.run h ops), x < 2 ^ h`.
- [kernel, in the model] `Wallet.PQ.wallet_leaves_nodup_restore`.
  - Binders: `(h : ℕ) (ops : List WOp) (hrel : WState.ReleasedWithin h WState.init [] ops)`.
  - Conclusion: the same.

**Capped counter.** At most K signatures are in flight beyond the last confirmed leaf. `COp.restoreFrom d onChain`
restores with disk counter d and on-chain leaves `onChain`. `chainNext onChain` is one more than the largest leaf in
`onChain` (0 if empty). `CState.ViewHonest h K CState.init ops` says that at every restore every confirmed leaf is in
`onChain`.
- [kernel, in the model] `Wallet.PQ.cap_leaves_nodup`.
  - Binders: `(h K : ℕ) (ops : List COp) (hv : CState.ViewHonest h K CState.init ops)`.
  - Conclusion: `(CState.run h K ops).2.Nodup ∧ ∀ x ∈ (CState.run h K ops).2, x < 2 ^ h`.

The next four rows share the binders `(h K : ℕ) (pre : List COp) (d : ℕ) (onChain : List ℕ) (rest : List COp)
(hv : CState.ViewHonest h K CState.init (pre ++ COp.restoreFrom d onChain :: rest))`.
- [kernel, in the model] `Wallet.PQ.cap_released_within`.
  - Conclusion: every leaf released before the restore is in `onChain` or `< chainNext onChain + K`.
- [kernel, in the model] `Wallet.PQ.cap_released_not_onChain`.
  - Conclusion: every leaf released before the restore that is not in `onChain` is `< chainNext onChain + K`.
- [kernel, in the model] `Wallet.PQ.cap_releasedWithin_form`.
  - Conclusion: every leaf released before the restore is `< d`, or in `onChain`, or
    `< max d (chainNext onChain) + K`.
- [kernel, in the model] `Wallet.PQ.cap_restore_next_fresh`.
  - Conclusion: every leaf released before the restore is below the restored counter `next`.
- [kernel, in the model] `Wallet.PQ.cap_restore_zero_sound`.
  - Binders: `(h K : ℕ) (pre post : List COp) (onChain : List ℕ)
    (hv : CState.ViewHonest h K CState.init (pre ++ COp.restoreFrom 0 onChain :: post))`.
  - Conclusion: three facts for a restore with disk counter 0:
    - the whole run issues distinct leaves;
    - released leaves not on chain are `< chainNext onChain + K`;
    - the restored `next` equals `chainNext onChain + K`.

**Chain views.**
- [kernel, in the model] `Wallet.PQ.ChainView.viewHonest_of_noDeepReorg`.
  - Binders: `(h K D : ℕ) (vs : List View) (ops : List VOp) (hR : NoDeepReorg D vs) (hO : Ordered vs 0 ops)`.
  - Conclusion: `CState.ViewHonest h K CState.init (ops.map (VOp.toCOp D vs))`. If no reorg is deeper than D and the
    operations are ordered against the views, then reading confirmations at depth ≥ D gives an honest view.
- [kernel, in the model] `Wallet.PQ.ChainView.cap_leaves_nodup_views`.
  - Binders: the same.
  - Conclusion: the `cap_leaves_nodup` conclusion for `ops.map (VOp.toCOp D vs)`.

**Witnesses.** These are fixed traces at h = 5, K = 4, D = 10, with a non-empty deep set at the restore (the leaves
confirmed at depth at least D, read through `confAt D`).
- [kernel, in the model] `Wallet.PQ.RestoreWitness.witness_noDeepReorg`.
  - No binders.
  - Conclusion: `NoDeepReorg 10 vs`.
- [kernel, in the model] `Wallet.PQ.RestoreWitness.witness_viewHonest`.
  - No binders.
  - Conclusion: `CState.ViewHonest 5 4 CState.init (ops.map (VOp.toCOp 10 vs))`.
- [kernel, in the model] `Wallet.PQ.RestoreWitness.witness_nonempty`.
  - No binders.
  - Conclusion: `confAt 10 (vs.getD 1 []) ≠ []`.
- [kernel, in the model] `Wallet.PQ.RestoreWitness2.witness2_viewHonest`.
  - No binders.
  - Conclusion: the same form as `witness_viewHonest`, on a second trace.
- [kernel, in the model] `Wallet.PQ.RestoreWitness2.witness2_leaves_nodup`.
  - No binders.
  - Conclusion: on the second trace, leaves are distinct and `< 2 ^ 5`.

**Mutation checks.**
- [executed] At h = 5, K = 4, a restore that misses confirmed leaves reuses a leaf. Module: `Wallet.PQ.StateCapCor`
  (library `PqWallet`, imported by its root).
- [executed] At h = 5, K = 4, a restore that reads confirmations at a depth below D reuses a leaf after a reorg of
  that depth (a shallow reorg). Module: `Wallet.PQ.ChainView` (library `PqWallet`, imported by its root).

**Key cap with chain rescan (rule C).** This is an alternative to ROT, not proposed. `KRule` is a pick function with
`fresh_unseen : ∀ s j, pick s j ∉ s`, where s is the list of chain-seen keys. `SignDeep ops` says that every
`sign k` happens when k has been seen funded. `KViewHonest` is the per-key honest view.
- [kernel, in the model] `Wallet.PQ.key_leaves_nodup`.
  - Binders: `(h K : ℕ) (R : KRule) (ops : List KOp) (hS : SignDeep ops)
    (hv : KViewHonest h K R.pick KState.init ops)`.
  - Conclusion: `(krun h K R.pick ops).issued.Nodup`.
- [kernel, in the model] `Wallet.PQ.key_projection`.
  - Binders: as `key_leaves_nodup`, plus `(k : ℕ) (c : CState) (hc : (krun h K R.pick ops).jr k = some c)`.
  - Conclusion: the leaves issued for key k are distinct, below that key's counter `c.next`, and `< 2 ^ h`.
- [kernel, in the model] `Wallet.PQ.epochRule_fresh_unseen`.
  - No binders.
  - Conclusion: `∀ s j, epochRule.pick s j ∉ s`. The epoch rule opens only keys that have no chain use.
- [kernel, in the model] `Wallet.PQ.RestoreWitness3.good_signDeep`, `Wallet.PQ.RestoreWitness3.good_viewHonest`,
  `Wallet.PQ.RestoreWitness3.good2_signDeep` and `Wallet.PQ.RestoreWitness3.good2_viewHonest`.
  - No binders.
  - Conclusion: two fixed traces at h = 3, K = 2 satisfy `SignDeep` and `KViewHonest 3 2 R4.pick KState.init …`.
- [kernel, in the model] `Wallet.PQ.RestoreWitness3.badPick_not_fresh`.
  - No binders.
  - Conclusion: `¬ ∀ s j, badPick s j ∉ s`. Here `badPick` picks 21 above the largest seen key within the scan reach.
- [kernel, in the model] `Wallet.PQ.RestoreWitness3.x1_signDeep` and `Wallet.PQ.RestoreWitness3.x1_viewHonest`.
  - No binders.
  - Conclusion: a fixed trace `x1Ops` (fund, restore, sign, lose all, restore, sign) satisfies `SignDeep` and
    `KViewHonest 3 2 badPick …`.
- [executed] Trace `x1Ops` under `badPick` issues leaf (21, 0) twice, so freshness of the pick rule is needed. Module:
  `Wallet.PQ.RestoreWitness3` (library `PqWallet`, imported by its root).

**Why ROT and not rule C.**
- Rule C needs an honest chain view and journal retrievability at every restore.
- ROT needs neither: it refuses to sign with LMS after any restore.
- The cost is that every restore locks LMS until a rotation.
- The capped-counter and key-cap results remain as model results. The proposed wallet does not rely on them.

### 7. Assumptions

Every assumption, and the place where it enters.

1. **A1. Hash assumptions on the LMS hash.** These are the terms of `RHS`: PRF security of `seedPrf`, SM-DT-RTCR of
   the message hash, SM-DT-TCR of the chain, public-key, leaf and interior hashes, and SM-DT-PRE and SM-DT-UD of the
   chain function. The theorems are bounds; the assumption is that each term is small.
2. **A2. Random oracles for SLH-DSA** (MA-2). Enters in `slhS` and in `securityBound`. In `romScheme`, secret-value
   derivation and `PRF_msg` are oracle queries too, and SHA-256 is one monolithic oracle. The lock's security level is
   that of its weaker branch, SLH-DSA-128s (NIST category 1); the SLH term is about 2^-63 at qh = 2^64 and about 2^-47 at
   qh = 2^80, qs = 2^10 [computed, exact, not kernel] (Part II §5.3).
3. **A3. Domain separation between LMS and SLH-DSA hashing** (MA-1). Enters at the OR model; argued on paper (Part II §3.2).
   In the OR theorems the same SHA-256 is a fixed function on the LMS side and a random oracle on the SLH side.
4. **A4. Independent uniform keys, and the deployed PK.seed** (MA-3). The LMS and SLH secret values are independent and
   uniform. The deployed PK.seed is the KDF output, modelled as uniform conditioned on ¬ma1RejectW; this treats the
   KDF as a PRF and is not kernel-checked. `ma1PkSeedDist` covers the conditioning only (its predicate is [kernel, by name]; the byte conversion and the sampler's
   uniformity are [by reading]; the PRF step is the [assumption]). Enters at the keygen of every theorem.
5. **A5. KDF.** Dual-PRF or extractor security of HMAC-SHA-512 for the first call, PRF security for the second, and
   enough min-entropy in the BIP-39 seed. Enters through A4, and through the uniform PK.seed of the MA-1 probability.
6. **A6. Uniform C** for the random-C theorems. Enters in `lmsAlg`. The proposed signer does not use it.
7. **A7. Leaf distinctness / signer state.** The requirements of Part II §6.1: persist-before-release with a durable
   `(q, msg)` reservation, the fail-closed restore lock, the never-cleared hand-out list, no rollback, copy or hand
   edit of a live directory, one process per directory, and a trusted stored public key.
   - These enter the security theorems only through `LeafDistinct`, `WalletReleased` or `CapViewHonest`, which are
     hypotheses on the adversary.
   - `RRule.fresh` enters only the state-safety row `rot_key_leaves_nodup`. No EUF-CMA theorem takes it (Part II §8).
8. **A8. Exact retry only.** A reserved `(q, msg)` that was not released (a self-verify failure, or a crash before the
   memo write) is signed again on retry. The result is the same bytes only because C is deterministic.
   `lms_euf_cma_det_memo` covers the exact retry; `lms_euf_cma_det` itself does not cover a same-(q, m) retry. A re-sign at a reserved leaf on different bytes is not covered;
   the durable `(q, msg)` reservation of Part II §6.1 is what excludes it.
9. **A9. Honest chain view.** Only for the capped-counter and key-cap results, not for ROT. Enters as `ViewHonest`,
   `KViewHonest` or `NoDeepReorg`.
10. **A10. Lazy sampling** of the PRF tables for the efficiency of `Bpre`, `Bud` and the hybrid games (Part II §5). Stated, not
    formalised. Reduction costs are by inspection (Part II §5). The events that a reduction decides under `open scoped Classical`
    are assumed to be efficiently decidable (Part II §5).
11. **A11. Consensus enforces Part II §4.3.** Consensus must enforce the whitelist, tag matching, and `pq-bytes` canonicality independently of wallet libraries. Within the Lean ABI, the hardened exports (`HardenedABI.lean`) enforce the H5/H10 W4 whitelist and MA-1 checks, while the legacy exports (`ABI.lean`) do not.
12. **A12. Cross-implementation agreement.** The node's verifiers agree with the Lean verifiers, and the node's Tip5
    hashing agrees with the Lean definitions.
    - The evidence is executed only: a 66-row LMS differential against a C++ verifier, and pinned digests against a
      Rust implementation (Part II §2.7, Part II §8).
    - No count is reported here for the Hoon verifier.
13. **A13. Side channels.** Constant-time behaviour is not a theorem. Only executed reviews exist (Part II §8).
14. **A14. Quantum adversaries.** Not claimed. No quantum-adversary (QROM) statement is made, in Lean or on paper, and
    no lifting of the classical bounds is implied.
15. **A15. Tip5 resistance.** Second-preimage resistance (and collision resistance against a key generator who chooses
    the keys) of the Tip5 noun hash, for `H(pk)`, the lock root and the first-name. Also second-preimage and
    collision resistance of the transaction `sig-hash`.
    - Without these, a different public key or a different transaction can match a committed hash, and no signature
      forgery is needed.
    - Enters between the lock (Part II §4) and every theorem of Part II §5, which is about the 56-byte message only.
16. **A16. Chain-split replay.** A signature replays across a chain split exactly as a Schnorr signature does. Enters
    at Part II §4.3; no consensus change is proposed.
17. **A17. The C SLH-DSA signer.** It computes FIPS 205 signing faithfully (including `PRF_msg` and `addrnd`), does not
    leak SK.seed or SK.prf, and has no subliminal channel. It signs in hedged pure mode, with `opt_rand` from the OS
    RNG.
    - The Lean verify check before release checks only the validity of each signature.
    - Enters at Part II §5.4: the C signer is not the model's signing oracle.

### 8. Limits and open items

**Proof scope.**
- The bounds are classical and non-tight (about 2^21 PRE and UD terms at H10/W4, Part II §5.1). There is no QROM proof and no
  running-time statement; reduction costs are by inspection (Part II §5).
- The SLH term is symbolic. Its values are about 2^-63 (log2 -62.99 at qs = 2^64; strictly above 2^-63) at qh = 2^64 and
  about 2^-47 (strictly above 2^-47) at qh = 2^80, qs = 2^10 [computed, exact, not kernel]. The default build checks only the
  conservative bracket 2^-63 < v ≤ 2^-62 (resp. 2^-47 < v ≤ 2^-46) by `#guard`s in `Wallet/PQ/Kat/SlhFloor.lean`
  [executed], tied to `securityBound` by the kernel theorem `slhFloor_eq` [kernel] (Part II §5.3).
- The deployed PK.seed distribution is a modelling assumption (MA-3, A4): the headlines hold for every `pkSeedDist`, but
  that the KDF yields `ma1PkSeedDist` is not proved.
- No composed byte-level EUF-CMA theorem exists. The LMS byte verifier is tied to the scheme by iff theorems with
  matching hypotheses (Part II §5.2).
- No theorem ties the concrete byte-level OR verifier (`verifyOrBytes` / `verifyOrLockBytes`, characterized against concrete decoded `verifyBip` and `slhVerifyBytes` in `OrByteTie.lean`, Part II §2.8) directly to the abstract ROM security game `deployedVerify`.
- **ROT is not composed with any security theorem.**
  - `rot_key_leaves_nodup` is a trace-level state-safety result on (key, leaf) pairs.
  - There is no wrapper that turns a ROT wallet into an adversary satisfying `LeafDistinct`, no EUF-CMA theorem over
    ROT, and no multi-key reduction. Every theorem of Part II §5 is about one key.
- The deterministic-C theorems cover an exact retry (the same leaf and the same bytes). They do not cover a faulted
  re-sign at a reserved leaf on other bytes (A8).
- `lms_euf_cma_det_memo_counter` gives a bound whose reductions run at `memoWrap h P (memoCounterWrap h P M A)`, an
  adversary that is wrapped twice. No theorem relates it to the `lms_euf_cma_det_memoCounter` bound.
- The hybrid Schnorr option has no Lean statement.

**KDF and slots.**
- The KDF has no security theorem (A5). (The KDF length hypothesis in `lmsKeyOf_seed` is discharged by `hmacSha512_length` and `lmsKeyOf_seed_uncond` in Part II §3.1; `nextUsableIdx` minimality and `none`-completeness, as well as `ma1Reject_iff` and 6-byte prefix disjointness `ma1Reject_false_disjoint`, are proved in Part II §3.2.)
- The host policy `fuel = 64` is a caller argument to `wallet_pq_next_usable_idx_nock` rather than a hard-coded Lean constant.
- No single combined theorem states that distinct returned indices give distinct KDF messages; it follows directly from `nextUsableIdx_lt` and `toBE_four_injective` (Part II §3.2).
- The remaining non-prefix MA-1 disjointness argument (that tweakable hashes with a 48-byte zero block and `PRF_msg` HMAC inputs do not collide with LMS inputs) remains a paper check (A3).

**Satisfiability of hypotheses.**
- No row exhibits a `WalletAdversary` with `WalletReleased` that issues a restore. No row exhibits a `CapAdversary`
  with `CapViewHonest`. Restore-free adversaries satisfy both by inspection, but that is not a row. The trace-level
  premises have the witnesses of Part II §6.2.
- No row exhibits an adversary with `RomQueryBound qh qs`.
- The key-cap witnesses are at h = 3, K = 2, not at the proposed parameters. The ROT witness is at h = 4, K = 4.

**Necessity.** No Lean counter-example shows that `LeafDistinct`, `p ≤ 2^16` or `p ≤ cTag` cannot be dropped.

**Executed evidence outside the default build.** Three modules are not run by the default build.
- `Wallet.PQ.Kat.Slh128s` is in its own Lake library `PqWalletKatSlh`, which is not a default target. Run it with
  `lake build PqWalletKatSlh`; it takes about 22 minutes, because it runs one interpreted SLH-DSA-SHA2-128s sign. Its
  `#guard`s decide pass or fail.
- `Wallet.PQ.ABI.SlhKat` is a compiled program, run as `lake exe slh_kat`.
- `Wallet.PQ.ABI.Kat` (the LMS keygen and sign exports) is a `main` program that is not in the package. Its results are
  reported as they were obtained and cannot be reproduced from the package.

All other executed KATs and differentials run in the default build: most are in the library `PqWalletKat` (including
`Wallet.PQ.Kat.BipS2`, whose three wire encoders are separated into the definition-only module
`Wallet.PQ.Kat.BipS2Enc`); `Wallet.PQ.Kat.AcvpH5`, `Wallet.PQ.Kat.Sha256` and `Wallet.PQ.Kat.Tip5Canon` are imported by
the `PqWallet` root instead, because proof modules use their definitions, as are the modules `Wallet.PQ.StateCapCor`,
`Wallet.PQ.ChainView`, `Wallet.PQ.RestoreWitness3` and `Wallet.PQ.RotWitness`, which hold both theorems and guards.
`Wallet.PQ.Kat.SlhFloor` is imported by the `PqWalletAxioms` modules.

**Byte level and encodings.**
- **Legacy vs. hardened exports.** Legacy `wallet_pq_lms_verify` (`abiLmsVerify` = `verifyBytes`) accepts all 20 RFC SHA-256 N32 sets (`h ∈ {5, 10, 15, 20, 25}`, `lw ∈ {1, 2, 4, 8}`) and legacy `wallet_pq_pqk_digests` (`abiPqkDigests`) hashes arbitrary 56-byte and 32-byte inputs without MA-1 or whitelist checks. Production callers should use the hardened exports in `HardenedABI.lean` (`wallet_pq_lms_verify_bip`, `wallet_pq_or_verify`, `wallet_pq_pqk_digests_nock`, `wallet_pq_keygen_nock`, `wallet_pq_lms_sign_nock`, `wallet_pq_lms_sign_pqk_nock`), which enforce the `H5`/`H10` W4 whitelist and MA-1 checks in Lean; consensus still enforces Part II §4.3 independently (A11).
- Official NIST FIPS 205 ACVP `SLH-DSA-SHA2-128s` pure empty-context vectors (`tcId=159`, `471`, `266`), cross-key negative vectors (valid LMS and SLH-DSA signatures tested against a different real public key), and an LMS message-flip check run in the compiled executable `lake exe slh_kat` (`Wallet.PQ.ABI.SlhKat`, outside the default build).
- Canonical `pq-bytes` (`pack7` / `unpack7` / `unpack7Canonical` and `pqBytesCanon`) is proved in Part II §2.7 (`OrByteTie.lean`); consensus noun-level framing around `pq-bytes` remains governed by A11.
- **Verifier differential.**
  - [executed] On a 66-row corpus of N32 RFC 8554 cases, an independent C++ verifier restricted to the H5/H10 W4
    whitelist agreed with the Lean verifier plus the whitelist on all 66 rows, with 0 disagreements. The Lean verdicts
    come from `Wallet.PQ.Kat.DiffHoon` (library `PqWalletKat`, built in the default build). The C++ side and the
    comparison ran outside Lean; the C++ verifier is not part of this package, so only the Lean verdicts can be
    reproduced from it.
  - No differential count is reported here for the Hoon verifier.

**State.**
- All state results are in the model. The host's conformance is out of scope (Part II §10).
- Not refused by the design (named assumptions):
  - a file-level copy or rollback of a live directory can reuse a leaf (A7);
  - a tampered stored public key that holds another real key passes the pre-reserve check. Self-verify catches it only
    after a leaf is reserved, so one leaf is burned (A7);
  - the re-sign of a reserved `(q, msg)` relies on deterministic C (A8).
- Every restore, including a restore from a full backup, locks LMS until a rotation (new mnemonic, acknowledgement,
  sweep). SLH-DSA still signs.

**Constant time.** None of these is a theorem, and none comes from a Lean module: all were run outside Lean, with
tools and harnesses that this package does not ship, so none can be reproduced from it.
- [executed] C SLH-DSA signer, dudect (a statistical timing-leakage test that compares timings for two input classes
  with a t-test) at M = 1200: no leak detected above about 6 ms (max |t| = 2.95 for fixed vs random SK; |t| is the
  t statistic of that test).
- [executed] C SLH-DSA signer, valgrind memcheck with the secret marked undefined: every secret-tainted branch on the
  exercised paths is on a value that is public in, or recomputable from, the signature.
- [assumption] (A13) That those tainted values are public is argued from the signature format, not executed.
- [executed] Lean LMS signer (compiled), valgrind memcheck (which reports branches that depend on undefined values) with the seed marked undefined: 34 contexts
  (distinct reported error locations), all traced to Q,
  C or other values in or derived from σ. The checksum uses big-number arithmetic.
- [assumption] (A13) That these values are public is argued under the model "timing may depend on σ", not executed.
- Not covered: unexercised paths, power and electromagnetic emission, and timing below the measurement floor.


### 9. Lean artefact

#### 9.1 Layout

The package is a Lean 4 library (Lake package `pq_wallet_lean`) on Mathlib and VCVio. VCVio supplies the
probabilistic-computation framework and the formal SLH-DSA (FIPS 205) development with its `securityBound`. The
post-quantum code lives in the namespace `Wallet.PQ`, and the canonical Tip5 digest code in
`NockchainTx.Tip5Canon`.

The package holds 155 Lean files: 137 modules under `Wallet/PQ/`; 15 supporting modules (`Nock/Jam.lean`,
`Nock/Tree.lean`, eight `NockchainTx/` modules, `Wallet/Bytes/Codec.lean`, `Wallet/Keys/Hash.lean`,
`Wallet/SigScheme.lean`, `Wallet/Tip5.lean` and `Wallet/Tip5Bridge.lean`); and the three root files `PqWallet.lean`
(which imports every proof and definition module plus proof-referenced KATs; standalone KATs live in `PqWalletKat`),
`PqWalletAxioms.lean` (which imports every `Axioms*` module) and `PqWalletKat.lean` (which imports the self-contained KAT
modules, including `Wallet.PQ.Kat.BipS2`, whose three wire encoders live in `Wallet.PQ.Kat.BipS2Enc`). Its other files are
`lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `.gitignore`, `LICENSE` and `NOTICE`. The package does not contain
`Wallet/PQ/ABI/Kat.lean` (Part II §2.8, Part II §8).

A Lean declaration's namespace does not tell which file holds it: the `Wallet.PQ.*` declarations are spread over the
files under `Wallet/PQ/`. To find the file of a name from Appendix A, search for the last component of the name, for
example `grep -rn "lms_euf_cma_det_memoCounter" --include='*.lean' Wallet`. The `#print axioms` rows are in the
`Axioms*` modules: `Wallet/PQ/Axioms*.lean`, `Wallet/PQ/Sec/Axioms*.lean`, `Wallet/PQ/Wallet/Axioms*.lean`, and
`Wallet/PQ/ABI/ABIAxioms.lean`, `Wallet/PQ/ABI/SlhABIAxioms.lean` and `Wallet/PQ/ABI/OrByteTieAxioms.lean`.

| Group | Contents |
|---|---|
| `Wallet.PQ.Params`, `Wallet.PQ.Hash`, `Wallet.PQ.Lms`, `Wallet.PQ.Scheme`, `Wallet.PQ.Alg` | RFC 8554 parameters, hash instance, scheme, correctness |
| `Wallet.PQ.Sec.*` | games, reductions, `lms_euf_cma`, deterministic C, the RFC interface, memo-counter, corollaries |
| `Wallet.PQ.State*`, `StateCap*`, `ChainView`, `KeyCap`, `RotCap`, `RotWitness`, `RestoreWitness*` | state, restore and cap models |
| `Wallet.PQ.Or*`, `RomRt`, `RomLift`, `RomQB` | OR combiner, ROM runtime, SLH-DSA branch, deployed verifier, memo |
| `Wallet.PQ.ABI.*`, `Wallet.PQ.Wire`, `Wallet.PQ.LmsShape` | byte encodings, byte verifiers, exports and their ties |
| `Wallet.PQ.Wallet.Kdf`, `Wallet.PQ.Wallet.Signer` | KDF and signer definitions; `Kdf` also holds the slot-search lemmas of Part II §3.2 |
| `Wallet.PQ.Hash.Tip5`, `Wallet.PQ.Hash.Tip5Canon`, `Wallet.PQ.Hash.PqkDigest`, `NockchainTx.Tip5Canon` | Tip5 hashing, canonical digests, lock digests |
| `Wallet.PQ.Kat.*` | executed KATs and differentials (`#guard`); the library `PqWalletKat` (including `BipS2`, whose encoders are split into definition-only `BipS2Enc`), except the three KAT modules that the `PqWallet` root imports and `Slh128s` in `PqWalletKatSlh` (Part II §8) |
| `Wallet.PQ.Kat.SlhFloor`, `Wallet.PQ.OrSlhMa1` | the SLH floor guards with `slhFloor_eq`; the deployed PK.seed distribution |

#### 9.2 How to check

**Counts.**
- The package has 43 `Axioms*` modules, with one `#print axioms X` line per row: 968 lines in total (912 distinct declarations; a name that is
  printed in more than one module counts once per line). `PqWalletAxioms.lean` imports all 43 (42 core modules plus `Wallet.PQ.ABI.OrByteTieAxioms` covering `HardenedABI.lean`, `BipWhitelist.lean`, `OrByteTie.lean`, and `Signer.pqkTxMsg`).
- Appendix A lists the 241 names that this document cites; each has a row among the 968 lines. The file
  `map/theorem-map-pq.tsv` of this bundle has one line per Appendix A name (241 lines after its header),
  with the columns name, tier, axioms, axioms module (`Wallet.PQ.` stripped and `/` written as `_`) and the section of this document
  that cites it. An empty `axioms` field means that the row reads "does not depend on any axioms" (6 of the 241). So
  968 counts the `#print axioms` lines of the package, and 241 counts the names that the document cites.
- `Wallet/Tip5Bridge.lean` has a further 20 `#print axioms` lines outside the 43 modules (988 lines in the package in
  all). None of these 20 names is cited by this document.

**How to reproduce.** Work in `packages/pq/` (the directory holding `lakefile.toml`).

1. **Toolchain and Mathlib cache.** `lean-toolchain` pins `leanprover/lean4:v4.35.0`. Install Lean via `elan`, which
   reads that file automatically. Dependencies (Mathlib, `VCVio`, and their transitive packages) are pinned in
   `lake-manifest.json` and `lakefile.toml`. Fetch the prebuilt Mathlib cache before building so `lake` does not compile
   Mathlib from scratch (`VCVio` still compiles locally on first build):

   ```bash
   lake exe cache get
   ```

2. **Build.** To verify all proofs and all 43 axioms modules without elaborating the slow interpreted signing `#guard`s
   in `PqWalletKat` (such as `Wallet.PQ.Kat.BipS2` and `Wallet.PQ.Kat.Signer`), run:

   ```bash
   lake build PqWallet PqWalletAxioms
   ```

   Plain `lake build` (or `lake build PqWallet PqWalletAxioms PqWalletKat`) builds all six default targets of
   `lakefile.toml` (`PqWallet`, `PqWalletAxioms`, `PqWalletKat`, `Nock`, `NockchainTx`, `Wallet`). A failing `#guard`
   fails the build, and so does any `sorry` in `Nock` and `NockchainTx`, which treat warnings as errors.

3. **Rows.** Axiom rows are emitted during elaboration. Elaborate each of the 43 modules imported by
   `PqWalletAxioms.lean`, saving one file per module under `rows-mine/` (stem = path below `Wallet/PQ/` with `/`
   replaced by `_`, matching the `axioms_module` column of `map/theorem-map-pq.tsv`):

   ```bash
   mkdir -p rows-mine
   for m in $(sed -n 's/^import //p' PqWalletAxioms.lean | tr . /); do
     s=$(echo "${m#Wallet/PQ/}" | tr / _)
     lake env lean "$m.lean" 2>&1 | python3 ../../map/extract-rows.py > "rows-mine/$s.txt"
   done
   ```

4. **Expected output.** `cat rows-mine/*.txt | wc -l` prints `968`, the axiom list is a subset of
   `{Classical.choice, Quot.sound, propext}`, and `sorryAx` / `ofReduceBool` appear `0` times:

   ```bash
   cat rows-mine/*.txt | wc -l
   cat rows-mine/*.txt | grep "depends on axioms" | sed 's/.*\[//; s/\].*//' | tr ',' '\n' | sed 's/^ *//' | sort -u
   cat rows-mine/*.txt | grep -c -e sorryAx -e ofReduceBool
   ```

5. **Source check.** The following grep returns exactly one hit — a comment in `Wallet/PQ/Kat/SlhFloor.lean` reading
   `"no native_decide"` (step 4 is the authoritative kernel check; this grep inspects source text only):

   ```bash
   grep -rnw -e sorry -e native_decide -e bv_decide -e ofReduceBool --include='*.lean' --exclude-dir=.lake \
     Wallet Nock NockchainTx PqWallet.lean PqWalletAxioms.lean PqWalletKat.lean
   ```

6. **Outside the default build.** `lake build PqWalletKatSlh` runs `Wallet.PQ.Kat.Slh128s` (about 22 minutes; one
   interpreted SLH-DSA-SHA2-128s signature). `lake exe slh_kat` compiles and runs `Wallet.PQ.ABI.SlhKat`, exiting with
   status `1` on any failure (note: the first native link compiles transitive Mathlib/Batteries `.c.o` object files).

- The `#guard` lines of every module in the three default libraries run during step 2. All of these are [executed],
  not kernel facts about the scheme.
- The floor guards of Part II §5.3 (`Wallet/PQ/Kat/SlhFloor.lean`) run in the default build, through
  `Wallet/PQ/AxiomsSlhFloor.lean`, which imports them. They check the bracket 2^-63 < v ≤ 2^-62 and
  2^-47 < v ≤ 2^-46, not the values (Part II §5.3 gives the formula for the values).
- Output at elaboration time. These modules print while they are built or elaborated. The output is diagnostic, and the
  `#guard`s decide pass or fail:
  - `Wallet/PQ/Kat/Tip5Hash.lean` prints a digest with `#eval`; its guards check the length and that two inputs give
    different digests;
  - `Wallet/PQ/Kat/DiffHoon.lean` prints a 66-row JSON with `#eval` (and DECODE lines on stderr);
  - 12 `dbg_trace` lines (11 in `Wallet/PQ/Kat/BipS2.lean`, 1 in `Wallet/PQ/Kat/Signer.lean`) print progress. No
    `#guard` depends on them.
- Not reproducible from the package: the results marked in Part II §2.7, Part II §2.8, Part II §5.4 and Part II §8 as produced outside Lean or by
  `Wallet.PQ.ABI.Kat` (the independent Rust, Python, C and C++ implementations, the host test, `dudect` and
  `valgrind`). Those harnesses are not part of the package. The vectors of the form "produced by a separate Python
  implementation" are fixed in the Lean modules, so their Lean side runs in the build, but the Python side does not.
- The fresh-clone build. [executed] (outside Lean, no module) The package was built from a fresh clone, using no file
  outside the package and the dependencies pinned in `lake-manifest.json`.

### 10. Out of scope

- **The host wallet implementation**: the key journal, crash safety, the signature cache, the restore procedure,
  rotation and sweep, and the integration of the C SLH-DSA signer. Part II section 6.1 states what a host must do. This
  document does not claim that any host does it.
- **Node integration**: the consensus implementation of Part II §4, and the Hoon and C++ verifiers as implementations.
- **A real-node test**: no spend under this lock has been made on a running node.
- **Transaction building** beyond the 56-byte signed message.

### 11. References and related work

HK22 and DKKW25 are cited in the VCVio source that defines the SM-DT notions.

- **HK22.** A. Hülsing and M. Kudinov, "Recovering the Tight Security Proof of SPHINCS+", ePrint 2022/346 (2022).
  Source of the SM-DT notions (Def. 4, Def. 7), via VCVio.
- **DKKW25.** D. Drake, D. Khovratovich, M. Kudinov and B. Wagner, "Hash-Based Multi-Signatures for Post-Quantum
  Ethereum", ePrint 2025/055 (2025), §3.1 Def. 5, via VCVio.
- **HRS16.** A. Hülsing, J. Rijneveld and F. Song, "Mitigating Multi-Target Attacks in Hash-based Signatures", PKC 2016.
  Multi-function notions.
- **RFC 8554.** D. McGrew, M. Curcio and S. Fluhrer, "Leighton-Micali Hash-Based Signatures", RFC 8554, IRTF, April
  2019.
- **FIPS 205.** "Stateless Hash-Based Digital Signature Standard", FIPS 205, NIST, August 2024.
- **Katz 2016.** J. Katz, "Analysis of a Proposed Hash-Based Signature Standard", SSR 2016.
- **Fluhrer 2017.** S. Fluhrer, "Further Analysis of a Proposed Hash-Based Signature Standard", ePrint 2017/553 (2017).
- **Eaton 2017.** E. Eaton, "Leighton-Micali Hash-Based Signatures in the Quantum Random-Oracle Model", SAC 2017.

**Relation to existing LMS proofs.** [not kernel] Paper analyses of LMS exist: Katz 2016 and Fluhrer 2017 treat the
scheme's classical security, and Eaton 2017 treats it in the quantum random-oracle model. This document
differs in three ways, and is weaker in one. It is a machine-checked statement (Part II §5.1) with every hash assumption an
explicit term of the bound, including the PRF that derives the secret values and the deterministic randomiser C. It
also covers the two-branch lock with an SLH-DSA branch (Part II §5.3). It is weaker in that it makes no quantum claim, so it
does not reproduce the result of Eaton 2017, and its bound is non-tight (Part II §5.1). Whether its reductions match the paper
proofs term for term has not been checked.

### Appendix A. Claim index ([kernel], [kernel, in the model] and [kernel, by name] claims, exact Lean names)

Every name below has a `#print axioms` row in the artefact and is cited in the body. There are 241 names. Two of them,
`Wallet.PQ.OrSlh.slhSU` and `Wallet.PQ.OrSlhMa1.ma1PkSeedDist`, are definitions, not theorems: they are listed so that
their rows (which show the axioms of the definitions) can be found, and they are not claims.

**Scheme, parameters, sizes**
- `Wallet.PQ.lmsScheme_correct`
- `Wallet.PQ.ots_correct`
- `Wallet.PQ.lmsVerify_eq_rfc`
- `Wallet.PQ.lmsAlg_perfectlyComplete`
- `Wallet.PQ.sizes_table`
- `Wallet.PQ.lms_valid_h5`
- `Wallet.PQ.lms_valid_h10`
- `Wallet.PQ.lms_valid_h15`
- `Wallet.PQ.lms_valid_h20`
- `Wallet.PQ.lms_valid_h25`
- `Wallet.PQ.lmots_valid_w1`
- `Wallet.PQ.lmots_valid_w2`
- `Wallet.PQ.lmots_valid_w4`
- `Wallet.PQ.lmots_valid_w8`
- `Wallet.PQ.LmotsParams.rfcDigits_eq_wotsFullDigits`
- `Wallet.PQ.lms_p_le_16`
- `Wallet.PQ.lms_p_le_cTag`
- `Wallet.PQ.tip5_typecodes`
- `Wallet.PQ.tip5_sizes`
- `Wallet.PQ.lmsTip5H5W4_valid`
- `Wallet.PQ.lmsTip5H10W4_valid`
- `Wallet.PQ.lmotsTip5_w4_valid`

**LMS EUF-CMA**
- `Wallet.PQ.lms_euf_cma`
- `Wallet.PQ.lms_euf_cma_residual`
- `Wallet.PQ.chainPre_sum_le`
- `Wallet.PQ.lms_euf_cma_counter`
- `Wallet.PQ.lms_euf_cma_wallet`
- `Wallet.PQ.lms_euf_cma_residual_counter`
- `Wallet.PQ.lms_euf_cma_residual_wallet`
- `Wallet.PQ.lms_euf_cma_sha256`
- `Wallet.PQ.lms_euf_cma_sha256_counter`
- `Wallet.PQ.lms_euf_cma_sha256_wallet`
- `Wallet.PQ.counterWrap_leafDistinct`
- `Wallet.PQ.walletWrap_leafDistinct`
- `Wallet.PQ.lms_euf_cma_cap`
- `Wallet.PQ.lms_euf_cma_det_cap`

**Deterministic C and memo**
- `Wallet.PQ.lms_euf_cma_det`
- `Wallet.PQ.lms_euf_cma_det_counter`
- `Wallet.PQ.lms_euf_cma_det_wallet`
- `Wallet.PQ.lms_euf_cma_det_sha256`
- `Wallet.PQ.lms_euf_cma_det_memo`
- `Wallet.PQ.LmsHash.prfC_bytes`
- `Wallet.PQ.reserved_tag_ne_cTag`
- `Wallet.PQ.reserved_tag_cell_ne`
- `Wallet.PQ.lms_euf_cma_det_memoCounter`
- `Wallet.PQ.lms_euf_cma_memoCounter`
- `Wallet.PQ.lms_euf_cma_det_memo_counter`
- `Wallet.PQ.lms_euf_cma_det_memoCounter_bytes`
- `Wallet.PQ.bytesFreshAdvantage_le`
- `Wallet.PQ.memoCounterWrap_leafDistinct`
- `Wallet.PQ.memoCounterWrap_noLeafConflict`

**RFC 8554 interface**
- `Wallet.PQ.rfc_euf_cma`
- `Wallet.PQ.rfc_euf_cma_det`
- `Wallet.PQ.rfc_euf_cma_wallet`
- `Wallet.PQ.rfc_euf_cma_det_wallet`
- `Wallet.PQ.rfc_euf_cma_sha256`
- `Wallet.PQ.rfc_euf_cma_det_sha256`
- `Wallet.PQ.rfc_le_counter`
- `Wallet.PQ.rfcQ_eq_counter`
- `Wallet.PQ.verify_q_lt`

**OR lock (ROM)**
- `Wallet.PQ.Or.orAlg_euf_cma`
- `Wallet.PQ.OrProb.orAlg_euf_cma_probComp`
- `Wallet.PQ.RomRt.orK_euf_cma_rom`
- `Wallet.PQ.RomLift.romLift_adv_eq`
- `Wallet.PQ.OrKey.keyedAdvantage_le_unforgeableAdvantage`
- `Wallet.PQ.OrSlh.lmsSlhOr_euf_cma'`
- `Wallet.PQ.OrSlh.lmsSlhOr_euf_cma`
- `Wallet.PQ.OrSlh.lmsSlhOr_euf_cma_sha256'`
- `Wallet.PQ.OrSlh.lmsSlhOr_euf_cma_sha256`
- `Wallet.PQ.OrSlhDet.lmsSlhOrDet_euf_cma'`
- `Wallet.PQ.OrSlhDet.lmsSlhOrDet_euf_cma_sha256'`
- `Wallet.PQ.OrDeploy.deployedOr_euf_cma`
- `Wallet.PQ.OrDeploy.deployedOr_euf_cma_det`
- `Wallet.PQ.OrDeploy.deployed_le_keyed`
- `Wallet.PQ.OrDeploy.deployedOr_euf_cma_det_sha256`
- `Wallet.PQ.OrSlh.slhSU`
- `Wallet.PQ.OrSlhMa1.ma1PkSeedDist`
- `Wallet.PQ.OrSlhMa1.ma1PkSeedDist_support`
- `Wallet.PQ.OrSlhMa1.deployedOr_euf_cma_det_ma1`
- `Wallet.PQ.Kat.SlhFloor.slhFloor_eq`
- `Wallet.PQ.OrDeploy.verify_q_lt`
- `Wallet.PQ.OrMemo.deployedOr_euf_cma_det_memo`
- `Wallet.PQ.OrMemo.deployedOr_euf_cma_memo`
- `Wallet.PQ.OrMemo.lmsSlhOrDet_euf_cma'_memo`
- `Wallet.PQ.OrMemo.lmsSlhOr_euf_cma'_memo`
- `Wallet.PQ.OrMemo.deployedOr_euf_cma_det_memoPol`
- `Wallet.PQ.OrMemo.deployedOr_euf_cma_memoPol`
- `Wallet.PQ.OrMemo.lmsSlhOrDet_euf_cma'_memoPol`
- `Wallet.PQ.OrMemo.lmsSlhOr_euf_cma'_memoPol`
- `Wallet.PQ.OrMemo.orMemoCounterWrap_af`
- `Wallet.PQ.OrMemo.orMemoCounterWrapPol_af`
- `Wallet.PQ.RomQB.romQueryBound_rightK`
- `Wallet.PQ.RomQB.romQueryBound_rightK_lift`

**Byte ties and ABI**
- `Wallet.PQ.ABI.verifyBytes_iff`
- `Wallet.PQ.ABI.verifyBytes_iff_decode`
- `Wallet.PQ.ABI.verifyBytes_iff_sha256P`
- `Wallet.PQ.ABI.verifyLmsBytes_iff_sha256P`
- `Wallet.PQ.lmsSha256M32OfTypecodes_rfc`
- `Wallet.PQ.lmotsSha256N32OfTypecode_rfc`
- `Wallet.PQ.Wire.verifyBytesN_iff`
- `Wallet.PQ.Wire.decodePub_injective`
- `Wallet.PQ.Wire.decodeSig_injective`
- `Wallet.PQ.ABI.decodeLmsPub_canonical`
- `Wallet.PQ.ABI.decodeLmsSig_canonical`
- `Wallet.PQ.ABI.verifyBytes_trailing_sig`
- `Wallet.PQ.ABI.verifyBytes_trailing_pk`
- `Wallet.PQ.ABI.verifyBytes_short_sig`
- `Wallet.PQ.ABI.verifyBytes_wrong_path_length`
- `Wallet.PQ.ABI.verifyBytes_unknown_typecode`
- `Wallet.PQ.ABI.verifyBytes_typecode_mismatch`
- `Wallet.PQ.ABI.verifyBytes_ots_typecode_mismatch`
- `Wallet.PQ.ABI.verifyBytes_lms_typecode_mismatch_w4`
- `Wallet.PQ.ABI.verifyBytes_pk_length`
- `Wallet.PQ.ABI.verifyBytes_sig_length_w4`
- `Wallet.PQ.ABI.verifyBip_iff_sets`
- `Wallet.PQ.ABI.verifyBip_lengths`
- `Wallet.PQ.LmsParams.verify_shape`
- `Wallet.PQ.LmsParams.verify_typecode_ne`
- `Wallet.PQ.ABI.slhVerifyBytes_iff`
- `Wallet.PQ.ABI.slhVerifyBytes_iff_verifyPure`
- `Wallet.PQ.ABI.verifyPure_nil_eq`
- `Wallet.PQ.ABI.slhVerifyBytes_badPk`
- `Wallet.PQ.ABI.slhVerifyBytes_badSig`
- `Wallet.PQ.ABI.abiSlhVerify_badLen`
- `Wallet.PQ.ABI.abiSlhVerify_eq`
- `Wallet.PQ.ABI.abiKeygen_eq`
- `Wallet.PQ.ABI.abiKeygen_bad`
- `Wallet.PQ.ABI.abiKeygen_badSeed`
- `Wallet.PQ.ABI.abiLmsSign_eq`
- `Wallet.PQ.ABI.abiLmsSign_refuse2`
- `Wallet.PQ.ABI.abiLmsSign_refuse3`
- `Wallet.PQ.ABI.abiLmsSign_refuse3'`
- `Wallet.PQ.ABI.abiLmsVerify_eq`
- `Wallet.PQ.ABI.abiPqkMsg_eq`
- `Wallet.PQ.ABI.abiPqkMsg_noncanon`
- `Wallet.PQ.ABI.abiPqkMsg_bad`
- `Wallet.PQ.ABI.abiPqkDigests_eq`

**Signer and KDF**
- `Wallet.PQ.Signer.lmsSignDet_eq_alg`
- `Wallet.PQ.Signer.selfVerify_signDet`
- `Wallet.PQ.Signer.lmsKeyOf_seed`
- `Wallet.PQ.Signer.pqkMsg_length`
- `Wallet.PQ.Kdf.tc_lengths`
- `Wallet.PQ.Kdf.lmsSeed_length`
- `Wallet.PQ.Kdf.lmsI_length`
- `Wallet.PQ.Kdf.slhSkSeed_length`
- `Wallet.PQ.Kdf.slhSkPrf_length`
- `Wallet.PQ.Kdf.slhPkSeed_length`
- `Wallet.PQ.Kdf.kdf_msg_length`
- `Wallet.PQ.Kdf.nextUsableIdx_zero`
- `Wallet.PQ.Kdf.nextUsableIdx_lt`
- `Wallet.PQ.Kdf.nextUsableIdx_usable`
- `Wallet.PQ.Kdf.nextUsableIdx_ge`
- `Wallet.Keys.toBE_four_injective`

**Tip5 canonical digest**
- `NockchainTx.Tip5Canon.ofList?_isSome_iff`
- `Wallet.PQ.Tip5Canon.tip5_hd_canonical`
- `Wallet.PQ.Tip5Canon.card_cdigest`

**State and restore model (in the model)**
- `Wallet.PQ.rot_no_sign_after_restore`
- `Wallet.PQ.rot_key_leaves_nodup`
- `Wallet.PQ.rotTrace_nonvacuous`
- `Wallet.PQ.keycap_reopen_dup`
- `Wallet.PQ.wallet_leaves_nodup`
- `Wallet.PQ.wallet_leaves_nodup_restore`
- `Wallet.PQ.cap_leaves_nodup`
- `Wallet.PQ.cap_released_within`
- `Wallet.PQ.cap_released_not_onChain`
- `Wallet.PQ.cap_releasedWithin_form`
- `Wallet.PQ.cap_restore_next_fresh`
- `Wallet.PQ.cap_restore_zero_sound`
- `Wallet.PQ.ChainView.viewHonest_of_noDeepReorg`
- `Wallet.PQ.ChainView.cap_leaves_nodup_views`
- `Wallet.PQ.RestoreWitness.witness_viewHonest`
- `Wallet.PQ.RestoreWitness.witness_noDeepReorg`
- `Wallet.PQ.RestoreWitness.witness_nonempty`
- `Wallet.PQ.RestoreWitness2.witness2_viewHonest`
- `Wallet.PQ.RestoreWitness2.witness2_leaves_nodup`
- `Wallet.PQ.key_leaves_nodup`
- `Wallet.PQ.key_projection`
- `Wallet.PQ.epochRule_fresh_unseen`
- `Wallet.PQ.RestoreWitness3.good_signDeep`
- `Wallet.PQ.RestoreWitness3.good_viewHonest`
- `Wallet.PQ.RestoreWitness3.good2_signDeep`
- `Wallet.PQ.RestoreWitness3.good2_viewHonest`
- `Wallet.PQ.RestoreWitness3.badPick_not_fresh`
- `Wallet.PQ.RestoreWitness3.x1_signDeep`
- `Wallet.PQ.RestoreWitness3.x1_viewHonest`

**Hardened ABI, OR byte-tie, canonical `pq-bytes`, and MA-1 / KDF lemmas**
- `Wallet.PQ.Signer.pqkTxMsg_length`
- `Wallet.PQ.Signer.pqkMsg_ne_pqkTxMsg`
- `Wallet.PQ.ABI.abiPqkTxMsg_eq`
- `Wallet.PQ.ABI.abiPqkTxMsg_noncanon`
- `Wallet.PQ.ABI.abiPqkTxMsg_bad`
- `Wallet.PQ.ABI.abiPqkTxMsg_length`
- `Wallet.PQ.ABI.abiPqkTxMsg_bytes`
- `Wallet.PQ.ABI.abiPqkMsg_ne_abiPqkTxMsg`
- `Wallet.PQ.ABI.abiPqkDigestsNock_eq`
- `Wallet.PQ.ABI.abiPqkDigestsNock_refuse_size`
- `Wallet.PQ.ABI.abiPqkDigestsNock_refuse_bip`
- `Wallet.PQ.ABI.abiPqkDigestsNock_refuse_ma1`
- `Wallet.PQ.ABI.pqBytesCanon_pack7`
- `Wallet.PQ.ABI.unpack7_pack7`
- `Wallet.PQ.ABI.pack7_of_unpack7`
- `Wallet.PQ.ABI.pqBytesCanon_iff_unpack7`
- `Wallet.PQ.ABI.unpack7Canonical_pack7`
- `Wallet.PQ.ABI.pack7_of_unpack7Canonical`
- `Wallet.PQ.ABI.pqBytesCanon_iff_unpack7Canonical`
- `Wallet.PQ.ABI.abiLmsVerifyBip_eq`
- `Wallet.PQ.ABI.abiLmsVerifyBip_iff_sets`
- `Wallet.PQ.ABI.abiSlotUsableNock_eq`
- `Wallet.PQ.ABI.abiSlotUsableNock_bad_seed`
- `Wallet.PQ.ABI.abiNextUsableIdxNock_some`
- `Wallet.PQ.ABI.abiNextUsableIdxNock_none`
- `Wallet.PQ.ABI.abiNextUsableIdxNock_bad_seed`
- `Wallet.PQ.ABI.abiKeygenNock_eq`
- `Wallet.PQ.ABI.abiKeygenNock_refuse_ma1`
- `Wallet.PQ.ABI.abiKeygenNock_refuse_params`
- `Wallet.PQ.ABI.abiKeygenNock_refuse_seed`
- `Wallet.PQ.ABI.abiLmsSignNock_eq`
- `Wallet.PQ.ABI.abiLmsSignNock_refuse_ma1`
- `Wallet.PQ.ABI.abiLmsSignNock_refuse_q`
- `Wallet.PQ.ABI.abiLmsSignNock_refuse_params`
- `Wallet.PQ.ABI.abiLmsSignNock_refuse_seed`
- `Wallet.PQ.ABI.abiLmsSignPqkNock_perInput_eq`
- `Wallet.PQ.ABI.abiLmsSignPqkNock_txWide_eq`
- `Wallet.PQ.ABI.abiLmsSignPqkNock_refuse_mode`
- `Wallet.PQ.ABI.abiLmsSignPqkNock_refuse_bad_len`
- `Wallet.PQ.ABI.abiLmsSignPqkNock_refuse_noncanon`
- `Wallet.PQ.ABI.abiOrVerify_eq`
- `Wallet.PQ.ABI.verifyOrBytes_iff`
- `Wallet.PQ.ABI.verifyOrBytes_iff_decoded`
- `Wallet.PQ.ABI.abiOrVerify_badBranch`
- `Wallet.PQ.ABI.verifyOrLockBytes_iff`
- `Wallet.PQ.ABI.hmacSha512_length`
- `Wallet.PQ.ABI.slhPkSeed_kdfOut_length`
- `Wallet.PQ.ABI.lmsKeyOf_seed_uncond`
- `Wallet.PQ.ABI.ma1Reject_iff`
- `Wallet.PQ.ABI.ma1Reject16_iff`
- `Wallet.PQ.ABI.ma1Reject16_short`
- `Wallet.PQ.ABI.ma1Reject_false_disjoint`
- `Wallet.PQ.ABI.slotUsable_eq_ma1RejectW16`
- `Wallet.PQ.ABI.nextUsableIdx_minimal`
- `Wallet.PQ.ABI.nextUsableIdx_ge_2_32`
- `Wallet.PQ.ABI.nextUsableIdx_none_complete`

### Appendix B. Non-proposed variants: LMS over Tip5

These parameter sets use Tip5 as the LMS hash, with n = 40 and W4 (p = 83). They are not in the proposed whitelist,
and no security theorem covers them.

| Set | LMS typecode | LM-OTS typecode | pk | sig |
|---|---|---|---|---|
| Tip5 H5/W4 | 0xE5000005 | 0xE5000003 | 64 B | 3572 B |
| Tip5 H10/W4 | 0xE5000006 | 0xE5000003 | 64 B | 3772 B |

The typecodes lie inside the range that RFC 8554 §8 reserves for private use (0xDDDDDDDD–0xFFFFFFFF). They are the
RFC SHA-256 code of the same shape plus 0xE5000000: a local choice, not a registered or published assignment. The
Tip5 parameter sets are a variant studied in this artefact only; they are not proposed, and no external specification
of them exists.

- [kernel] `Wallet.PQ.tip5_typecodes`.
  - No binders.
  - Conclusion: `(lmotsTip5 4).typecode = 0xE5000003 ∧ lmsTip5H5W4.typecode = 0xE5000005 ∧
    lmsTip5H10W4.typecode = 0xE5000006`.
- [kernel] `Wallet.PQ.tip5_sizes`.
  - No binders.
  - Conclusion: `(lmotsTip5 4).p = 83 ∧ (lmotsTip5 4).ls = 4 ∧ (lmotsTip5 4).sigLen = 3364 ∧
    lmsTip5H5W4.sigLen = 3572 ∧ lmsTip5H10W4.sigLen = 3772 ∧ lmsTip5H5W4.pkLen = 64`.
- [kernel] `Wallet.PQ.lmsTip5H5W4_valid` and `Wallet.PQ.lmsTip5H10W4_valid`.
  - No binders.
  - Conclusion: `lmsTip5H5W4.Valid` and `lmsTip5H10W4.Valid`.
- [kernel] `Wallet.PQ.lmotsTip5_w4_valid`.
  - No binders.
  - Conclusion: `(lmotsTip5 4).Valid`.
- Tip5-LMS has no external reference implementation and no external specification, and no test vectors for it ship in
  this package. Vectors generated
  by the Lean signer itself would check the signer only against itself, so they are not included.


## Build and verify

**Two separate snapshots.** `packages/pq/` and `packages/cheetah/` are two separate Lean packages. Each is a
snapshot, built and pinned on its own (its own `lakefile.toml`, `lake-manifest.json` and build). Both pin the same
Lean toolchain (`leanprover/lean4:v4.35.0`) and the same VCVio revision, and both contain copies of some shared
modules (`Nock/`, `NockchainTx/`, `Wallet/`). The copies are not one source: a module that is present in both with
different bytes is listed here, and its two versions are each checked only inside their own package. Nothing in either
part claims that the two packages together form one build.

The comparison was made by byte comparison of every path that is present in both packages.

17 paths are present in both packages: 7 with different bytes (3 of them Lean modules, 4 other files) and 10 with identical bytes.

Paths present in both packages with different bytes:

- `.gitignore`: differs
- `lakefile.toml`: differs
- `lake-manifest.json`: differs
- `NockchainTx/CanonicalDefs.lean`: differs
- `NOTICE`: differs
- `Wallet/Keys/Hash.lean`: differs
- `Wallet/SigScheme.lean`: differs

Paths present in both packages with the same bytes (10):

- `lean-toolchain`
- `LICENSE`
- `NockchainTx/CurrentV1Defs.lean`
- `NockchainTx/LegacyV0Defs.lean`
- `NockchainTx/Tip5Defs.lean`
- `NockchainTx/Tip5TxDefs.lean`
- `Nock/Jam.lean`
- `Nock/Tree.lean`
- `Wallet/Tip5Bridge.lean`
- `Wallet/Tip5.lean`

All other files exist in one package only.

## How to verify

Everything below is run independently inside each package directory (`packages/pq/` or `packages/cheetah/`, each holding its own `lakefile.toml`).

1. **Get the sources.** Clone this repository and enter `packages/pq/` or `packages/cheetah/`. No file outside the package directory is required to build.

2. **Toolchain and Mathlib cache.** `lean-toolchain` pins `leanprover/lean4:v4.35.0`. Install Lean through `elan`, which selects the pinned release automatically. Dependencies (Mathlib `v4.35.0`, `VCVio`, and transitive packages) are pinned in `lake-manifest.json` and `lakefile.toml`. Fetch the prebuilt Mathlib cache **before** building so `lake` does not recompile Mathlib from scratch (`VCVio` compiles locally on first build):

   ```bash
   lake exe cache get
   ```

3. **Build.**
   - **`packages/pq/`**: verify all proof modules and all 43 axioms modules (skipping slow interpreted LMS signing `#guard`s such as `Wallet.PQ.Kat.BipS2` and `Wallet.PQ.Kat.Signer` in `PqWalletKat`):

     ```bash
     lake build PqWallet PqWalletAxioms
     ```

     Or run plain `lake build` to build all six default targets (`PqWallet`, `PqWalletAxioms`, `PqWalletKat`, `Nock`, `NockchainTx`, `Wallet`).

   - **`packages/cheetah/`** — build all proof modules and all axioms modules (or plain `lake build` for the five default targets `CheetahWallet`, `CheetahWalletAxioms`, `Nock`, `NockchainTx`, `Wallet`):

     ```bash
     lake build CheetahWallet CheetahWalletAxioms
     ```

   A failing `#guard` fails the build, as does any `sorry` in `Nock` and `NockchainTx` (which compile with `warningAsError = true`). Optional targets outside the default builds:
   - In `packages/cheetah/`: `lake build wallet-verify wallet-verify-tx` builds the two verifier executables.
   - In `packages/pq/`: `lake build PqWalletKatSlh` runs the SLH-DSA-SHA2-128s signing KAT (~22 minutes; one interpreted signature), and `lake exe slh_kat` compiles and runs the NIST ACVP SLH-DSA-SHA2-128s, cross-key negative, hardened ABI, and `pqkMsg` / `pqkTxMsg` KAT suite (also supporting `--diff-kv <file>` for external cross-implementation verification), exiting with status `1` on any failure (note: the first native link compiles transitive Mathlib/Batteries `.c.o` object files).

4. **Axioms rows.** Rows are printed during elaboration. Elaborate each module imported by the root axioms file and write one file per module under `rows-mine/` (stem = module path with `/` written as `_`, without `.lean`; for `packages/pq/`, strip the leading `Wallet/PQ/` prefix first). `map/extract-rows.py` keeps only `'Name' depends on axioms: [...]` and `'Name' does not depend on any axioms` lines, joins wrapped output, and removes `file:line:col:` prefixes.

   In `packages/pq/`:

   ```bash
   mkdir -p rows-mine
   for m in $(sed -n 's/^import //p' PqWalletAxioms.lean | tr . /); do
     s=$(echo "${m#Wallet/PQ/}" | tr / _)
     lake env lean "$m.lean" 2>&1 | python3 ../../map/extract-rows.py > "rows-mine/$s.txt"
   done
   ```

   In `packages/cheetah/` (the root file prints one row itself, so include it too):

   ```bash
   mkdir -p rows-mine
   for m in $(sed -n 's/^import //p' CheetahWalletAxioms.lean | tr . /) CheetahWalletAxioms; do
     s=$(echo "$m" | tr / _)
     lake env lean "$m.lean" 2>&1 | python3 ../../map/extract-rows.py > "rows-mine/$s.txt"
   done
   ```

5. **Expected counts and diff.**

   | Package | Axioms modules imported by root | `#print axioms` lines expected | Names cited and mapped |
   |---|---|---|---|
   | `packages/pq/` | 43 | 968 (912 distinct declarations) | 241 (Part II, Appendix A) |
   | `packages/cheetah/` | 59 (+ root `CheetahWalletAxioms.lean`, 1 row) | 804 (720 distinct declarations; 803 from the 59 modules) | 83 mapped (84 indexed in Part I §5; 1 marked no-row) |

   Inside the package directory, check counts, axioms, and exact parity with the committed row directory (`rows-pq` or `rows-cheetah`):

   ```bash
   cat rows-mine/*.txt | wc -l
   cat rows-mine/*.txt | grep "depends on axioms" | sed 's/.*\[//; s/\].*//' | tr ',' '\n' | sed 's/^ *//' | sort -u
   cat rows-mine/*.txt | grep -c -e sorryAx -e ofReduceBool
   for f in rows-mine/*.txt; do
     diff -u <(sort "$f") <(sort "../../map/rows-pq/$(basename "$f")")   # use rows-cheetah in packages/cheetah/
   done
   ```

   The distinct axioms list contains at most `Classical.choice`, `Quot.sound`, and `propext`; the `sorryAx` / `ofReduceBool` count is `0`; and `diff` produces no output. *(`packages/pq/` also contains 20 uncited `#print axioms` lines in `Wallet/Tip5Bridge.lean`, outside the 43 axioms modules; the Part II total of 968 counts the 43 modules only.)*

6. **Source check.** Inside a package directory (`--exclude-dir=.lake` omits fetched dependencies):

   ```bash
   grep -rnw -e sorry -e native_decide -e bv_decide -e ofReduceBool --include='*.lean' --exclude-dir=.lake .
   ```

   Expected hits (all comments or word-list literals, no proofs):
   - `packages/pq/`: 1 hit — `Wallet/PQ/Kat/SlhFloor.lean` (comment: `"no native_decide"`).
   - `packages/cheetah/`: 3 hits — `Wallet/Params/Primes.lean` (comment: ``"no `native_decide`"``), `Wallet/Tx/AuthTier3Axioms.lean` (comment: ``"no `sorryAx`, no `native_decide`"``), and `Wallet/Keys/WordList.lean` (the BIP-39 word `"sorry"`).

   Step 5 is the authoritative kernel check; this grep inspects source text only.

7. **Map check (no Lean build required).** From the repository root, using Python 3 and its standard library:

   ```bash
   python3 map/check-map.py --part 2 doc/CAMERA-READY.md map/theorem-map-pq.tsv map/rows-pq --src packages/pq
   python3 map/check-map.py --part 1 doc/CAMERA-READY.md map/theorem-map-cheetah.tsv map/rows-cheetah --src packages/cheetah
   python3 map/check-map.py --selftest
   ```

   `map/theorem-map-pq.tsv` contains 241 data rows and `map/theorem-map-cheetah.tsv` contains 83 data rows (`name`, `tier`, `axioms`, `axioms_module`, `spec_section`). Each map check verifies rules R1-R5 (every cited name has a row, every row stays within `{propext, Classical.choice, Quot.sound}`, maps match rows verbatim, every indexed claim is cited in its declared section, and every `[kernel…]`-tagged block references only indexed or known declarations) and exits with `check-map: OK` (matching `map/check-map-pq.out` and `map/check-map-cheetah.out`). `--selftest` runs all 21 mutation fixtures in `map/selftest/` and ends with `0 not caught`. To check against locally regenerated rows from step 4, replace `map/rows-pq` with `packages/pq/rows-mine` (and `map/rows-cheetah` with `packages/cheetah/rows-mine`).

8. **Not reproducible from the packages.** Results marked as produced outside Lean (the independent Rust, Python, C, and C++ implementations, the host test, `dudect`, `valgrind`, the Hoon engine runs, `Wallet.PQ.ABI.Kat`, and Part I's closure scan) come from harnesses not shipped in `packages/`. Their Lean sides (pinned vectors and `#guard` lines) run during the Lean build; the external harnesses do not.
