<p align="center">
  <br />
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/nockchain-wordmark-dark.png" />
    <source media="(prefers-color-scheme: light)" srcset="assets/nockchain-wordmark-light.png" />
    <img alt="Nockchain" src="assets/nockchain-wordmark-light.png" width="300" />
  </picture>
</p>

<h3 align="center">Formal Verification of Nockchain Wallet Signatures</h3>

<p align="center">
  Machine-checked Lean 4 specifications and classical security proofs for Nockchain's current<br />
  Cheetah Schnorr signature stack and its upcoming hash-based post-quantum spending lock.
</p>

<p align="center">
  <code>Lean v4.35.0</code> &nbsp;&middot;&nbsp; <code>Mathlib + VCVio</code> &nbsp;&middot;&nbsp; <code>Apache-2.0</code> &nbsp;&middot;&nbsp; <code>Status: Research Proposal</code>
</p>

<p align="center">
  <a href="#toward-post-quantum-nockchain">Post-Quantum Direction</a> &nbsp;&middot;&nbsp;
  <a href="#artifacts-at-a-glance">Artifacts</a> &nbsp;&middot;&nbsp;
  <a href="#what-is-machine-checked">Proved Results</a> &nbsp;&middot;&nbsp;
  <a href="#assumptions-bounds-and-non-claims">Limits &amp; Bounds</a> &nbsp;&middot;&nbsp;
  <a href="#independent-verification">Verify</a> &nbsp;&middot;&nbsp;
  <a href="doc/CAMERA-READY.md">Full Report</a>
</p>

---

> [!IMPORTANT]
> **Status: proposal — not deployed and not tested on a live node.**
> This repository publishes a research specification and Lean 4 formal-verification artifact, not an activated consensus standard or audited production wallet binary. Throughout this repository, **"post-quantum"** names the *primitive class* (hash-based signatures: RFC 8554 LMS and FIPS 205 SLH-DSA). Every machine-checked security theorem in both packages is proved against a **classical** adversary; no quantum random-oracle model (QROM) claim is made.

---

## Toward Post-Quantum Nockchain

Post-quantum readiness on Nockchain is being specified and formally verified **before** consensus activation, not bolted on afterward. This repository establishes the formal foundation in two companion tracks documented in [doc/CAMERA-READY.md](doc/CAMERA-READY.md) (with the original snapshot also archived at [doc/CAMERA-READY.pdf](doc/CAMERA-READY.pdf)):

1. **Part II — Upcoming Hash-Based Spending Lock ([`packages/pq`](packages/pq)).** A proposed version-2 (`%2`) OR lock combining **LMS** (stateful, RFC 8554) for compact routine spending with **SLH-DSA-SHA2-128s** (stateless, FIPS 205) as a permanent recovery fallback whenever local LMS leaf state is unavailable (for example, after restoring a wallet from its BIP-39 seed).
2. **Part I — Deployed Cheetah Schnorr Architecture ([`packages/cheetah`](packages/cheetah)).** A formalization of Nockchain's existing Schnorr signature scheme over the Cheetah sextic-extension curve and its V1 transaction-verification stack, characterizing deterministic-nonce loss, verifier soundness, sig-hash binding, multi-key unforgeability in the classical ROM, and functional equivalence of a constant-time signer model.

### Proposed `%2` Two-Branch Post-Quantum Lock

```mermaid
flowchart LR
    Seed["64-byte BIP-39 Seed"]
    KDF["Flat HMAC-SHA-512 KDF<br/>tag: nockchain-pq-v1<br/>MA-1 slot filter (p_max = 83)"]
    Lock["%2 Spending Lock<br/>Tip5 root commits to<br/>H(lms-pk) and H(slh-pk)"]
    LMS["Branch p — Primary (Stateful)<br/>LMS-SHA256-M32 / LMOTS-W4<br/>H5: 32 inputs · 2,348 B sig<br/>H10: 1,024 inputs · 2,508 B sig<br/>56 B pk · deterministic C_q (0xFFFD)"]
    SLH["Branch q — Fallback (Stateless)<br/>SLH-DSA-SHA2-128s (FIPS 205)<br/>Pure mode · empty context<br/>Used on seed restore & sweep<br/>32 B pk · 7,856 B sig"]
    Msg["Signed Payload (56 B)<br/>Per-input: encode40(sig-hash) ‖ nockchain-pqk-v1<br/>Tx-wide: encode40(tx-sighash) ‖ nockchain-pqk-t1"]

    Seed --> KDF
    KDF --> LMS
    KDF --> SLH
    Lock -->|"routine spend<br/>(single-use leaf q)"| LMS
    Lock -->|"recovery spend<br/>(locks LMS; rotate seed)"| SLH
    LMS --> Msg
    SLH --> Msg
```

*An optional hybrid construction ANDs a Cheetah `%pkh` key hash into both branches (`%pkh ∧ LMS` or `%pkh ∧ SLH-DSA`); the hybrid layout is specified in prose only (Part II §4.1) and has no Lean statement.*

### Road to Activation

| Milestone | State | Reference |
|---|---|---|
| Two-branch OR-lock design, KDF, MA-1 filter, and deterministic `C_q` specification | Specified (proposal) | [Part II §§1–4](doc/CAMERA-READY.md#part-ii-a-hash-based-post-quantum-spending-lock-for-a-nockchain-wallet-lms-with-an-slh-dsa-sha2-128s-fallback) |
| Classical EUF-CMA reduction, RFC 8554 byte-level verifier tie, and state/ROT trace models in Lean 4 | Machine-checked (`std3` axioms) | [`packages/pq`](packages/pq) · [Part II §§5–6](doc/CAMERA-READY.md#5-security-statements) |
| Cheetah Schnorr ROM reductions, nonce-bias bounds (v1 & opt-in v2), and verifier stack proofs | Machine-checked (`std3` axioms) | [`packages/cheetah`](packages/cheetah) · [Part I §§1–2](doc/CAMERA-READY.md#1-scope-and-pin) |
| Finalized consensus noun layout & canonical z-map rules for `%2` spends and `check:pqk` (with explicit typecode check) | Pending | Part II §4, §7 (A11) |
| Production ABI hardening (exported whitelisted `wallet_pq_lms_verify_bip`, unified `(pub, sig, msg)` order, MA-1 checks on keygen/sign/digests, pinned `nockchain-pq-v1` KDF tag, slot-search exports, tx-wide signing framing) | Machine-checked (`std3` axioms) | [`HardenedABI.lean`](packages/pq/Wallet/PQ/ABI/HardenedABI.lean) · [`OrByteTie.lean`](packages/pq/Wallet/PQ/ABI/OrByteTie.lean) |
| Official NIST FIPS 205 ACVP SLH-DSA-SHA2-128s vectors, cross-key negative vectors, and 56-byte `pqkMsg` / `pqkTxMsg` compiled KATs | Executed (`slh_kat`) | [`SlhKat.lean`](packages/pq/Wallet/PQ/ABI/SlhKat.lean) |
| Audited external C SLH-DSA signer (hedged pure mode), persist-before-release wallet journal, and live-node integration / Hoon differential testing | Pending | Part II §§6.1, 7 (A7, A12, A17), 10 |
| Concrete byte-level OR-verifier characterization (`verifyOrBytes_iff`, `verifyOrLockBytes_iff`), canonical `pack7` `pq-bytes` bijection, and formal `ma1Reject` / slot-minimality / `hmacSha512_length` lemmas (concrete-to-ROM `deployedVerify` bridge remains open in §8) | Machine-checked (`std3` axioms) | [`OrByteTie.lean`](packages/pq/Wallet/PQ/ABI/OrByteTie.lean) |
| Multi-key / ROT security composition and decoupling Mathlib from native C ABI linking | Open research | Part II §8 |

---

## Artifacts at a Glance

Both packages pin Lean `v4.35.0`, `mathlib4` (`v4.35.0`, commit `56a00585`), and `VCVio` (commit `aae1c9cb`). Across every committed `#print axioms` output (`1,772` lines total), every declaration depends exclusively on a subset of Lean's three standard axioms (**`propext`**, **`Classical.choice`**, and **`Quot.sound`** (`std3`)) with **zero** custom `axiom` declarations, **zero** `sorryAx`, and **zero** `Lean.ofReduceBool`.

| Property | Part II: Post-Quantum Lock | Part I: Cheetah Schnorr Wallet |
|---|---|---|
| Package path | [`packages/pq`](packages/pq) | [`packages/cheetah`](packages/cheetah) |
| License | Apache-2.0 ([`LICENSE`](packages/pq/LICENSE), [`NOTICE`](packages/pq/NOTICE)) | Apache-2.0 ([`LICENSE`](packages/cheetah/LICENSE), [`NOTICE`](packages/cheetah/NOTICE)) |
| Lean source files | 155 (137 under `Wallet/PQ/`) | 256 |
| Axioms modules | 43 | 59 + root `CheetahWalletAxioms.lean` |
| `#print axioms` rows | 968 (912 distinct declarations)\* | 804 (720 distinct declarations) |
| Mapped headline claims | 241 ([`theorem-map-pq.tsv`](map/theorem-map-pq.tsv)) | 83 ([`theorem-map-cheetah.tsv`](map/theorem-map-cheetah.tsv))† |
| Security model | Classical: standard-model LMS + classical ROM SLH-DSA-SHA2-128s | Classical ROM, relative to discrete log on `⟨g⟩` |
| Effective primitive class | Hash-based (NIST Category 1, governed by SLH-DSA-128s) | Elliptic-curve Schnorr over `𝔽_{p⁶}` (classical) |
| Default proof targets | `lake build PqWallet PqWalletAxioms` | `lake build CheetahWallet CheetahWalletAxioms` |
| Full default build | `lake build` (also builds `PqWalletKat`) | `lake build` |
| Optional targets | `lake exe slh_kat`, `lake build PqWalletKatSlh` (~22 min) | `lake build wallet-verify wallet-verify-tx` |

\* `packages/pq/Wallet/Tip5Bridge.lean` prints 20 additional uncited lines outside the 43 axioms modules (none referenced by Part II).  
† Part I §5 indexes 84 names; `NockchainTx.Cheetah.checkTyped_zero_empty` is marked `(no row)` (`[by reading]`) and excluded from the 83-row kernel map.

---

## What Is Machine-Checked

Every claim in [doc/CAMERA-READY.md](doc/CAMERA-READY.md) carries an explicit provenance tag audited against [`map/`](map) by [`map/check-map.py`](map/check-map.py). Selected representative kernel theorems are summarized below; see **Part II Appendix A** and **Part I §5** for full indices, exact binders, and source lines.

### Part II — Hash-Based Spending Lock ([`packages/pq`](packages/pq))

| Area | Representative declaration | Summary | Tag |
|---|---|---|---|
| Two-branch OR unforgeability | [`deployedOr_euf_cma_det_sha256`](packages/pq/Wallet/PQ/OrDeploy.lean#L242) | Deployed OR verifier advantage at SHA-256 `H5`/`H10` W4 with deterministic `C_q` is bounded by the LMS bound plus the SLH-DSA-SHA2-128s ROM `securityBound` | `[kernel]` |
| MA-1 conditioned `PK.seed` | [`deployedOr_euf_cma_det_ma1`](packages/pq/Wallet/PQ/OrSlhMa1.lean#L52) | Instantiates the deployed OR headline with `PK.seed` drawn uniformly conditioned on `ma1RejectW = false` | `[kernel]` |
| Memo-counter OR host | [`deployedOr_euf_cma_det_memo`](packages/pq/Wallet/PQ/OrMemo.lean#L166) | Discharges the LMS leaf-freshness hypothesis for the modelled byte-memoized counter wrapper | `[kernel]` |
| LMS ↔ RFC 8554 equivalence | [`lmsVerify_eq_rfc`](packages/pq/Wallet/PQ/Lms.lean#L123) | Proof-level verifier equals the literal RFC 8554 Algorithms 6a/6b and 4b formulation | `[kernel]` |
| Whitelisted LMS profile & hardened ABI | [`verifyBip_iff_sets`](packages/pq/Wallet/PQ/ABI/ByteTie.lean#L386), [`verifyOrBytes_iff_decoded`](packages/pq/Wallet/PQ/ABI/OrByteTie.lean#L294) | Characterizes `verifyBip` (exported via `wallet_pq_lms_verify_bip`) and the hardened Nockchain C ABI exports (`HardenedABI.lean`) including canonical `H5`/`H10` W4 acceptance, MA-1 checks, `pack7` canonicality, and slot-search minimality | `[kernel]` |
| Byte-level LMS & SLH verifiers | [`verifyBytes_iff`](packages/pq/Wallet/PQ/ABI/ByteTie.lean#L92), [`slhVerifyBytes_iff_verifyPure`](packages/pq/Wallet/PQ/ABI/SlhByteTie.lean#L21) | Exact acceptance and canonical wire decoding for all 20 RFC SHA-256 N32 LMS sets and FIPS 205 pure empty-context SLH-DSA-SHA2-128s | `[kernel]` |
| Lean ABI specifications | [`abiKeygen_eq`](packages/pq/Wallet/PQ/ABI/ABIProofs.lean#L17), [`abiLmsSign_eq`](packages/pq/Wallet/PQ/ABI/ABIProofs.lean#L34), [`abiPqkMsg_eq`](packages/pq/Wallet/PQ/ABI/ABIProofs.lean#L69), [`abiPqkDigests_eq`](packages/pq/Wallet/PQ/ABI/ABIProofs.lean#L120) | Functional characterization of keygen, self-verified signing (status `0` on valid inputs), canonical 56-byte message framing, and 160-byte Tip5 lock digests | `[kernel]` |
| Randomizer `C_q` & slot search | [`prfC_bytes`](packages/pq/Wallet/PQ/Sec/PrfC.lean#L23), [`nextUsableIdx_usable`](packages/pq/Wallet/PQ/Wallet/Kdf.lean#L97) | Domain-separated deterministic `C_q` under tag `0xFFFD` (disjoint from `0xFFFE`/`0xFFFF` and chains); soundness (`< 2³²`, usable, in-window) of slot search | `[kernel]` |
| Restore-rotation trace safety | [`rot_key_leaves_nodup`](packages/pq/Wallet/PQ/RotCap.lean#L183) | No `(key, leaf)` pair repeats along modelled rotation (ROT) traces (trace-level only; not composed with EUF-CMA) | `[kernel]` |

### Part I — Cheetah Schnorr Wallet ([`packages/cheetah`](packages/cheetah))

| Area | Representative declaration | Summary | Tag |
|---|---|---|---|
| Single-key EUF-CMA (ROM) | [`cheetah_euf_cma`](packages/cheetah/Wallet/Instance/Euf.lean#L36) | Forking-lemma reduction to discrete log in Mathlib's Cheetah subgroup `G = ⟨g⟩` for limb-hashing Schnorr | `[kernel, in the model]` |
| Deterministic nonce (v1) | [`cheetah_det_euf_cma_closed`](packages/cheetah/Wallet/Instance/Euf.lean#L80), [`cheetah_det_euf_cma_closed_renyi`](packages/cheetah/Wallet/Instance/EufRenyi.lean#L115) | Closed DLog reductions tracking v1 nonce bias via max-ratio `ρ^qS` (`ρ = 3n/p⁴ ≈ 1.441`) and tighter Rényi `R₂^qS` (`R₂ ≈ 1.0174`) | `[kernel, in the model]` |
| Opt-in v2 nonce | [`cheetah_det_euf_cma_v2`](packages/cheetah/Wallet/Instance/EufV2.lean#L45) | Two-digest domain-separated deterministic nonce removing the multiplicative `ρ^qS` / `R₂^qS` factor (`qS · (n/N) < 2⁻³⁰⁰` for `qS ≤ 2⁴⁰`) | `[kernel, in the model]` |
| Curve & subgroup parameters | [`nTorsion_iff`](packages/cheetah/Wallet/Torsion/Torsion.lean#L109), [`embedding_degree_large`](packages/cheetah/Wallet/Params/Embedding.lean#L70) | Subgroup membership characterized by `n • P = 0` without relying on worksheet curve cardinality; embedding degree over `𝔽_{p⁶}` exceeds `2²⁵⁰` | `[kernel]` |
| Byte & transaction verifiers | [`verifyBytes_sound`](packages/cheetah/Wallet/Bytes/Verify.lean#L176), [`verifyBytesFast_eq`](packages/cheetah/Wallet/Fast/SwitchProofs.lean#L14), [`verifyTxBytesFast2_eq_verifyTxBytes`](packages/cheetah/Wallet/Tx/ExecFast/Proofs.lean#L44) | Canonical request parsing, soundness against Mathlib `⟨g⟩` (rejecting off-curve, identity, and non-subgroup keys), and fast-path equality for both verifiers | `[kernel, by name]` |
| Per-spend sig-hash binding | [`spend_binding'`](packages/cheetah/Wallet/SigHash/Game.lean#L210) | ROM collision bound `(q + c)² / (2 · p⁵)` for distinct `(seeds, fee)` sharing a `%1` spend signature digest | `[kernel, in the model]` |
| Multi-key unforgeability | [`multiKey_cheetahStdRO_le`](packages/cheetah/Wallet/Tx/AuthHeadline.lean#L115) | Multi-key EUF-CMA bound for the executable RO scheme across `m + 1` keys on canonical five-limb messages (`Canon`) | `[kernel, in the model]` |
| Key model (BIP-39 / SLIP-10) | [`bip39_iff`](packages/cheetah/Wallet/Keys/Theorems.lean#L319), [`derive_valid`](packages/cheetah/Wallet/Keys/Theorems.lean#L423) | Word-list entropy round-trip equivalence and derived scalar range/public-key invariant as modelled | `[kernel, in the model]` |
| Constant-time signer equality | [`ctSign_eq_spec`](packages/cheetah/Wallet/CT/SignProofs.lean#L167), [`abiSignV1_eq`](packages/cheetah/Wallet/CT/ABIProofs.lean#L31) | *Functional* equality of `ctSign` and its v1/v2 byte ABI with the specification signer (says nothing about execution time) | `[kernel]` |

---

## Claim Provenance System

A full specification of the tag rules appears in **Part I §0** and **Part II §0** of [doc/CAMERA-READY.md](doc/CAMERA-READY.md).

| Tag | Meaning |
|---|---|
| `[kernel]` | Checked by the Lean 4 kernel with `#print axioms` inside `{propext, Classical.choice, Quot.sound}` (`std3`). |
| `[kernel, in the model]` | `[kernel]` theorem over a Lean mathematical model (e.g., Mathlib group, random oracle, or trace transition system), not a compiled binary. |
| `[kernel, by name]` | `[kernel]` theorem referencing a named Lean definition; correspondence with prose is read from source, not proved. |
| `[executed]` | Test, known-answer test (`#guard` or standalone binary), differential run, timing test, or taint run on fixed inputs. Evidence, not proof. |
| `[computed]` | Numerical evaluation or external CAS output (e.g., exact rational formula or Sage point counts); explicitly states if outside the kernel. |
| `[by reading]` | Read directly from a Lean definition or statement without a committed `#print axioms` row. |
| `[assumption]` | Cryptographic, domain-separation, host-state, or consensus hypothesis entering from outside the proof. |
| `[stated]` / `[not kernel]` | Specification prose, design intent, or paper argument with no kernel row. |

---

## Assumptions, Bounds, and Non-Claims

Reviewers should inspect **Part I §4** (*Limits and non-claims*), **Part II §7** (*Assumptions A1–A17*), and **Part II §8** (*Limits and open items*) in [doc/CAMERA-READY.md](doc/CAMERA-READY.md) before citing any result. Key points:

- **Classical, non-tight, time-unbounded theorems.** Neither part provides QROM proofs or formal reductions on adversary running time. In Part II, the LMS bound expands to ~`2²¹` single-target PRE/UD terms at `H10`/`W4`, and the symbolic classical SLH-DSA-SHA2-128s ROM bound evaluates to `≈ 2⁻⁶³` at `qh = 2⁶⁴` and `≈ 2⁻⁴⁷` at `qh = 2⁸⁰, qs = 2¹⁰` (strictly above those powers of two; bracketed by `#guard`s in `Wallet.PQ.Kat.SlhFloor`).
- **Category-1 ceiling & Tip5 trust (Part II).** Overall PQ lock security is bounded by the weaker branch (SLH-DSA-SHA2-128s, NIST Category 1). Public-key hashes, lock root, first-name, and `sig-hash` additionally depend on Tip5 resistance (A15).
- **Stateful LMS discipline & permanent restore lock (Part II).** `sig-hash` is computed per input (`H5` allows 32 spent inputs per key; `H10` allows 1,024). Reusing a leaf on distinct bytes violates `LeafDistinct` / A7–A8 and breaks LMS unforgeability; restoring from seed permanently locks the LMS branch and requires spending via SLH-DSA to sweep into a fresh mnemonic.
- **Part II ABI cautions.** Production callers should use the hardened Nockchain exports in [`HardenedABI.lean`](packages/pq/Wallet/PQ/ABI/HardenedABI.lean) (`wallet_pq_lms_verify_bip`, `wallet_pq_or_verify`, `wallet_pq_slot_usable_nock`, `wallet_pq_next_usable_idx_nock`, `wallet_pq_keygen_nock`, `wallet_pq_pqk_digests_nock`, `wallet_pq_lms_sign_nock`, `wallet_pq_lms_sign_pqk_nock`, `wallet_pq_pqk_tx_msg`) alongside `wallet_pq_slh_verify` and `wallet_pq_pqk_msg`. Legacy exports in [`ABI.lean`](packages/pq/Wallet/PQ/ABI/ABI.lean) (`wallet_pq_lms_verify(pub, msg, sig)`, `wallet_pq_lms_sign`) remain only for backwards compatibility and do not enforce the MA-1 whitelist or unified `(pub, sig, msg)` argument order. SLH-DSA signing is not exported by Lean (A17).
- **C ABI packaging & startup OOM guard (Part II).** No standalone `libwallet_pq` static/shared library target, C header, or C/Rust `ByteArray` FFI shim ships in [`packages/pq/lakefile.toml`](packages/pq/lakefile.toml) yet, and `HardenedABI`'s import closure still pulls transitive Mathlib/VCVio/HashSig modules into native links. Compiled executables importing ABI modules **must not** transitively import `Wallet.PQ.Hash.Tip5Canon` (its `Fintype CDigest` instance OOMs at startup); verify with `python3 scripts/check-abi-closure.py`.
- **Cheetah v1 deterministic-nonce cap (Part I).** Non-uniform reduction `trunc(Tip5(pk, m, sk)) mod n` (`3p` vs. `2p` preimages, total variation `< 0.037`) imposes a per-key signing cap on what the v1 proof implies: `0.527` bits lost per signature via max-ratio (`ρ ≈ 1.441`; floor reaches `1` at `qS = 362` for `qH = 2⁶⁴`), improved to `0.0249` bits per signature via Rényi divergence (`R₂ ≈ 1.0174`; kernel-checked squared-bound floor `< 1` up to `qS = 7,650` for `qH ≤ 2⁶⁴`). The opt-in v2 two-digest nonce removes this factor (not wire-identical to v1).
- **Per-spend authorization & constant-time boundary (Part I).** Signatures authorize a single spend's `(seeds, fee)`, not the enclosing transaction; transaction verification is relative to a supplied `TxCtx`. Kernel proofs on `ctSign` establish *functional equality only*: side-channel claims rest exclusively on scoped, external `dudect` and `valgrind` harness runs.
- **Unshipped external evidence.** Harnesses produced outside Lean (the Hoon engine, independent Rust/Python/C/C++ differential tools, `Wallet.PQ.ABI.Kat`, Part I's closure scan, `dudect`, and `valgrind`) are not bundled here; only their fixed vector tables and Lean `#guard` / compiled `slh_kat` checks run locally. Official NIST FIPS 205 ACVP `SLH-DSA-SHA2-128s` pure empty-context vectors (`tcId=159`, `471`, `266`) and cross-key negative vectors run in compiled `lake exe slh_kat` ([`SlhKat.lean`](packages/pq/Wallet/PQ/ABI/SlhKat.lean)).

---

## Repository Layout

```text
.
├── LICENSE                   # Apache License 2.0 (also copied inside each standalone package)
├── assets/                   # Dual-theme Nockchain wordmark PNGs for dark and light views
├── doc/
│   ├── CAMERA-READY.md       # Full claim-tagged technical report (Parts I & II + verification guide)
│   └── CAMERA-READY.pdf      # Rendered archive of the initial camera-ready snapshot
├── map/
│   ├── check-map.py          # Zero-dependency Python 3 theorem-map & provenance auditor (rules R1–R5)
│   ├── extract-rows.py       # Extracts normalized `#print axioms` rows from Lean stdout/stderr
│   ├── make-map.py           # Helper used to build TSV theorem maps from axiom rows
│   ├── theorem-map-pq.tsv    # 241 mapped Part II kernel declarations
│   ├── theorem-map-cheetah.tsv # 83 mapped Part I kernel declarations
│   ├── rows-pq/              # 43 committed `#print axioms` logs (968 lines)
│   ├── rows-cheetah/         # 60 committed `#print axioms` logs (804 lines)
│   └── selftest/             # 21 negative/positive mutation fixtures for check-map.py
├── packages/
│   ├── pq/                   # Part II — LMS + SLH-DSA-SHA2-128s spending lock (Lean v4.35.0)
│   └── cheetah/              # Part I  — Cheetah Schnorr wallet & tx verifier (Lean v4.35.0)
└── scripts/
    └── check-abi-closure.py  # Static import-closure & Tip5Canon OOM guard for HardenedABI / SlhKat
```

---

## Independent Verification

### 1. Instant audit (no Lean installation required)

Using Python 3 (standard library only) from the repository root, verify both theorem maps against [doc/CAMERA-READY.md](doc/CAMERA-READY.md), the Lean sources, and the committed `#print axioms` logs, then run the 21-case mutation self-test:

```bash
python3 map/check-map.py --part 2 doc/CAMERA-READY.md map/theorem-map-pq.tsv map/rows-pq --src packages/pq
python3 map/check-map.py --part 1 doc/CAMERA-READY.md map/theorem-map-cheetah.tsv map/rows-cheetah --src packages/cheetah
python3 map/check-map.py --selftest
python3 scripts/check-abi-closure.py
```

Both map checks exit `0` with `check-map: OK`, and the self-test finishes with `selftest: 21 cases, 0 not caught`. *(Informational `WARN R4` lines (`warn=689` in Part II and `warn=9` in Part I) flag non-theorem definitions and unindexed helper rows that emit `#print axioms` output and are expected, not errors.)*

### 2. Toolchain and Mathlib cache

Install [elan](https://github.com/leanprover/elan); it automatically activates `leanprover/lean4:v4.35.0` from each package's `lean-toolchain` file. Inside the package directory (`packages/pq` or `packages/cheetah`), fetch the prebuilt Mathlib cache **before** building so `lake` does not recompile Mathlib from scratch:

```bash
lake exe cache get
```

> [!TIP]
> `packages/pq` and `packages/cheetah` pin identical `lake-manifest.json` revisions (Mathlib `v4.35.0` and `VCVio` `aae1c9cb`), but each package directory is independent and requires its own `lake exe cache get` (note `VCVio` compiles locally on first build).

### 3. Build proofs, axiom modules, and KATs

**Part II (`packages/pq`):**

```bash
# All proof modules and all 43 axioms modules (skips slow interpreted signing KATs in PqWalletKat)
lake build PqWallet PqWalletAxioms

# Full default build (also executes PqWalletKat, including interpreted H5/H10 LMS signing in BipS2)
lake build

# Optional targets outside the default build
lake exe slh_kat             # Compiled NIST ACVP SLH-DSA, cross-key negative, hardened ABI, and pqkMsg/pqkTxMsg KAT suite
lake build PqWalletKatSlh    # Interpreted SLH-DSA-SHA2-128s sign KAT (~22 min)
```

**Part I (`packages/cheetah`):**

```bash
# All proof modules and all axioms modules (or plain `lake build`)
lake build CheetahWallet CheetahWalletAxioms

# Optional extracted verifier binaries
lake build wallet-verify wallet-verify-tx
```

### 4. Re-extract `#print axioms` rows and check source text

Run inside `packages/pq` (expect **43** files, **968** lines):

```bash
mkdir -p rows-mine
for m in $(sed -n 's/^import //p' PqWalletAxioms.lean | tr . /); do
  s=$(echo "${m#Wallet/PQ/}" | tr / _)
  lake env lean "$m.lean" 2>&1 | python3 ../../map/extract-rows.py > "rows-mine/$s.txt"
done
for f in rows-mine/*.txt; do
  diff -u <(sort "$f") <(sort "../../map/rows-pq/$(basename "$f")")
done
```

Run inside `packages/cheetah` (expect **60** files including `CheetahWalletAxioms.txt`, **804** lines):

```bash
mkdir -p rows-mine
for m in $(sed -n 's/^import //p' CheetahWalletAxioms.lean | tr . /) CheetahWalletAxioms; do
  s=$(echo "$m" | tr / _)
  lake env lean "$m.lean" 2>&1 | python3 ../../map/extract-rows.py > "rows-mine/$s.txt"
done
for f in rows-mine/*.txt; do
  diff -u <(sort "$f") <(sort "../../map/rows-cheetah/$(basename "$f")")
done
```

Confirm strictly standard axioms and zero proof escape hatches:

```bash
cat rows-mine/*.txt | grep "depends on axioms" | sed 's/.*\[//; s/\].*//' | tr ',' '\n' | sed 's/^ *//' | sort -u
# Expected subset of: Classical.choice, Quot.sound, propext

grep -rnw -e sorry -e native_decide -e bv_decide -e ofReduceBool --include='*.lean' --exclude-dir=.lake .
# Expected non-proof hits only:
#   packages/pq:      1 comment  (Wallet/PQ/Kat/SlhFloor.lean)
#   packages/cheetah: 2 comments (Wallet/Params/Primes.lean, Wallet/Tx/AuthTier3Axioms.lean)
#                     1 BIP-39 word ("sorry" in Wallet/Keys/WordList.lean)
```

Re-run `map/check-map.py` with `packages/pq/rows-mine` (or `packages/cheetah/rows-mine`) in place of the committed row directory to validate end to end against your locally elaborated rows. See [How to verify](doc/CAMERA-READY.md#how-to-verify) for full details.

---

## Package Independence & Licensing

`packages/pq` and `packages/cheetah` are intentionally maintained as independent snapshots rather than a unified Lake workspace. They share 17 file paths — 10 byte-identical and 7 differing (enumerated in [Build and verify](doc/CAMERA-READY.md#build-and-verify)); among Lean sources, `NockchainTx/CanonicalDefs.lean` and `Wallet/SigScheme.lean` differ only in comments, while `packages/pq/Wallet/Keys/Hash.lean` adds `toBE_inj_mod` and `toBE_four_injective`.

Both packages are licensed under the **Apache License 2.0** (see root [`LICENSE`](LICENSE)). Third-party attributions (including modules adapted from `nock-pure-lean`, `VCVio`, and the Rust Tip5 implementation in `nockchain-math`) are recorded in [`packages/pq/LICENSE`](packages/pq/LICENSE), [`packages/pq/NOTICE`](packages/pq/NOTICE), [`packages/cheetah/LICENSE`](packages/cheetah/LICENSE), and [`packages/cheetah/NOTICE`](packages/cheetah/NOTICE).
