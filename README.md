# Deterministic elliptic curve logarithms over finite fields in polynomial space

[Read the preprint](paper/manuscript.pdf) · [Lean statement](Review/formal/ProblemStatement.lean) · [Proof](Review/formal/ProblemProof.lean) · [Timeline](#timeline) · [Research checkpoints](#research-checkpoints)

**Preprint for independent review, 15 December 2026.** This AI-assisted project gives a formal proof of a deterministic classical algorithm for elliptic curve logarithms over arbitrary finite fields in a polynomial basis. For two points on a smooth Weierstrass curve, the machine returns the order of the base point and the least nonnegative logarithm, or reports nonmembership.

With $b$ the bit length of the field cardinality, the bound is $2^{O(\sqrt{b\log b})}$ steps and polynomial space. The [formal specification](Review/formal/ProblemStatement.lean#L75-L95) quantifies one single-tape machine and one pair of resource constants before all valid inputs. It also bounds the cost in terms of the encoded input length. These asymptotic bounds do not establish practical performance at any particular field size.

## Development and concurrent work

The two [archived drafts](#research-checkpoints) record the progression from a proposed bound to a formally checked result. We revised the manuscript after learning of the concurrent elliptic curve preprint. Both archived drafts remain unchanged.

### Timeline

All times below are UTC on **15 December 2026**. The two X posts published the SHA-256 hashes of the archives. The drafts themselves were made public later in [this repository](https://github.com/LucBefpon/elliptic-logarithms-lean/commit/4fcd508646f657db050f97cf2acf1fff53a7e6ac).

| Time (UTC) | Record | What it documents |
|---|---|---|
| 07:56:12 | [First X post](https://x.com/Befpon/status/2132746532101214680) | Hash of [checkpoint 1](checkpoints/checkpoint-1.zip), which proposed the time and space bounds for the marked prime-field problem and explored an extension. |
| 14:52:32 | [Local verification log](verification/external-3.log#L19) | Completion of the external checks for the integrated proof recorded in checkpoint 2. |
| 15:43:53 | [Kaiyi Zhang’s release commit](https://github.com/kzoacn/math/commit/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d) | Git records this time for the commit introducing the elliptic curve preprint and its supplement. |
| 15:49:55 | [Second X post](https://x.com/Befpon/status/2132865746590138476) | Hash of [checkpoint 2](checkpoints/checkpoint-2.zip), which includes the 106-page draft, key Lean files and verification record. |

The first hash was posted **7 hours 47 minutes 41 seconds before** the recorded release commit, and the second **6 minutes 2 seconds after** it. Zhang’s [release history](https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/history.md#L3-L6) dates the first public version to 15 December. The [Chinese companion](https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/supplement/paper/main.tex#L69) carries a 14 December revision date. The Git timestamp alone cannot establish the exact time of first public availability or who made the discovery first.

### Scope of the overlap

Kaiyi Zhang's [elliptic curve preprint](https://github.com/kzoacn/math/tree/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026) and [Chinese companion](https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/supplement/paper/intro.tex#L35-L48) state overlapping results. The companion gives the same joint asymptotic time and space bounds. The methods share substantial mathematical ideas. We make no priority claim for these bounds or the broad strategy.

The [manuscript comparison](Review/manuscript/related.typ) addresses [Zhang’s earlier Lean development](https://github.com/kzoacn/math/tree/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/ec-dlog). Zhang’s [subsequent release](https://github.com/kzoacn/math/releases/tag/ec-dlog-lean-v1) also formalizes a deterministic single-tape time bound for elliptic curve logarithms. Its [scope statement](https://github.com/kzoacn/math/blob/da1a0f64cfafdffb6dc58934c458d2684a0ea0b2/lean/ec-dlog-lean/README.md) treats the earlier working-space bound separately. Our [Lean specification](Review/formal/ProblemStatement.lean) gives simultaneous time and polynomial-space bounds for the same machine.

This work builds on Zhang's earlier multiplicative discrete logarithm work and incorporates a [port of selected Lean routines](Review/port/README.md) under the [original MIT license](Review/port/LICENSE).

OpenAI Codex and specialized subagents contributed to the mathematics, software, formalization, literature review and writing. The manuscript details their roles. Independent human mathematical review is welcome.

## Verification

The [proof guide](Review/audit/ProofMap.md) links the manuscript to 108 Lean declarations. The final command in the clean replay instructions compares the regenerated guide with this copy.

The two principal proof endpoints are [EllipticLogarithm.solution](Review/formal/ProblemProof.lean) and [SharpQuadraticSum.solution](Review/formal/SharpProof.lean). The latter addresses [incomplete rational quadratic sums](Review/formal/SharpStatement.lean).

On 15 December 2026 the [clean rebuild](verification/public-rebuild/standalone-2.log) of all 979 local Lean source files in the public selection passed fresh kernel replay. The [export checks](verification/public-rebuild/export-standalone-2.log) passed with Nanoda, Lean4Lean, leanchecker-paranoid and leanchecker. The [regenerated guide](verification/public-rebuild/checked-map-standalone-2.log) matches the published copy. These are project-run verification records. The [earlier logs](verification/external-3.log) cover the larger integrated build in checkpoint 2.

To compare the checkout with the exact sources used in this rebuild, run `shasum -a 256 -c verification/public-rebuild/sources.sha256`.

To inspect the included source manifest and list the local Lean modules, run these commands at the repository root with Python 3.11 or later.

```sh
shasum -a 256 -c PROOF.sha256
python3 -I -B Review/checks/fresh.py --list
```

For a clean replay use Git, the pinned Lean 4.36.0 toolchain and a Unix environment. The first command fetches public dependencies. Compilation and replay can take hours. Use fresh labels for repeat runs.

```sh
python3 -I -B Review/checks/sources.py
python3 -I -B Review/checks/public.py deps
python3 -I -B Review/checks/fresh.py --tag proof --public-tag deps
python3 -I -B Review/checks/map.py proof
```

The additional command `python3 -I -B Review/checks/external.py proof` expects leanexport, nanoda_bin, lean4lean, leanchecker-paranoid and leanchecker in the Lean toolchain bin directory. For the manuscript use [main.typ](Review/manuscript/main.typ) with Typst 0.15.1.

## Research checkpoints

Compare the SHA-256 values below with the [first](https://x.com/Befpon/status/2132746532101214680) and [second](https://x.com/Befpon/status/2132865746590138476) public posts. The ZIPs preserve the exact bytes of the earlier drafts. Their internal dates come from the local system clock. For the current attribution and verification scope, use the revised preprint above.

| Archive | Contents | SHA-256 |
|---|---|---|
| [Checkpoint 1](checkpoints/checkpoint-1.zip) | Proposed bound in the marked prime-field setting and notes on an extension | `3cf73b676471f11b54261d2b6fbd138d8500da5e66e0c33777b52d0542abaaf3` |
| [Checkpoint 2](checkpoints/checkpoint-2.zip) | Earlier 106-page manuscript, key Lean files and verification record | `114ebdabfa567e49a8509a0c0ac0e6f47729b4827fdcab1d33b224b33269b993` |

Verify the original ZIP files directly with `shasum -a 256 -c checkpoints/SHA256SUMS`. They also contain digests of separate supporting archives retained privately. Those archives are unnecessary for checking these two hashes.

### Checkpoint 3 · Lattice counting

The [third commitment](checkpoints/checkpoint-3.sha256) records the SHA-256 digest of a private research draft on exact lattice counting. The archive remains private pending further verification and review. The [GitHub release record](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-3) dates the public disclosure of the digest. The commitment makes no claim of correctness or priority.

```text
4d0db59244724e39beb45f42b8bb721f23714a959b6a2426c9fb8252e546468b  Counting-L1.zip
```

### Checkpoint 4 · Lattice counting and continuous volume

Checkpoint 4 records two private research drafts on exact lattice counting and continuous volume. The first archive preserves the original draft. The supplement captures subsequent work on the constructions, tests and partial Lean proofs.

```text
3355b3e6aad8822f28389adfdd535fae0f3c2ac640bf2234dd3fd810caab89dc  Counting-L2.zip
24fad53c9c4018a777f787cf42f6b9fe029c5173b26884885cb031d22123afb1  Counting-L2-supplement.zip
```

The [checksum file](checkpoints/checkpoint-4.sha256) and [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-4) document when the digests were made public. Both archives remain private pending review. This record makes no claim of correctness or priority.

### Checkpoint 5 · Elliptic nets, lattice counting and exact volume

The [fifth commitment](checkpoints/checkpoint-5.sha256) records six private archives. These include three earlier drafts and one working snapshot from each project. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-5) dates public disclosure of the digests. Review is ongoing. This record makes no claim of correctness or priority.

### Checkpoint 6 · Verification, counting and exact volume

The [sixth commitment](checkpoints/checkpoint-6.sha256) covers five private archives containing verification records, research drafts and supporting calculations. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-6) dates public disclosure of their digests. Review is ongoing. This record makes no claim of correctness or priority.

### Checkpoint 7 · Verification, counting and exact volume

The [seventh commitment](checkpoints/checkpoint-7.sha256) covers four private archives from the three research projects. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-7) records when the digests became public. The drafts and verification records remain under review. This checkpoint makes no claim of correctness or priority.

### Checkpoint 8 · Verification, counting and exact volume

The [eighth commitment](checkpoints/checkpoint-8.sha256) covers seven private archives, including three project snapshots and four preserved research records. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-8) dates the public disclosure of the digests. Review is ongoing. The checkpoint makes no claim of correctness or priority.

### Checkpoint 9 · Verification, counting and exact volume

The [ninth commitment](checkpoints/checkpoint-9.sha256) covers seven private archives, including four workspace snapshots and three earlier research records. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-9) dates the public disclosure of the digests. Review is ongoing. This record makes no claim of correctness or priority.

### Checkpoint 10 · Verification, counting and exact volume

The [tenth commitment](checkpoints/checkpoint-10.sha256) covers eight private archives, including four workspace snapshots and four earlier research records. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-10) dates the public disclosure of the digests. The commitment makes no claim of correctness or priority.

A [separate supplement](checkpoints/checkpoint-10-supplement.sha256) records one further private archive completed after the eight original digests were published. It has its own [release timestamp](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-10-supplement).

### Checkpoint 11 · Verification, counting and exact volume

The [eleventh commitment](checkpoints/checkpoint-11.sha256) covers seven private archives. Four preserve working project snapshots and three preserve separate research records. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-11) dates disclosure of the digests. Review continues. This record makes no claim of correctness or priority.

### Checkpoint 12 · Verification, counting and exact volume

The [twelfth commitment](checkpoints/checkpoint-12.sha256) covers seven private archives. Four preserve working project snapshots and three preserve separate research records. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-12) dates disclosure of the digests. Review continues. This record makes no claim of correctness or priority.

A [separate supplement](checkpoints/checkpoint-12-supplement.sha256) records a later private archive of the three-coin size bounds and verification files. It has its own [release timestamp](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-12-supplement).

### Checkpoint 13 · Research and publication review

The [thirteenth commitment](checkpoints/checkpoint-13.sha256) covers ten private archives. Four capture research workspaces, one records the publication review inventory and five preserve separate research records. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-13) dates disclosure of the digests. Review continues. This record makes no claim of correctness or priority.

### Checkpoint 14 · Research and verification

The [fourteenth commitment](checkpoints/checkpoint-14.sha256) covers eleven private archives. Six document research and review work, and five preserve separate research records. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-14) dates the disclosure of the digests. Review continues. This record makes no claim of correctness or priority.

### Checkpoint 15 · Research and publication review

The [fifteenth commitment](checkpoints/checkpoint-15.sha256) covers 7 private archives. Five record work across the research and review projects. The remaining archives preserve separate research records. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-15) dates the disclosure of these digests. This record makes no claim of correctness or priority.

### Checkpoint 16 · Research and verification updates

The [sixteenth commitment](checkpoints/checkpoint-16.sha256) covers 10 private archives. Five record work across the research and review projects. The remaining archives preserve separate research records. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-16) dates the disclosure of these digests. This record makes no claim of correctness or priority.

### Checkpoint 17 · Research and verification updates

The [seventeenth commitment](checkpoints/checkpoint-17.sha256) covers 11 private archives. Five record work across the research and review projects. The remaining archives preserve separate research records. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-17) dates the disclosure of these digests. This record makes no claim of correctness or priority.

### Checkpoint 18 · Research and verification updates

The [eighteenth commitment](checkpoints/checkpoint-18.sha256) covers 12 private archives. Five record work across the research and review projects. The remaining archives preserve separate research records. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-18) dates the disclosure of these digests. This record makes no claim of correctness or priority.

### Checkpoint 19 · Research and verification updates

The [nineteenth commitment](checkpoints/checkpoint-19.sha256) covers 11 private archives, including five project snapshots and six separate research records. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-19) dates the disclosure of these digests. Review is ongoing. This record makes no claim of correctness or priority.

### Checkpoint 20 · Quadratic preprints and research updates

The [twentieth commitment](checkpoints/checkpoint-20.sha256) records 12 SHA-256 digests. Two cover the public preprint packages below. The remaining 10 cover private research and verification archives, including work in progress. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-20) dates disclosure of these digests. This record makes no claim of correctness or priority.

### Checkpoint 21 · Research and verification updates

The [twenty-first commitment](checkpoints/checkpoint-21.sha256) records 13 SHA-256 digests for private archives across seven projects. These include work in progress. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-21) dates disclosure of these digests. This record makes no claim of correctness or priority.

### Checkpoint 22 · Research and verification updates

The [twenty-second commitment](checkpoints/checkpoint-22.sha256) records 9 SHA-256 digests for private archives across eight projects. These include work in progress. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-22) dates disclosure of these digests. This record makes no claim of correctness or priority.

### Checkpoint 23 · Research and verification updates

The [twenty-third commitment](checkpoints/checkpoint-23.sha256) records 13 SHA-256 digests for private archives across eight projects. These include work in progress. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-23) dates disclosure of these digests. This record makes no claim of correctness or priority.

### Checkpoint 24 · Research and verification updates

The [twenty-fourth commitment](checkpoints/checkpoint-24.sha256) records 22 SHA-256 digests for private archives across twelve projects. These include work in progress. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-24) dates disclosure of these digests. This record makes no claim of correctness or priority.

### Checkpoint 25 · Research and verification updates

The [twenty-fifth commitment](checkpoints/checkpoint-25.sha256) records 19 SHA-256 digests for private archives across thirteen projects. These include work in progress. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-25) dates disclosure of these digests. This record makes no claim of correctness or priority.

### Checkpoint 26 · Research and verification updates

The [twenty-sixth commitment](checkpoints/checkpoint-26.sha256) records 86 SHA-256 digests for private archives across sixteen projects. These include work in progress. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-26) dates disclosure of these digests. This record makes no claim of correctness or priority.

### Checkpoint 27 · Research and verification updates

The [twenty-seventh commitment](checkpoints/checkpoint-27.sha256) records 11 SHA-256 digests for private archives across eight projects. These include the completed Review handoff and ongoing verification work. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-27) dates disclosure of these digests. This record makes no claim of correctness or priority.

### Checkpoint 28 · Research and verification updates

The [twenty-eighth commitment](checkpoints/checkpoint-28.sha256) records 11 SHA-256 digests for private archives across 9 projects. These include the completed Lattice and Volume handoffs, private referee reports and ongoing research surveys. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-28) dates disclosure of these digests. This record makes no claim of correctness or priority.

### Checkpoint 29 · Manuscript revisions and research reviews

The [twenty-ninth commitment](checkpoints/checkpoint-29.sha256) records 11 SHA-256 digests for private archives covering manuscript revisions, research reviews, the working portfolio synthesis and its index. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-29) dates disclosure of the digests. Several reviews were ongoing. This record makes no claim of correctness or priority.

### Checkpoint 30 · Research synthesis and independent reviews

The [thirtieth commitment](checkpoints/checkpoint-30.sha256) records 13 SHA-256 digests for private archives covering a revised manuscript, independent reviews, the updated portfolio synthesis and its index. The archives include the original review inputs and subsequent revisions to two research notes. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-30) dates disclosure of the digests. Several reviews were ongoing. This record makes no claim of correctness or priority.

### Checkpoint 31 · Research notes and verification updates

The [thirty-first commitment](checkpoints/checkpoint-31.sha256) records 16 SHA-256 digests for private archives covering research notes, independent reviews and the portfolio index. The archives include a completed referee report, inputs for three new reviews and work in progress. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-31) dates disclosure of the digests. Several reviews were ongoing. This record makes no claim of correctness or priority.

### Checkpoint 32 · Portfolio assessment and research reviews

The [thirty-second commitment](checkpoints/checkpoint-32.sha256) records 21 SHA-256 digests for private archives covering research notes, independent reviews and the portfolio index. The archives include a completed literature review, the current research assessment and inputs for five new reviews. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-32) dates disclosure of the digests. Several reviews were ongoing. This record makes no claim of correctness or priority.

### Checkpoint 33 · Portfolio synthesis and research reviews

The [thirty-third commitment](checkpoints/checkpoint-33.sha256) records 29 SHA-256 digests for private archives covering research notes, independent reviews and the portfolio index. They include the completed portfolio synthesis, new mathematical drafts, completed referee reports and inputs for eight new reviews. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-33) dates disclosure of the digests. Several reviews were ongoing. This record makes no claim of correctness or priority.

### Checkpoint 34 · Independent reviews and research updates

The [thirty-fourth commitment](checkpoints/checkpoint-34.sha256) records 33 SHA-256 digests for private archives covering research notes, independent reviews and the portfolio index. They include six completed reports, new mathematical drafts, a verification transcript and inputs for four new assignments. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-34) dates disclosure of the digests. Several reviews were ongoing. This record makes no claim of correctness or priority.

### Checkpoint 35 · Manuscript revisions and research reviews

The [thirty-fifth commitment](checkpoints/checkpoint-35.sha256) records 34 SHA-256 digests for private archives covering research notes, independent reviews and the portfolio index. They include manuscript revisions, proof drafts, verification records and a new review of related literature. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-35) dates disclosure of the digests. Several reviews were ongoing. This record makes no claim of correctness or priority.

### Checkpoint 36 · Manuscript revisions and research reviews

The [thirty-sixth commitment](checkpoints/checkpoint-36.sha256) records 37 SHA-256 digests for private archives covering research notes, independent reviews and the portfolio index. They include manuscript revisions, proof drafts, verification records and a new review of related literature. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-36) dates disclosure of the digests. Several reviews were ongoing. This record makes no claim of correctness or priority.

### Checkpoint 37 · Manuscript revisions and research reviews

The [thirty-seventh commitment](checkpoints/checkpoint-37.sha256) records 41 SHA-256 digests for private archives covering research notes, independent reviews and the portfolio index. They include manuscript revisions, proof drafts, verification records and a new review of related literature. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-37) dates disclosure of the digests. Several reviews were ongoing. This record makes no claim of correctness or priority.

### Checkpoint 38 · Manuscript revisions and research reviews

The [thirty-eighth commitment](checkpoints/checkpoint-38.sha256) records 42 SHA-256 digests for private archives covering research notes, independent reviews and the portfolio index. They include manuscript revisions, proof drafts, verification records and a new review of related literature. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-38) dates disclosure of the digests. Several reviews were ongoing. This record makes no claim of correctness or priority.

### Checkpoint 39 · Manuscript revisions and research reviews

The [thirty-ninth commitment](checkpoints/checkpoint-39.sha256) records 45 SHA-256 digests for private archives covering research notes, independent reviews and the portfolio index. They include manuscript revisions, proof drafts, verification records and a new review of related literature. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-39) dates disclosure of the digests. Several reviews were ongoing. This record makes no claim of correctness or priority.

### Checkpoint 40 · Formal proofs and manuscript reviews

The [fortieth commitment](checkpoints/checkpoint-40.sha256) records 45 SHA-256 digests for private archives covering research notes, independent reviews and the portfolio index. They include formal proof sources, verification records and revised manuscripts. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-40) dates disclosure of the digests. Several reviews were ongoing. This record makes no claim of correctness or priority.

### Checkpoint 41 · Expanded verification and independent reviews

The [forty-first commitment](checkpoints/checkpoint-41.sha256) records 48 SHA-256 digests for private archives covering research notes, independent reviews and the portfolio index. They include formal proof sources, verification records and revised manuscripts. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-41) dates disclosure of the digests. Several reviews were ongoing. This record makes no claim of correctness or priority.

### Checkpoint 42 · Manuscript and proof updates

The [forty-second commitment](checkpoints/checkpoint-42.sha256) records 48 SHA-256 digests for private archives covering research notes, independent reviews and the portfolio index. They include formal proof sources, verification records and revised manuscripts. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-42) dates disclosure of the digests. Several reviews were ongoing. This record makes no claim of correctness or priority.

### Checkpoint 43 · Independent replay and manuscript reviews

The [forty-third commitment](checkpoints/checkpoint-43.sha256) records 48 SHA-256 digests for private archives covering research notes, independent reviews and the portfolio index. They include formal proof sources, verification records and revised manuscripts. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-43) dates disclosure of the digests. Several reviews were ongoing. This record makes no claim of correctness or priority.

### Checkpoint 44 · Manuscript revisions and formal proof sources

The [forty-fourth commitment](checkpoints/checkpoint-44.sha256) records five SHA-256 digests for two private manuscript source archives, their review records and the associated Lean sources and audit reports. The [GitHub release](https://github.com/LucBefpon/elliptic-logarithms-lean/releases/tag/checkpoint-44) dates disclosure of the digests. This record makes no claim of correctness, priority or complete formal verification.

### Related preprints

[Counting lattice points in a single centered planar ellipse](https://github.com/LucBefpon/lattice-counting/releases/tag/ellipses-v2.1) includes an elementary proof, selected Lean results and reproducible checks. The revised paper explains the connection to Ganz’s earlier boundary count.

The [joint release on relative and fractional Helly theorems](https://github.com/LucBefpon/lattice-counting/releases/tag/helly-v2.1) includes both preprints, ten Lean modules for five supporting results, the verification record and finite tests. The main geometric arguments are written proofs.

[A single positive quadratic equation on a path](https://github.com/LucBefpon/lattice-counting/releases/tag/paths-v1) studies existence and counting for a prescribed target. [Integer quadratic programming with few constraints](https://github.com/LucBefpon/lattice-counting/releases/tag/quadratic-v1) studies minimization under linear constraints. Both preprints include written proofs, Lean checks of selected results and reproducible numerical tests.

[From k-cliques to lattice counts and volumes of integral polytopes in dimension 2k](https://github.com/LucBefpon/lattice-counting/releases/tag/guards-v1) and [Counting with one positive equation](https://github.com/LucBefpon/lattice-counting/releases/tag/sparse-v1) give two ways to recover a clique count. The releases include written proofs, Lean verification of selected identities and reproducible numerical checks.

[When the largest gap exceeds the last unique representation](https://github.com/LucBefpon/lattice-counting/releases/tag/four-v1) classifies four-coin reversals. The release includes the preprint, 20 Lean proof modules, verification records and numerical tests. Lean covers the classification and gap formula given the two maxima. The extremal bounds and asymptotic count rely on written proofs.

[Three coins and a triangle](https://github.com/LucBefpon/lattice-counting/releases/tag/threshold-v1) studies the largest amount with fewer than a specified number of representations. Its public release includes the preprint, Lean sources for the encoding and bit-length bounds, and four computational checks. The running time and complexity classifications rely on written proofs.

[Arbitrary finite fluctuations in rational triangles and three-variable denumerants](https://github.com/LucBefpon/lattice-counting/releases/tag/triangles-v1) develops a counting result recorded in the private drafts behind checkpoints 5 and 6. Its separate repository contains the paper, examples, tests and four supporting Lean identities.

[The first reversal of exact Frobenius levels](https://github.com/LucBefpon/lattice-counting/releases/tag/reversals-v1) develops a draft preserved in checkpoint 10. The public edition includes the Lean proof of the first reversal index 14, the written arguments for additional results, and three computational checks.
