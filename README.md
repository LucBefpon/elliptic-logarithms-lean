# Deterministic elliptic curve logarithms over finite fields in polynomial space

[Read the preprint](paper/manuscript.pdf) · [Lean statement](Review/formal/ProblemStatement.lean) · [Proof](Review/formal/ProblemProof.lean) · [Research checkpoints](#research-checkpoints)

**Preprint for independent review, 15 December 2026.** This AI-assisted project gives a formal proof of a deterministic classical algorithm for elliptic curve logarithms over arbitrary finite fields in a polynomial basis. For two points on a smooth Weierstrass curve, the machine returns the order of the base point and the least nonnegative logarithm, or reports nonmembership.

With $b$ the bit length of the field cardinality, the bound is $2^{O(\sqrt{b\log b})}$ steps and polynomial space. The [formal specification](Review/formal/ProblemStatement.lean#L75-L95) quantifies one single-tape machine and one pair of resource constants before all valid inputs. It also bounds the cost in terms of the encoded input length. These asymptotic bounds do not establish practical performance at any particular field size.

## Development and concurrent work

The two [archived drafts](#research-checkpoints) record the progression from a proposed bound to a formally checked result. Our local verification log records the completed checks for the second draft at 14:52 UTC on 15 December 2026. We became aware of the concurrent elliptic curve preprint later that day and revised the manuscript to discuss it. The earlier drafts are preserved unchanged.

Kaiyi Zhang's [elliptic curve preprint](https://github.com/kzoacn/math/tree/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026) and [Chinese companion](https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/supplement/paper/intro.tex#L35-L48) state overlapping results. The companion gives the same joint asymptotic time and space bounds. The methods share substantial mathematical ideas. We make no priority claim for these bounds or the broad strategy.

Our contribution is an end-to-end Lean derivation down to machine transitions and alternative arguments for several mathematical steps. See the [comparison](Review/manuscript/related.typ) and [Zhang's description of the scope of his Lean checks](https://github.com/kzoacn/math/tree/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/ec-dlog). This work builds on Zhang's earlier multiplicative discrete logarithm work and incorporates a [port of selected Lean routines](Review/port/README.md) under the [original MIT license](Review/port/LICENSE).

OpenAI Codex and specialized subagents contributed to the mathematics, software, formalization, literature review and writing. The manuscript details their roles. Independent human mathematical review is welcome.

## Verification

The two principal proof endpoints are [EllipticLogarithm.solution](Review/formal/ProblemProof.lean) and [SharpQuadraticSum.solution](Review/formal/SharpProof.lean). The latter addresses [incomplete rational quadratic sums](Review/formal/SharpStatement.lean).

The [recorded checker results](verification/external-3.log) apply to the earlier integrated build in checkpoint 2. Both main statement and solution files in this distribution match the files from that run byte for byte. The distribution here is a smaller selection with additional supporting results. The earlier logs do not certify every file in this selection. See the [verification chapter](Review/manuscript/repro.typ) for the scope of the results.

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

These two ZIP files preserve the exact bytes of earlier drafts. Their internal dates are local records. A hash can tie a file to a dated public post. It does not establish authorship, correctness or priority of discovery. For the current attribution and verification scope, use the revised preprint above.

| Archive | Contents | SHA-256 |
|---|---|---|
| [Checkpoint 1](checkpoints/checkpoint-1.zip) | Proposed bound in the marked prime-field setting and notes on an extension | `3cf73b676471f11b54261d2b6fbd138d8500da5e66e0c33777b52d0542abaaf3` |
| [Checkpoint 2](checkpoints/checkpoint-2.zip) | Earlier 106-page manuscript, key Lean files and verification record | `114ebdabfa567e49a8509a0c0ac0e6f47729b4827fdcab1d33b224b33269b993` |

Verify the original ZIP files directly with `shasum -a 256 -c checkpoints/SHA256SUMS`. They also contain digests of separate supporting archives retained privately. Those archives are unnecessary for checking these two hashes.
