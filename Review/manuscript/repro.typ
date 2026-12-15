#import "common.typ": *
#import "validation.typ": validation

#pagebreak(weak: true)
= Formal verification and reproducibility <verification>

== The statements to inspect <ver-statements>

The two main results and the dyadic corollary have independent formulations in Lean #prior("LeanToolchain") using Mathlib #prior("Mathlib"). These are suitable starting points for an audit. They need no local proof infrastructure. They use Mathlib's polynomial quotient, elliptic curve group, integer intervals, complex exponential, real logarithm, square root and single-tape transition semantics.

#block[
  #set text(size: 9.7pt)
  #set par(justify: false)
  #table(columns: (1.76fr,1fr,1fr), inset: (x: 3pt,y: 4pt), stroke: none,
    table.hline(stroke: 0.5pt + rgb("#668299")),
    table.header([*Solution theorem*],[*Statement file*],[*Solution file*]),
    table.hline(stroke: 0.25pt + rgb("#9eaebc")),
    [#raw("EllipticLogarithm.solution")], [#raw("ProblemStatement")], [#raw("ProblemProof")],
    [#raw("SharpQuadraticSum.solution")], [#raw("SharpStatement")], [#raw("SharpProof")],
    [#raw("SharpQuadraticSum.Dyadic.solution")], [#raw("SharpDyadic")], [#raw("SharpDyadicProof")],
    table.hline(stroke: 0.5pt + rgb("#668299")))
]

In each row the theorem has the type given by the closed proposition of the same namespace with final component “statement”. For example, the first is #raw("EllipticLogarithm.statement"). The second file of statements reuses the record and run conventions from the first. The third uses both preceding files. The new proof of the dyadic corollary charges for doubling the input matrix when needed. The output tape still uses rationals in lowest terms.

For the elliptic result, inspect the order of the quantifiers. A pair of natural numbers fixes the sizes of the alphabet and states. A single transition function on those finite sets and two natural resource constants are chosen *before* the prime, polynomial, curve and points. Only a marked bit word is on the initial tape. The proof that the mathematical input satisfies the hypotheses is never supplied on a second tape. In particular, classical existence arguments inside a correctness proof cannot act as advice to the machine on individual inputs.

The predicate #raw("EllipticLogarithm.run") in @mach-end requires an actual trajectory. The machine is deterministic. The specified time is the length of the sequence of successful transitions before the missing transition, and the final tape is specified in full. Every head position and all nonblank cells lie in a single fixed interval throughout the run. The proof also requires membership of the exact marked output in the usual partial evaluator. Uniqueness of the halting time and output follows independently in #raw("ProblemSanity"). Theorems #raw("EllipticLogarithm.Reader.input_prefix") and #raw("EllipticLogarithm.Reader.reply_prefix") check prefix cancellation directly from the statement. In particular the request determines the prime and defining polynomial as well as the curve and both points, even across different field presentations. The interval need not be minimal. A fixed number of bits per cell suffices, since the tape alphabet is fixed.

The statement of a theorem and the cost of checking its proof reflect different things. The bounds are on a mathematical Turing machine. The formalization neither lists its enormous transition table in expanded form nor supplies practically useful values for all absolute constants. The small examples of @wire-width verify specific records by group calculations and specialization of the theorem. They do not time that table. The theorem says nothing about the size at which this approach would become competitive.

== What the checks cover <ver-coverage>

The complete calculation for each main result, including the numerical algorithm, uniform loops, bit operations, time and workspace, is in its proof. A common source of misunderstanding is that some intermediate theorems have a box or a reduction premise. For instance, #raw("ECDLP.RAM.Problem.computed") takes a lattice computation as an argument. The bounded implementation #raw("ECDLP.RAM.reductionE") supplies it in #raw("ECDLP.Verified.uniform") and separately for the sharp-sum result. There is no lattice or analytic oracle in any of the three final statements.

The proofs of the fixed mask obstruction and the finite alternative have a different scope. For @corr, the checked results include the numerical implication and the depth of a decision tree whose calls respect the bilinear specification. The complexity of its local rational computations, its workspace and the application of the published bilinear estimate are mathematical arguments in the text. The unconditional implementations in @num use the direct construction. Historical claims, comparisons with the literature, the illustration concerning embedding degrees and the equivalences of alternate informal derivations have no blanket formal certification. A proof of a theorem in Lean is also distinct from verification of each intermediate formula in a prose proof.

#include "worked.typ"

== Replaying the computation <ver-replay>

The accompanying source package gives exact commands, SHA-256 manifests, the statement files and a guide from chapters to the defining Lean declarations. It includes the selected mathematical sources. It excludes precompiled local proof objects. The verification uses the official Lean 4.36.0 toolchain and Mathlib revision #raw("fc4f59e577fe…") with the dependencies in its pinned manifest. The public sources are checked against their Git blobs. The following commands, run at the package root with a new pair of directory labels, illustrate the source route.

#block(fill: rgb("#f1f4f6"), inset: (x: 7pt,y: 6pt), width: 100%)[
  #set text(size: 9.3pt)
  #raw(block: true, "python3 -I -B Review/checks/sources.py\npython3 -I -B Review/checks/public.py deps\npython3 -I -B Review/checks/fresh.py --tag proof --public-tag deps\npython3 -I -B Review/checks/external.py proof\npython3 -I -B Review/checks/map.py proof")
]

The first command only needs the pinned public repositories. It also accepts a local source tree as a seed. The second compiles the ordered public closure into an empty object directory using the standard toolchain. The third compiles every listed local module into another empty directory with warnings treated as errors. It inspects the axioms of local declarations, checks the imported module list, traverses dependencies of selected theorems including opaque bodies and invokes #raw("leanchecker") with the fresh option to replay the transitive environment starting from empty. The proof record distinguishes this replay from verifying the smaller transitive closure of a list of named results.

The fourth command uses #raw("leanexport") to export the three statements first and then the proof terms and selected supplementary theorems. It recompiles just the three specification files in isolation and requires their entire exported text to match the corresponding initial segment of the proof export byte for byte. It checks that each solution's declared type is the corresponding statement constant without arguments. This project-specific comparison addresses a concern also treated by Comparator #prior("Comparator"). It does not rely on a claim of running that tool. The comparison guards against a change of proposition between the two builds. A human reader must still judge whether the definitions specify the mathematical problem intended.

The export passes through Nanoda #prior("Nanoda"), Lean4Lean #prior("Lean4Lean") and two further kernel invocations reading the exported terms. The last pair are both Lean tools. The independent checkers count inductive blocks differently, so the recorded totals account separately for type constructors, term constructors, recursors and the quotient primitives. The readout of the full selected dependency traversal must match the export counts. The only permitted logical axioms are propositional extensionality, classical choice and quotient soundness. Opaque constants in that traversal must have bodies. The audit rejects dependencies on admitted proofs, unchecked axioms and unsafe or partial definitions. As with any such check we rely on the stated foundations and the actual behavior of the software and hardware. No check of this kind proves the consistency of Lean.

#if validation.ready {validation.record} else {
  [#emph[Reproduction record pending completion of the separate source rebuild.]]
}

== Provenance and use of artificial intelligence <ver-credit>

#set par(leading: 0.55em)

This work originated in unpublished research on NP-hardness initiated and directed by the maintainer of the accompanying repository. Recognizing the potential significance of an unexpected result concerning elliptic-curve discrete logarithms, the maintainer commissioned a separate investigation into its verification and further development, while the original research continued independently. The proposed time and space scale, the regularized marker, its cleared tree, the finite normalization, the deformation to theta products, the use of a short isotropic frame and the idea of a chain of phase correlations all occur in that research. The standalone proof retains the digit-tree combinatorics from four of its Lean files. A selection record identifies the exact source ranges. Individual authorship and dates of priority within that private work have not been inferred from the files.

Important changes include the reduction for arbitrary curves and points without a supplied order, the use of prefixes with at most one required survivor, a homogeneous construction for the lifted identities, recovery with one shifted label and a direct implementation of the Gaussian transformation by scalar moves. These choices change several intermediate objects. The new proof establishes the running time of the algorithm defined here. It does not put a subexponential bound on an earlier reference program that explicitly summed all candidate values. The independent comparison with the original prime-field promise is included in the larger private review record.

The exact lattice reduction and elementary function code incorporate substantial portions of Kaiyi Zhang's public Lean development #prior("ZhangLean"), ported to the version used here under the accompanying MIT license. The use of Gaussian refinement in that work is also an essential mathematical antecedent. We identify the imported reduction guarantees separately from the further implementation and space proofs.

The three core statement and solution pairs and the underlying proof sources were frozen for replay before the review team encountered the concurrent elliptic manuscripts in @prior-concurrent. This is a statement of how this verification was developed. It does not date the underlying ideas or establish priority. The literature discussion and subsequent additions reflect that discovery.

OpenAI Codex and specialized Codex subagents undertook the reconstruction, literature searches, attempted refutations, extension of the results, proof development, software port, tests, manuscript drafting and revisions. The reports by different agents are useful cross-checks but can share model and source biases. They are not independent human peer reviews. This is a research draft for independent mathematical and formal review. No implication about the authorship of the supplied research, and no endorsement by the cited authors, is intended.
