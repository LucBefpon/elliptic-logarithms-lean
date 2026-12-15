# Guide to the checked declarations

Begin with the independent statements in the first table. Each proof link below gives the defining module and line reported by Lean. The labels summarize the role of that declaration. Inspect the formal type for its exact hypotheses. The index is a reading aid, separate from kernel checking.

In the source distribution the proof files are under `Review/formal`, the imported lattice and elementary routines under `Review/port/DLog`, and the four selected digit-tree sources under `MathProofs`. The Mathlib link is pinned to its public Git revision.

For the performance claim, check the order of quantifiers, the independent run predicate and the two terminal proofs first. Then follow the program and space arguments back through the composition. The last two mathematical chapters are supplementary. The alternative counts calls under an oracle contract. Neither main solution depends on it.

## Results and proof strategy

| Role | Lean name | Source |
| --- | --- | --- |
| The first problem in ordinary Mathlib terms | `EllipticLogarithm.statement` | [ProblemStatement.lean line 85](../formal/ProblemStatement.lean#L85) |
| The elliptic machine without any computational premise | `EllipticLogarithm.solution` | [ProblemProof.lean line 78](../formal/ProblemProof.lean#L78) |
| The independent problem for sharp boxes | `SharpQuadraticSum.statement` | [SharpStatement.lean line 36](../formal/SharpStatement.lean#L36) |
| The sharp box machine for positive lengths | `SharpQuadraticSum.solution` | [SharpProof.lean line 41](../formal/SharpProof.lean#L41) |
| Both phase conventions, arbitrary sides and a common dyadic grid | `SharpQuadraticSum.Dyadic.statement` | [SharpDyadic.lean line 40](../formal/SharpDyadic.lean#L40) |
| The strengthened result including bit costs | `SharpQuadraticSum.Dyadic.solution` | [SharpDyadicProof.lean line 39](../formal/SharpDyadicProof.lean#L39) |

## Arithmetic and a common annihilator

| Role | Lean name | Source |
| --- | --- | --- |
| Frobenius and the trace before reconstruction | `ECDLP.GroupReduction.Trace.preliminary` | [GroupFrobenius.lean line 87](../formal/GroupFrobenius.lean#L87) |
| Assembling the trace information | `ECDLP.GroupReduction.Trace.annihilator` | [GroupTraceCRT.lean line 101](../formal/GroupTraceCRT.lean#L101) |
| Correctness of the residue search | `ECDLP.GroupReduction.Trace.schoof_correct` | [GroupSchoof.lean line 84](../formal/GroupSchoof.lean#L84) |
| Dense arithmetic version | `ECDLP.GroupReduction.Trace.Dense.schoof_correct` | [GroupDenseSchoof.lean line 57](../formal/GroupDenseSchoof.lean#L57) |
| Bounded program for this stage | `ECDLP.RAM.Problem.annihilator` | [GroupRAMSchoof.lean line 61](../formal/GroupRAMSchoof.lean#L61) |

## From group logarithms to digit boxes

| Role | Lean name | Source |
| --- | --- | --- |
| Peeling small factors by a scan | `ECDLP.GroupReduction.streamSolve_correct` | [GroupStreaming.lean line 117](../formal/GroupStreaming.lean#L117) |
| Prime power digits | `ECDLP.GroupReduction.primePower_correct` | [GroupDigits.lean line 144](../formal/GroupDigits.lean#L144) |
| The characteristic digit over the short model | `ECDLP.GroupReduction.Miller.digit_spec` | [GroupMillerPoint.lean line 101](../formal/GroupMillerPoint.lean#L101) |
| Existence of a collision-free radix within the search range | `ECDLP.GroupReduction.Signed.exists_safe` | [GroupSignedRadix.lean line 131](../formal/GroupSignedRadix.lean#L131) |
| The cross collision test and half points | `ECDLP.GroupReduction.Signed.mixedSearch_certifies_halves` | [GroupSignedCollision.lean line 144](../formal/GroupSignedCollision.lean#L144) |
| Why cancellation on long prefixes does not affect the answer | `ECDLP.GroupReduction.cappedSearch_correct` | [GroupPrefix.lean line 86](../formal/GroupPrefix.lean#L86) |
| The guarded solver with a marker premise | `ECDLP.GroupReduction.Signed.Guarded.solve_contract` | [GroupGuarded.lean line 110](../formal/GroupGuarded.lean#L110) |
| What exact arithmetic the reduction needs | `ECDLP.GroupReduction.RadixBox.ExactBoxes` | [GroupTateBackend.lean line 59](../formal/GroupTateBackend.lean#L59) |
| Group reduction assuming box agreement | `ECDLP.GroupReduction.RadixBox.box_contract` | [GroupTateBackend.lean line 83](../formal/GroupTateBackend.lean#L83) |
| Uniformity and cost interface for the box answers | `ECDLP.RAM.BoxPlan` | [GroupRAMBoxes.lean line 17](../formal/GroupRAMBoxes.lean#L17) |

## Homogeneous coordinates on the finite curve

| Role | Lean name | Source |
| --- | --- | --- |
| The addition law used for propagating homogeneous values | `ECDLP.Tate.Secants.cube` | [TateCube.lean line 107](../formal/TateCube.lean#L107) |
| One-dimensional ladder calculation | `ECDLP.Tate.Cubic.Sequence.correct` | [TateLadder.lean line 160](../formal/TateLadder.lean#L160) |
| Evaluation with the signed seeds | `ECDLP.Tate.Lattice.Recipe.correct` | [TateEvaluate.lean line 50](../formal/TateEvaluate.lean#L50) |

## A sparse marker for the entire box

| Role | Lean name | Source |
| --- | --- | --- |
| The induction identity away from a hit | `ECDLP.Marker.Walk.cleared` | [MarkerTree.lean line 53](../formal/MarkerTree.lean#L53) |
| The second induction identity at a hit | `ECDLP.Marker.Hit.cleared` | [MarkerTree.lean line 62](../formal/MarkerTree.lean#L62) |
| Nonvanishing of the multiplier at a hit | `ECDLP.Marker.Hit.live` | [MarkerTree.lean line 73](../formal/MarkerTree.lean#L73) |
| Product count, width and exponent control | `ECDLP.Marker.compile` | [MarkerGates.lean line 166](../formal/MarkerGates.lean#L166) |
| Uniform generation of the addition tree | `ECDLP.RAM.MarkerProgram.treeE` | [RAMRadix.lean line 56](../formal/RAMRadix.lean#L56) |
| Support of the homogeneous marker test | `ECDLP.Tate.Curve.test_support` | [TateMarker.lean line 87](../formal/TateMarker.lean#L87) |
| Group interpretation for the shifted order query | `ECDLP.GroupReduction.RadixBox.order_support` | [GroupTateSupport.lean line 46](../formal/GroupTateSupport.lean#L46) |
| Group interpretation for the logarithm query | `ECDLP.GroupReduction.RadixBox.log_support` | [GroupTateSupport.lean line 68](../formal/GroupTateSupport.lean#L68) |
| Bit size of the folded indices | `ECDLP.GroupReduction.RadixBox.budget_bits` | [GroupConvolutionBounds.lean line 61](../formal/GroupConvolutionBounds.lean#L61) |

Other source files cited here include [ThetaRadix.lean](../../MathProofs/ThetaRadix.lean), [Marker.lean](../formal/Marker.lean), [GroupConvolution.lean](../formal/GroupConvolution.lean), [GroupTateSize.lean](../formal/GroupTateSize.lean), [GroupTateInput.lean](../formal/GroupTateInput.lean), [RAMTreeSize.lean](../formal/RAMTreeSize.lean).

## Finite theta identities over a nilpotent ring

| Role | Lean name | Source |
| --- | --- | --- |
| Regularized theta coefficients as finite sums | `ECDLP.Tate.Trunc.regular_boxes` | [TateBoxes.lean line 92](../formal/TateBoxes.lean#L92) |

## A low-degree path and scalar coefficient access

| Role | Lean name | Source |
| --- | --- | --- |
| Compatibility of the path with the regularized formulas | `ECDLP.Tate.Path.Stage.alignment` | [TateLift.lean line 49](../formal/TateLift.lean#L49) |
| The cost of scalar coefficient access | `ECDLP.Tate.Schedule.Branch.bounds` | [TateAccess.lean line 74](../formal/TateAccess.lean#L74) |
| Discharges the group agreement interface under numerical accuracy | `ECDLP.Tate.Uniform.exactBoxes` | [TateRAMBoxes.lean line 45](../formal/TateRAMBoxes.lean#L45) |
| Discharges the program interface under a numerical program | `ECDLP.Tate.Uniform.boxPlan` | [TateRAMBoxes.lean line 30](../formal/TateRAMBoxes.lean#L30) |

Other source files cited here include [TateSchedule.lean](../formal/TateSchedule.lean), [TateMarker.lean](../formal/TateMarker.lean), [TateBoxes.lean](../formal/TateBoxes.lean), [TateAux.lean](../formal/TateAux.lean).

## A single integral lift for a box

| Role | Lean name | Source |
| --- | --- | --- |
| One lift across a family of specializations | `ECDLP.Clear.joint` | [ClearPublic.lean line 63](../formal/ClearPublic.lean#L63) |
| Stronger quantifier order for all models | `ECDLP.Clear.universal` | [ClearUniform.lean line 17](../formal/ClearUniform.lean#L17) |

Other source files cited here include [ClearBudget.lean](../formal/ClearBudget.lean), [ClearArithmetic.lean](../formal/ClearArithmetic.lean), [ClearRecursion.lean](../formal/ClearRecursion.lean), [ClearPool.lean](../formal/ClearPool.lean), [ClearStream.lean](../formal/ClearStream.lean), [LiftCollect.lean](../formal/LiftCollect.lean), [LiftOrdinate.lean](../formal/LiftOrdinate.lean), [LiftMeasure.lean](../formal/LiftMeasure.lean), [LiftSize.lean](../formal/LiftSize.lean).

## Recovering the box value by short scans

| Role | Lean name | Source |
| --- | --- | --- |
| Signed interpolation between auxiliary and integral values | `ECDLP.Clear.transfer_eq` | [LiftTransfer.lean line 85](../formal/LiftTransfer.lean#L85) |
| Supply of small auxiliary primes | `ECDLP.SignedCRT.room` | [PrimeSupply.lean line 111](../formal/PrimeSupply.lean#L111) |
| Rounded correction for signed reconstruction | `ECDLP.SignedCRT.recover` | [CRTRound.lean line 73](../formal/CRTRound.lean#L73) |
| Reconstruction applied to lifted integer coefficients | `ECDLP.Clear.Entry.evaluate_eq` | [LiftCRT.lean line 79](../formal/LiftCRT.lean#L79) |

Other source files cited here include [LiftBranch.lean](../formal/LiftBranch.lean), [LiftChart.lean](../formal/LiftChart.lean), [LiftBasis.lean](../formal/LiftBasis.lean), [SignedCRT.lean](../formal/SignedCRT.lean), [LiftPlan.lean](../formal/LiftPlan.lean), [LiftRadix.lean](../formal/LiftRadix.lean), [LaurentPolynomial.lean](../formal/LaurentPolynomial.lean), [LaurentRadix.lean](../formal/LaurentRadix.lean).

## From a jet coefficient to one quadratic histogram

| Role | Lean name | Source |
| --- | --- | --- |
| Interpolation after the common exponent shift | `ECDLP.Deform.coefficient_eq` | [SingleLabel.lean line 97](../formal/SingleLabel.lean#L97) |
| Assembly of the diagram with one label | `ECDLP.Laurent.Job.output_spec` | [LaurentAssembly.lean line 85](../formal/LaurentAssembly.lean#L85) |

Other source files cited here include [TateLaurentAccess.lean](../formal/TateLaurentAccess.lean), [LaurentWord.lean](../formal/LaurentWord.lean), [LaurentLimit.lean](../formal/LaurentLimit.lean), [ShiftedProduct.lean](../formal/ShiftedProduct.lean), [LaurentPolynomial.lean](../formal/LaurentPolynomial.lean), [LaurentFrequency.lean](../formal/LaurentFrequency.lean), [Histogram.lean](../formal/Histogram.lean), [Polar.lean](../formal/Polar.lean), [PolarWord.lean](../formal/PolarWord.lean), [PolarPhase.lean](../formal/PolarPhase.lean), [FourierBox.lean](../formal/FourierBox.lean).

## Replacing the sharp cutoff by Gaussians

| Role | Lean name | Source |
| --- | --- | --- |
| Signed refinement in one variable | `ECDLP.Poisson.mixture` | [GridAtoms.lean line 62](../formal/GridAtoms.lean#L62) |
| Sharp cutoff error bound for a whole box | `ECDLP.Quadratic.sharp_box` | [QuadraticMixture.lean line 80](../formal/QuadraticMixture.lean#L80) |

Other source files cited here include [GridMass.lean](../formal/GridMass.lean), [GridTail.lean](../formal/GridTail.lean), [GridPrecision.lean](../formal/GridPrecision.lean), [GridTensor.lean](../formal/GridTensor.lean), [RAMAtomSweep.lean](../formal/RAMAtomSweep.lean), [RAMBoundary.lean](../formal/RAMBoundary.lean), [RAMWeights.lean](../formal/RAMWeights.lean).

## Reduction of rational Gaussian sums

| Role | Lean name | Source |
| --- | --- | --- |
| Port of Zhang's exact reduction | `DLog.ReductionSpec.reduce_correct` | [KannanCost.lean line 138](../port/DLog/KannanCost.lean#L138) |
| Imported bound on search nodes | `DLog.ReductionSpec.cost_le` | [KannanCost.lean line 141](../port/DLog/KannanCost.lean#L141) |
| First-order bounded implementation of that output | `ECDLP.RAM.QMatE.reduce` | [GaussRAMKernel.lean line 96](../formal/GaussRAMKernel.lean#L96) |
| Geometric certificate for the selected frame | `ECDLP.Gauss.Quotient.Ambient.good` | [GaussInitial.lean line 129](../formal/GaussInitial.lean#L129) |
| Selection of a transformation word | `ECDLP.Gauss.Frame.select_spec` | [GaussSelected.lean line 33](../formal/GaussSelected.lean#L33) |
| Transformed packet identity and decay | `ECDLP.Gauss.Packet.selected` | [GaussSelected.lean line 71](../formal/GaussSelected.lean#L71) |
| Bound on the complex scalar multiplier | `ECDLP.Gauss.Packet.amplification` | [PacketDet.lean line 131](../formal/PacketDet.lean#L131) |
| Absolute error of cube truncation | `ECDLP.Gauss.Packet.cut_error` | [PacketTail.lean line 131](../formal/PacketTail.lean#L131) |

## Certified evaluation of a quadratic box sum

| Role | Lean name | Source |
| --- | --- | --- |
| The numerical error needed for the histogram | `ECDLP.Numerics.sharp_error` | [NumericalSharp.lean line 48](../formal/NumericalSharp.lean#L48) |
| Absolute complex error at the requested precision | `ECDLP.BoxSum.verified` | [BoxApprox.lean line 41](../formal/BoxApprox.lean#L41) |
| Program for the standalone request | `ECDLP.BoxSum.Request.compute` | [BoxExecution.lean line 32](../formal/BoxExecution.lean#L32) |
| Finite transition table and complete cost for the standalone problem | `ECDLP.BoxSum.quadratic_boxes` | [BoxMachine.lean line 21](../formal/BoxMachine.lean#L21) |
| Converting the unhalved form before reducing entries | `SharpQuadraticSum.Dyadic.adjusted` | [SharpDyadicValue.lean line 17](../formal/SharpDyadicValue.lean#L17) |
| Polynomial bound on the exponent of the output denominator | `SharpQuadraticSum.Dyadic.Query.grid_bound` | [SharpDyadicProgram.lean line 62](../formal/SharpDyadicProgram.lean#L62) |
| Testing for an empty axis and forming the matrix | `SharpQuadraticSum.Dyadic.Query.compute` | [SharpDyadicProgram.lean line 84](../formal/SharpDyadicProgram.lean#L84) |

Other source files cited here include [RootProduct.lean](../formal/RootProduct.lean), [RootApprox.lean](../formal/RootApprox.lean), [Elementary.lean](../port/DLog/Elementary.lean), [NumericalGuard.lean](../formal/NumericalGuard.lean), [RationalWeights.lean](../formal/RationalWeights.lean), [RationalTerm.lean](../formal/RationalTerm.lean), [DyadicStream.lean](../formal/DyadicStream.lean), [NumericalCube.lean](../formal/NumericalCube.lean), [NumericalTile.lean](../formal/NumericalTile.lean), [BoxPhase.lean](../formal/BoxPhase.lean), [BoxProgram.lean](../formal/BoxProgram.lean), [BoxRequest.lean](../formal/BoxRequest.lean), [BoxScale.lean](../formal/BoxScale.lean), [SharpDyadic.lean](../formal/SharpDyadic.lean), [SharpDyadicProof.lean](../formal/SharpDyadicProof.lean).

## The binary input and output

| Role | Lean name | Source |
| --- | --- | --- |
| Literal fixed-width record definition | `EllipticLogarithm.input` | [ProblemStatement.lean line 47](../formal/ProblemStatement.lean#L47) |
| Meaning of the two output numbers | `EllipticLogarithm.answer` | [ProblemStatement.lean line 77](../formal/ProblemStatement.lean#L77) |
| Exact length | `EllipticLogarithm.input_length` | [EncodingLength.lean line 92](../formal/EncodingLength.lean#L92) |
| Bounds in terms of the field cardinality | `EllipticLogarithm.size_bounds` | [EncodingLength.lean line 100](../formal/EncodingLength.lean#L100) |
| Point order, subgroup and least representative | `EllipticLogarithm.group_meaning` | [ProblemSanity.lean line 74](../formal/ProblemSanity.lean#L74) |
| Two answers must coincide | `EllipticLogarithm.answer_unique` | [ProblemSanity.lean line 92](../formal/ProblemSanity.lean#L92) |
| Unique recovery of the full mathematical request and any following bits | `EllipticLogarithm.Reader.input_prefix` | [ReaderRecord.lean line 79](../formal/ReaderRecord.lean#L79) |
| Unique recovery of two numbers and any following bits | `EllipticLogarithm.Reader.reply_prefix` | [ReaderTree.lean line 74](../formal/ReaderTree.lean#L74) |
| Unbounded supply of characteristics congruent to five modulo eight | `CompactFamily.primes` | [CompactPrimes.lean line 43](../formal/CompactPrimes.lean#L43) |
| Irreducible binomials in every power-of-two degree | `CompactFamily.binomial` | [CompactBinomial.lean line 85](../formal/CompactBinomial.lean#L85) |
| Sparse requests on a smooth curve with both points at infinity | `CompactFamily.valid` | [CompactRecord.lean line 54](../formal/CompactRecord.lean#L54) |
| Bit count on the sparse family | `CompactFamily.exact_length` | [CompactSize.lean line 36](../formal/CompactSize.lean#L36) |
| Quadratic gap between compact length and field bits on valid requests | `CompactFamily.sharp` | [CompactFamily.lean line 17](../formal/CompactFamily.lean#L17) |
| Failure of every uniformly smaller power in the length conversion | `CompactFamily.no_smaller_power` | [CompactFamily.lean line 42](../formal/CompactFamily.lean#L42) |
| Canonical compact records cover the polynomial models | `ECDLP.Wire.coverage` | [GroupWireComplete.lean line 105](../formal/GroupWireComplete.lean#L105) |
| Image of the canonical compact query | `ECDLP.Wire.language` | [GroupWireQuery.lean line 63](../formal/GroupWireQuery.lean#L63) |
| Compact input theorem using field bits | `ECDLP.Conclusion.ecdlp_lists` | [GroupWire.lean line 30](../formal/GroupWire.lean#L30) |
| The compact and header variants | `ECDLP.Conclusion.by_length` | [PostElliptic.lean line 65](../formal/PostElliptic.lean#L65) |
| Reading the padded input | `ECDLP.Fixed.decode` | [GroupFixedDecode.lean line 55](../formal/GroupFixedDecode.lean#L55) |
| The fixed-width transition table theorem | `ECDLP.Fixed.ecdlp_fixed` | [GroupFixedMachine.lean line 21](../formal/GroupFixedMachine.lean#L21) |
| The two compact examples | `ECDLP.Literal.literal` | [LiteralExamples.lean line 220](../formal/LiteralExamples.lean#L220) |
| One machine on seven fixed-width words with time and space bounds | `EllipticLogarithm.FixedLiteral.literal` | [FixedLiteral.lean line 23](../formal/FixedLiteral.lean#L23) |
| The seven ordinary partial evaluator equalities | `EllipticLogarithm.FixedLiteral.literal_eval` | [FixedLiteral.lean line 51](../formal/FixedLiteral.lean#L51) |

Other source files cited here include [GroupWireCode.lean](../formal/GroupWireCode.lean), [GroupWirePolynomial.lean](../formal/GroupWirePolynomial.lean).

## From bounded arithmetic to one transition table

| Role | Lean name | Source |
| --- | --- | --- |
| Condition on dimension in the common resource schedule | `ECDLP.Gauss.Growth.SmallDim` | [GaussGrowth.lean line 80](../formal/GaussGrowth.lean#L80) |
| The subexponential growth estimate | `ECDLP.Parameters.rate` | [Parameters.lean line 120](../formal/Parameters.lean#L120) |
| First-order program witness and two costs | `ECDLP.RAM.Build` | [RAMMachine.lean line 159](../formal/RAMMachine.lean#L159) |
| Uniformity, state size and recomputation in a loop | `ECDLP.RAM.Build.fold` | [RAMFold.lean line 66](../formal/RAMFold.lean#L66) |
| Eliminating the lattice implementation premise | `ECDLP.RAM.reductionE` | [GaussRAMReduction.lean line 78](../formal/GaussRAMReduction.lean#L78) |
| Composing the elliptic calculation | `ECDLP.RAM.Problem.computed` | [GroupRAMComplete.lean line 35](../formal/GroupRAMComplete.lean#L35) |
| Closed first-order program existence | `ECDLP.Verified.uniform` | [Uniform.lean line 23](../formal/Uniform.lean#L23) |
| Arithmetic sweeps and space on the bit stacks | `ECDLP.GroupReduction.BitMachine.arithmetic` | [GroupBitRAM.lean line 78](../formal/GroupBitRAM.lean#L78) |
| Compiling to a single-tape machine | `ECDLP.Post.compile` | [PostBuild.lean line 27](../formal/PostBuild.lean#L27) |
| A genuine run, its stopping time and the absolute head position | `ECDLP.Post.Ordinal.trajectory` | [PostOrdinalTrace.lean line 39](../formal/PostOrdinalTrace.lean#L39) |
| Independent finite array description of that run | `ECDLP.Post.Ordinal.on_array` | [PostOrdinalTape.lean line 143](../formal/PostOrdinalTape.lean#L143) |
| Mathlib's finite-control transition type | `Turing.TM0.Machine` | [PostTuringMachine.lean line 133](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/TuringMachine/PostTuringMachine.lean#L133) |
| Successful steps, storage region, halt and entire final tape | `EllipticLogarithm.run` | [ProblemStatement.lean line 59](../formal/ProblemStatement.lean#L59) |
| Uniqueness of time and output | `EllipticLogarithm.run_unique` | [ProblemSanity.lean line 67](../formal/ProblemSanity.lean#L67) |

Other source files cited here include [RAMBuild.lean](../formal/RAMBuild.lean), [BoxExecution.lean](../formal/BoxExecution.lean), [BoxMachine.lean](../formal/BoxMachine.lean), [BitCorrect.lean](../formal/BitCorrect.lean), [BitFinite.lean](../formal/BitFinite.lean), [BitOrientation.lean](../formal/BitOrientation.lean), [PostSupport.lean](../formal/PostSupport.lean), [PostClock.lean](../formal/PostClock.lean), [PostBits.lean](../formal/PostBits.lean), [EndToEnd.lean](../formal/EndToEnd.lean), [PostOrdinal.lean](../formal/PostOrdinal.lean), [GroupWire.lean](../formal/GroupWire.lean), [PublicClock.lean](../formal/PublicClock.lean).

## A limitation of fixed masks for duplicating variables

| Role | Lean name | Source |
| --- | --- | --- |
| Rank obstruction for fixed masks | `ECDLP.Mask.obstruction` | [MaskObstruction.lean line 107](../formal/MaskObstruction.lean#L107) |
| Restriction to symmetric forms | `ECDLP.Mask.symmetric_obstruction` | [MaskConclusion.lean line 20](../formal/MaskConclusion.lean#L20) |

## An alternative finite reduction to bilinear phases

| Role | Lean name | Source |
| --- | --- | --- |
| Exact scope and accuracy of a numerical query | `Correlation.Polar.DyadicOracle` | [CorrPolarDyadic.lean line 36](../formal/CorrPolarDyadic.lean#L36) |
| Conditional numerical implication | `Correlation.Reduction.finite_reduction` | [CorrTheorem.lean line 27](../formal/CorrTheorem.lean#L27) |
| Decision-tree cost model | `Correlation.Reduction.Access` | [CorrAccess.lean line 17](../formal/CorrAccess.lean#L17) |
| Polynomial base to a linear exponent in the dimension | `Correlation.Reduction.query_bound` | [CorrCount.lean line 82](../formal/CorrCount.lean#L82) |
| Inhabited numerical contract with no cost claim | `Correlation.Reduction.oracle_exists` | [CorrExistence.lean line 38](../formal/CorrExistence.lean#L38) |
| Why early reduction modulo one fails | `Correlation.Polar.early_reduction_counterexample` | [CorrPolarSharp.lean line 60](../formal/CorrPolarSharp.lean#L60) |

Other source files cited here include [CorrAccessEstimate.lean](../formal/CorrAccessEstimate.lean).

## Formal verification and reproducibility

Other source files cited here include [ProblemStatement.lean](../formal/ProblemStatement.lean), [ProblemProof.lean](../formal/ProblemProof.lean), [SharpStatement.lean](../formal/SharpStatement.lean), [SharpProof.lean](../formal/SharpProof.lean), [SharpDyadic.lean](../formal/SharpDyadic.lean), [SharpDyadicProof.lean](../formal/SharpDyadicProof.lean), [ProblemSanity.lean](../formal/ProblemSanity.lean).
