import Review.formal.ReviewRoot
import Lean.Elab.Command
import Lean.Util.FoldConsts

/-!
A separate, expression-based dependency walk for the principal endpoints.
Inspect types, opaque and theorem values, inductive blocks, constructors
and recursor equations, including generated recursors for nested types. This is diagnostic code outside the proof roots.
-/
open Lean Elab Command
set_option maxHeartbeats 12000000 in
run_cmd do
  let env ← getEnv
  let main := #[``EllipticLogarithm.solution]
  let sharp := #[``SharpQuadraticSum.solution]
  let further := #[``EllipticLogarithm.input_length,``EllipticLogarithm.size_bounds,
    ``EllipticLogarithm.run_unique,``EllipticLogarithm.group_meaning,``EllipticLogarithm.answer_unique,
    ``ECDLP.Conclusion.ecdlp,``ECDLP.Conclusion.ecdlp_table,``ECDLP.Conclusion.ecdlp_lists,
    ``ECDLP.Conclusion.query_unique,``ECDLP.Conclusion.header_unique,``ECDLP.Conclusion.reply_unique,
    ``ECDLP.Post.Binary.injective,``ECDLP.Post.Exact.unique,``ECDLP.Post.store_inj,
    ``ECDLP.RAM.Problem.compact_length,``ECDLP.RAM.Problem.header_length,
    ``ECDLP.Fixed.unique,``ECDLP.Post.Ordinal.word_injective,
    ``ECDLP.Fixed.ecdlp_fixed,``ECDLP.Conclusion.by_length,``ECDLP.Wire.coverage,
    ``ECDLP.Wire.language,``ECDLP.Wire.input_prefix,``ECDLP.Wire.output_prefix,
    ``ECDLP.PublicClock.rawSolved,``ECDLP.Literal.literal,
    ``ECDLP.BoxSum.quadratic_boxes,``ECDLP.BoxSum.Request.query_inj,
    ``ECDLP.BoxSum.response_inj,``ECDLP.Mask.real_obstruction,
    ``ECDLP.Mask.symmetric_real_obstruction,
    ``SharpQuadraticSum.Dyadic.solution,
    ``ECDLP.Clear.universal,
    ``Correlation.Reduction.finite_reduction,
    ``Correlation.Reduction.query_bound,
    ``Correlation.Reduction.oracle_exists,
    ``Correlation.Polar.early_reduction_counterexample,
    ``Correlation.Window.roundedCoefficient_size,
    ``EllipticLogarithm.FixedLiteral.literal,
    ``EllipticLogarithm.FixedLiteral.literal_eval,
    ``EllipticLogarithm.FixedLiteral.lengths,
    ``EllipticLogarithm.FixedLiteral.outside4,
    ``EllipticLogarithm.FixedLiteral.card4,
    ``EllipticLogarithm.FixedLiteral.signed5,
    ``EllipticLogarithm.FixedLiteral.compact_comparison,
    ``EllipticLogarithm.Reader.input_prefix,
    ``EllipticLogarithm.Reader.input_injective,
    ``EllipticLogarithm.Reader.reply_prefix,
    ``CompactFamily.sharp,
    ``CompactFamily.no_smaller_power]
  let mut seen : NameSet := {}
  let mut modules : NameSet := {}
  let mut axioms : NameSet := {}
  let mut proofs : Nat := 0
  let mut opaqueValues : Nat := 0
  for roots in #[main,sharp,further] do
    let mut queue := roots
    let mut off := 0
    while off < queue.size do
      let c := queue[off]!
      off := off+1
      if seen.contains c then continue
      seen := seen.insert c
      let some ci := env.find? c | throwError "Missing {c}"
      let some mi := env.getModuleIdxFor? c | throwError "Missing module for {c}"
      let mod := env.header.moduleNames[mi.toNat]!
      if mod.getRoot ∈ [`Review,`DLog,`MathProofs] then modules := modules.insert mod
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial {c} in {mod}"
      match ci with
      | .axiomInfo _ =>
        unless #[``propext,``Classical.choice,``Quot.sound].contains c do
          throwError "Unexpected axiom {c}"
        axioms := axioms.insert c
      | .thmInfo _ =>
        if (ci.value? (allowOpaque := true)).isNone then throwError "Missing proof {c}"
        proofs := proofs + 1
      | .opaqueInfo _ =>
        if (ci.value? (allowOpaque := true)).isNone then throwError "Missing value {c}"
        opaqueValues := opaqueValues + 1
        logInfo m!"Inspected opaque body {c} of {mod}"
      | _ => pure ()
      let mut direct := ci.getUsedConstantsAsSet
      match ci with
      | .inductInfo i =>
        for d in i.all do
          direct := (direct.insert d).insert (mkRecName d)
        for r in [:i.numNested] do
          direct := direct.insert ((mkRecName i.all.head!).appendIndexAfter (r+1))
      | .quotInfo _ =>
        for d in [``Quot,``Quot.mk,``Quot.lift,``Quot.ind] do direct := direct.insert d
      | .ctorInfo i => direct := direct.insert i.induct
      | .recInfo i =>
        for r in i.rules do
          direct := direct.insert r.ctor
          direct := direct ++ r.rhs.getUsedConstantsAsSet
      | _ => pure ()
      for d in direct do
        if !seen.contains d then queue := queue.push d
    logInfo m!"Cumulative closure after adding {roots}"
    logInfo m!"{seen.toArray.size} declarations, {proofs} theorem values, {opaqueValues} opaque values"
    logInfo m!"Axioms {axioms.toArray}. No unsafe or partial dependencies."
    for p in [`MathProofs,`Review,`DLog] do
      let localModules := modules.toArray.filter fun m => m.getRoot == p
      logInfo m!"{p} has {localModules.size} contributing modules"
      logInfo m!"Source modules {localModules}"
  logInfo "Expression walk passed."

