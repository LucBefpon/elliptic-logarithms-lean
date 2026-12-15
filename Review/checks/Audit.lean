import Review.formal.CheckpointA
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
After integration, audit every declaration, including computational
definitions. Scan by defining module, so that generated or private
declarations in any namespace are included. Include Zhang's imported
algorithm modules when present. No axiom declarations are allowed within
these project modules.
-/
open Lean Elab Command
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut total := 0
  for name in env.header.moduleNames do
    if name.getRoot ∈ [`MathProofs, `Review, `DLog] then
      logInfo m!"Local import {name}"
    else if name.getRoot ∉ [`Init, `Std, `Lean, `Lake] then
      logInfo m!"Public import {name}"
  for category in #[`MathProofs, `Review.formal, `DLog] do
    let mut decls : Nat := 0
    let mut thms : Nat := 0
    let mut used : NameSet := {}
    let mut mods : NameSet := {}
    for (c, info) in env.constants.toList do
      let some idx := env.getModuleIdxFor? c | continue
      let name := env.header.moduleNames[idx.toNat]!
      unless category.isPrefixOf name do continue
      if let .axiomInfo _ := info then throwError "Additional axiom {c} in {name}"
      mods := mods.insert name
      let axs ← collectAxioms c
      for ax in axs do
        unless allowed.contains ax do throwError "{c} of {name} depends on {ax}"
        used := used.insert ax
      decls := decls + 1
      if let .thmInfo _ := info then thms := thms + 1
    total := total + thms
    logInfo m!"{category}: {mods.toArray.size} contributing modules, {decls} declarations, {thms} theorems, dependencies {used.toArray}"
    if category != `DLog && thms == 0 then throwError "Empty audit of {category}"
  logInfo m!"All {total} theorems and all supporting project declarations passed."
