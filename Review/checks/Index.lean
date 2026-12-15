import Review.formal.ReviewRoot
import Lean.DeclarationRange
import Lean.Elab.Command

/-! Inspect the declaration locations directly in the compiled environment.
Diagnostics only. This module is outside the proof and used by map.py. -/
open Lean Elab Command
set_option maxHeartbeats 2000000 in
run_cmd do
  let e ← getEnv
  let lines := (← IO.FS.readFile "Review/checks/landmarks.tsv").splitOn "\n"
  let mut missing : Nat := 0
  for row in lines do
    if row.isEmpty then continue
    let [_,n,_] := row.splitOn "\t" | throwError "Malformed landmark row {row}"
    let c := n.toName
    let some idx := e.getModuleIdxFor? c | do
      logInfo m!"MISSING {c}"
      missing := missing+1
      continue
    let m := e.header.moduleNames[idx.toNat]!
    let some loc ← findDeclarationRanges? c | throwError "No source range for {c}"
    let some ci := e.find? c | throwError "Missing {c}"
    if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial {c}"
    let kind := match ci with
      | .thmInfo .. => "theorem"
      | .defnInfo .. => "definition"
      | .inductInfo .. => "inductive"
      | _ => "other"
    logInfo m!"DECL {c} {m} {loc.selectionRange.pos.line} {kind}"
  if missing > 0 then throwError "{missing} missing landmarks"
