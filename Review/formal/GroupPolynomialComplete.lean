import Review.formal.GroupPolynomialSolver
import Review.formal.LaurentSolver
import Review.formal.NumericalSharp
import Review.formal.TateLaurentController

/-!
A polynomial-basis specialization using the actual mathematical box
construction. The imported analytic layer is denotational. The separate
GroupPolynomialSolver controller compiles for supplied box readers.
-/
namespace ECDLP.GroupReduction.PolynomialField
open Trace RadixBox Clear WeierstrassCurve ECDLP.Tate.Schedule.LaurentReader
noncomputable section

variable {p n : ℕ} [prime : Fact p.Prime] {c : Vector (ZMod p) (n+1)}

def bits (p n : ℕ) := FromBoxes.pad (p^(n+1))

def basis (c : Vector (ZMod p) (n+1)) : BasisLift (Block c) (bits p n) :=
  let h := exponent_positive (p:=p) (n:=n) (FromBoxes.room (p^(n+1)))
  lift c h.2.2 h.2.1

variable [Fact (Valid c)] {W : Affine (Block c)} [W.IsElliptic]

def answer (P Q : W.Point) : Answer :=
  RadixBox.solve p (p^(n+1)) decode (Radix.built Numerics.compute (basis c) p W) P Q

theorem answer_correct (P Q : W.Point) : Solved P Q (answer P Q) :=
  RadixBox.solve_contract (size c) (FromBoxes.room _) decode_constants
    (Radix.exact _ _ (Nat.succ_pos _) Numerics.accurate) P Q

def charged (z : Price) (P Q : W.Point) : Work.Run Answer :=
  solve (paid Numerics.sharp (basis c) p W z) P Q

theorem charged_detailed (z : Price) (P Q : W.Point) :
    Work.Fits (charged z P Q) (answer P Q)
      (Work.totalTime (bits p n) (duration (bits p n) z))
      (Work.totalLive (bits p n) (hold (bits p n) z)) :=
  solve_detailed (FromBoxes.room _)
    (fits (g:=Numerics.sharp) (Nat.succ_pos _) Numerics.accurate (basis c) prime.out.pos z W) P Q

theorem charged_contract (z : Price) {k : ℕ}
    (price : duration (bits p n) z ≤ 2^(k*Parameters.width (bits p n))) (P Q : W.Point) :
    let run := charged z P Q
    Solved P Q run.value ∧ run.time ≤ 2^((k+154)*Parameters.width (bits p n)) ∧
      run.live ≤ 2^136*(bits p n+1)^18+hold (bits p n) z :=
  solve_contract (FromBoxes.room _)
    (Radix.exact _ _ (Nat.succ_pos _) Numerics.accurate)
    (fits (g:=Numerics.sharp) (Nat.succ_pos _) Numerics.accurate (basis c) prime.out.pos z W)
    price P Q

end
end ECDLP.GroupReduction.PolynomialField
