import Review.formal.GroupPolynomialTransfer
import Review.formal.GroupWorkFinal

/-!
Executable finite-field controller parametrized by a concrete box
reader. The input is an arbitrary smooth long Weierstrass model, and
either input point may be the identity. No finite enumeration is passed.
-/
namespace ECDLP.GroupReduction.PolynomialField
open Trace Work RadixBox WeierstrassCurve ECDLP.Parameters

variable {p n b t s k : ℕ} [Fact p.Prime] {c : Vector (ZMod p) (n+1)}

scoped instance fieldInstance [ok : Fact (Valid c)] : Field (Block c) := field ok.out

scoped instance charInstance : CharP (Block c) p := characteristic c

scoped instance finiteInstance : Finite (Block c) := finite c

variable [Fact (Valid c)] {W : Affine (Block c)} [W.IsElliptic]

/-- The credential for the defining polynomial is a proposition and
no AdjoinRoot or Fintype object appears in any argument. -/
def solve (A : PaidBoxes b W) (P Q : W.Point) : Run Answer :=
  Work.solve p (p^(n+1)) decode A P Q

theorem solve_detailed (room : 2*(p^(n+1)+1) ≤ 2^b)
    {A : PaidBoxes b W} {B : BoxBackend b W} (budget : BoxFits p t s A B)
    (P Q : W.Point) :
    Fits (solve A P Q) (RadixBox.solve p (p^(n+1)) decode B P Q)
      (totalTime b t) (totalLive b s) :=
  Work.solve_detailed (size c) room decode budget P Q

theorem solve_contract (room : 2*(p^(n+1)+1) ≤ 2^b)
    {A : PaidBoxes b W} {B : BoxBackend b W} (ok : ExactBoxes p B)
    (budget : BoxFits p t s A B) (price : t ≤ 2^(k*width b))
    (P Q : W.Point) :
    let run := solve A P Q
    Solved P Q run.value ∧ run.time ≤ 2^((k+154)*width b) ∧
      run.live ≤ 2^136*(b+1)^18+s :=
  Work.solve_contract (size c) room decode_constants ok budget price P Q

end ECDLP.GroupReduction.PolynomialField
