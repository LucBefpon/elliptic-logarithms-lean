import Review.formal.TateLaurentPlan

/-!
# Complete coefficient transfer bound
The signed CRT and final Horner scans now receive the actual lower-level
Laurent reader. The numerical charge is uniform on boxes of dimension at
most thirteen times the original digit dimension.
-/
namespace ECDLP.Tate.Schedule.LaurentReader
set_option autoImplicit false
open Clear Laurent FourierBox Integer Finset
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]
    {W : WeierstrassCurve.Affine K} {n D char : Nat} {p : Plan I}
    {g : TableOracle} {u : Job I p.d}

def spare (I : Type) [Fintype I] (d : Nat) := 63000+Probe.store (13*d)+Transfer.live I

namespace Prepared
variable (r : Prepared p u n D) (ok : Accurate (asOracle g))
  (L : BasisLift K p.n) (P Q : W.Point) (A : (I → Int) →+ RankTwo.Index)
  (hp : 0<char) (z : Price)

def transfer :
    Run (account p char z) 23519 (spare I p.d)
      (p.evaluate L char P Q A (p.feed (asOracle g) L P Q A u)) := by
  let w := account p char z
  let box := r.feed ok L P Q A char z
  let data := Curve.publicData P Q A
  let sym := symmetric P Q A
  let T := w.cost 15675
  let S := w.space+(62778+w.reserve)
  let t := Transfer.time p r.enum L W data sym box char hp T
  let s := Transfer.space p r.enum L W data sym box char hp S
  let mag := fun j => (Transfer.register p r.enum L W data sym box char hp j).code.magnitude
  have e := Transfer.bounds p r.enum L W data sym box char hp T S (w.positive _)
  refine ⟨Transfer.execute p r.enum L W data sym box char hp,?_,t,s,
    (range (p.bits+1)).sup mag,?_,?_,?_⟩
  · apply e.1.trans
    unfold box
    rw [r.feed_eq]
    rfl
  · have h : p.scans≤work w.scans := small
    exact e.2.1.trans (w.stack h (n:=7844) (m:=15675))
  · apply e.2.2.1.trans
    change Transfer.live I+S+180≤w.space+spare I w.dim
    unfold S Budget.reserve Budget.width spare
    omega
  apply Finset.sup_le
  intro j _
  have h : p.scans≤work w.scans := small
  have c : char≤w.big := Nat.le_add_right _ _
  exact (e.2.2.2 j).trans (w.mass h c (by decide))

end Prepared
end
end ECDLP.Tate.Schedule.LaurentReader
