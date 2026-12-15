import Review.formal.TateLazyTransfer

/-!
# Tree-free coefficient transfer bound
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


namespace Prepared
variable (r : Prepared p u n D) (ok : Accurate (asOracle g))
  (L : BasisLift K p.n) (P Q : W.Point) (A : (I → Int) →+ RankTwo.Index)
  (hp : 0<char) (z : Price)

def lazyTransfer (hi : Fintype.card I≤4*p.d) :
    Run (account p char z) 23519 (spare I p.d)
      (p.evaluate L char P Q A (p.feed (asOracle g) L P Q A u)) := by
  let w := account p char z
  let box := r.feed ok L P Q A char z
  let data := Curve.publicData P Q A
  let sym := symmetric P Q A
  let T := w.cost 15675
  let S := w.space+(62778+w.reserve)
  let t := Lazy.time p r.enum L W data sym box hp z hi T
  let s := Lazy.spaceTransfer p r.enum L W data sym box hp z hi S
  let mag := fun j => (Lazy.coefficient p r.enum L W data sym box hp z hi j).magnitude
  have e := Lazy.bounds p r.enum L W data sym box hp z hi T S (w.positive _)
  refine ⟨Lazy.execute p r.enum L W data sym box hp z hi,?_,t,s,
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

open Clear Clear.Radix Laurent FourierBox Parameters GroupReduction GroupReduction.RadixBox
noncomputable section
variable {K : Type} [Field K] [DecidableEq K] {W : WeierstrassCurve.Affine K}
    {b p n D : Nat} {lo B : Digits b} (hb : 0<b) (a : RadixData b p n D)
    (h : ValidBox D lo B)

variable {g : TableOracle} (ok : FourierBox.Accurate (asOracle g))
    (L : BasisLift K b) (hp : 0<p) (z : Price)

def lazyOrder (P : W.Point) (t : Nat) :
    Run (account (single b allowance) p z) 23519 (spare (Axis (dim b)) (dim b))
      ((built (asOracle g) L p W).order n D P t lo B) :=
  (prepareOrder hb a h).lazyTransfer ok L (Signed.half n P) (Signed.half n P)
    (orderMap _ D) hp z (by rw [Fintype.card_fin]; change 2*dim b≤4*dim b; omega)

def lazyLogarithm (P Q : W.Point) (t : Nat) :
    Run (account (pair b allowance) p z) 23519 (spare (Axes (dim b)) (dim b))
      ((built (asOracle g) L p W).logarithm n D P Q t lo B) :=
  (prepareLog hb a h).lazyTransfer ok L (Signed.half n P) (Signed.half n Q)
    (logMap _ D) hp z (by rw [Fintype.card_sum,Fintype.card_fin]; change 2*dim b+2*dim b≤4*dim b; omega)

theorem coverOrder (P : W.Point) (t : Nat) :
    Covers (lazyOrder hb a h ok L hp z P t) ((paid g L p W z).order n D P t lo B) :=
  covered _ (le_max_left _ _) (by rw [Fintype.card_fin]; omega)

theorem coverLog (P Q : W.Point) (t : Nat) :
    Covers (lazyLogarithm hb a h ok L hp z P Q t) ((paid g L p W z).logarithm n D P Q t lo B) :=
  covered _ (le_max_right _ _) (by rw [Fintype.card_sum,Fintype.card_fin]; omega)

include hb hp ok in
theorem lazyFits (W : WeierstrassCurve.Affine K) :
    Work.BoxFits p (duration b z) (hold b z) (paid g L p W z) (built (asOracle g) L p W) := by
  constructor
  · intro _ _ data _ P _ _ _ t _ _ _ good
    exact (coverOrder hb data good ok L hp z P t).fits
  intro _ _ data _ P Q _ _ _ _ _ t _ _ _ good
  exact (coverLog hb data good ok L hp z P Q t).fits

end
end ECDLP.Tate.Schedule.LaurentReader

