import Review.formal.GaussGrowthOuter
import Review.formal.GaussDescentCharge

/-!
# Word length, phase price and live storage of the selector
-/


namespace ECDLP.Gauss.Growth

open ECDLP.Parameters

variable {ι : Type*}

open ECDLP.Gauss.Quotient
open ECDLP.Gauss.Quotient.Recursion
open ECDLP.Gauss.Quotient.Ambient

variable {s : Scale ι} {d b N a e : ι → ℕ}

open ECDLP.Gauss.Quotient.Recursion.Binary
variable {k : ι → ℕ}

local macro "poly_bound" : tactic =>
  `(tactic| (repeat' with_reducible first
    | assumption
    | exact Bound.lit _ _
    | apply Bound.add
    | apply Bound.mul
    | apply Bound.max
    | apply Bound.pow
    | apply Bound.log))


theorem Poly.selectedWord (h : Poly s d) (q : Poly s b) :
    Poly s (fun i => Frame.selectedWordBits (d i) (b i)) := by
  have u := h.shear q
  have v := h.moves q
  unfold Frame.selectedWordBits wordBits growthBits
  poly_bound

theorem Poly.selectWidth (h : Poly s d) (q : Poly s b) :
    Poly s (fun i => Binary.selectWidth (d i) (b i)) := by
  have v := h.selectedWord q
  have u := h.elimWidth v (Bound.lit s.poly 0)
  unfold Binary.selectWidth choiceWidth correctionWidth budgetWidth nearestWidth dotWidth
    cofactorBits shearBits detBits
  poly_bound

theorem Poly.probePrice (h : Poly s d) (t : Poly s k) :
    Poly s (fun i => probePhase (d i) (k i)) :=
  (h.detPrice t).add (h.book t)

theorem Poly.movePrice (h : Poly s d) (t : Poly s k) :
    Poly s (fun i => moveCap (d i) (k i)) :=
  ((h.matrixPrice t).add (h.book t)).add (h.book t)

theorem Poly.descentPrice (h : Poly s d) (t : Poly s k) :
    Poly s (fun i => descentPhase (d i) (k i)) := by
  have g := h.probePrice t
  have u := h.movePrice t
  have v := h.book t
  have z := h.matrixPrice t
  have f := h.detPrice t
  have x := t.scanPrice
  have y := t.framePrice
  have w := h.framePrice
  unfold descentPhase branchCap correctionCap adjCap zCap nearestCap signedDivCap
  poly_bound

theorem Poly.extraPrice (h : Poly s d) (q : Poly s b) (t : Poly s k) :
    Poly s (fun i => extraCap (d i) (b i) (k i)) := by
  have u := h.movePrice t
  have v := h.book t
  have l := h.descentPrice t
  have x := t.scanPrice
  have y := t.framePrice
  unfold extraCap detBits computeCap
  poly_bound

theorem Poly.selectSpace (h : Poly s d) (q : Poly s b) (t : Poly s k) :
    Poly s (fun i => Binary.selectSpace (d i) (b i) (k i)) :=
  ((h.add (Bound.lit s.poly 1)).mul (h.probePrice t)).add (h.extraPrice q t)

theorem SmallDim.selectTime (h : SmallDim s d) (q : Poly s b) (t : Poly s k) :
    Subexp s (fun i => Binary.selectTime (d i) (b i) (k i)) :=
  ((Poly.raise (h.poly.add (Bound.lit s.poly 1)) h).mul (h.poly.probePrice t).time).add
    (h.poly.extraPrice q t).time

end ECDLP.Gauss.Growth
