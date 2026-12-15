import Review.formal.GaussGrowthKernel
import Review.formal.GaussFrameCharge

/-!
# Polynomial widths and local prices across the quotient tower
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


theorem Poly.outerWidth (h : Poly s N) (p : Poly s a) (q : Poly s e) :
    Poly s (fun i => Binary.outerWidth (N i) (a i) (e i)) := by
  have g : Poly s (fun i => stateBits (N i) (e i) (a i)) := by
    unfold stateBits arrangedBits partnerBits cofactorBits reducedBits creditBits budgetBits
    poly_bound
  have z : Poly s (fun i => hkzBits (N i) (e i)) := by
    unfold hkzBits reducedBits creditBits budgetBits
    poly_bound
  have f : Poly s (fun i => rowBits (N i) (hkzBits (N i) (e i))) := by
    unfold rowBits
    poly_bound
  have w := h.elimWidth f (Bound.lit s.poly 0)
  have u : Poly s (fun i => denBits (N i) (e i)) := by
    unfold denBits budgetBits
    poly_bound
  have l : Poly s (fun i => outerA (N i) (a i) (e i)) := by
    unfold outerA capBits coreBits axisBits
    poly_bound
  have r : Poly s (fun i => outerE (N i) (a i) (e i)) := by
    unfold outerE maxDenBits factorBits capBits coreBits axisBits
    poly_bound
  have v := h.kernelWidth l r
  have base : Poly s (fun i => basisBits (N i) (e i) (a i)) := by
    unfold basisBits Quotient.inverseBits cofactorBits reducedBits creditBits budgetBits
    poly_bound
  have y : Poly s (fun i => prepareBits (N i) (e i) (a i)) := by
    unfold prepareBits partnerBits cofactorBits reducedBits creditBits budgetBits
    poly_bound
  have o : Poly s (fun i => outputBits (N i) (e i) (a i)) := by
    unfold outputBits Quotient.inverseBits cofactorBits creditBits budgetBits
    poly_bound
  unfold Binary.outerWidth prepWidth adjustWidth extendWidth enterWidth returnWidth liftBits
    offsetWidth offsetBase turnWidth dotWidth schurWidth Binary.expand partnerBits cofactorBits
  poly_bound

theorem Poly.outerPrice (h : Poly s N) (p : Poly s a) (q : Poly s e) (t : Poly s k) :
    Poly s (fun i => Binary.outerPrice (N i) (a i) (e i) (k i)) := by
  have g : Poly s (fun i => stateBits (N i) (e i) (a i)) := by
    unfold stateBits arrangedBits partnerBits cofactorBits reducedBits creditBits budgetBits
    poly_bound
  have l : Poly s (fun i => outerA (N i) (a i) (e i)) := by
    unfold outerA capBits coreBits axisBits
    poly_bound
  have r : Poly s (fun i => outerE (N i) (a i) (e i)) := by
    unfold outerE maxDenBits factorBits capBits coreBits axisBits denBits budgetBits
    poly_bound
  have v := h.kernelPrice l r t
  have b := h.book t
  have u := h.extendPrice t
  have j := h.invPrice t
  have m := h.matrixPrice t
  have y := h.dotPrice t
  have f := t.framePrice
  have z := t.scanPrice
  have c := t.ratPrice
  unfold Binary.outerPrice prepCap enterCap returnCap adjustCap zTurnCap zInvCap
    zCap turnCap offsetsCap offsetCap schurCap
  poly_bound

theorem Poly.rank (h : Poly s d) : Poly s (fun i => Quotient.rank (d i)) := by
  simp only [rank_eq]
  poly_bound

theorem Poly.ambientSize (h : Poly s d) (q : Poly s b) :
    Poly s (fun i => ambientBits (d i) (b i)) := by
  unfold ambientBits
  poly_bound

theorem Poly.ambientDen (h : Poly s d) (q : Poly s b) :
    Poly s (fun i => denominatorBits (d i) (b i)) := by
  unfold denominatorBits
  poly_bound

theorem Poly.frameWidth (h : Poly s d) (q : Poly s b) :
    Poly s (fun i => Binary.frameWidth (d i) (b i)) := by
  have n := h.rank
  have u := h.ambientDen q
  have v := n.outerWidth (h.ambientSize q) u
  unfold Binary.frameWidth basisWidth dotWidth
  poly_bound

theorem Poly.startPrice (h : Poly s d) (t : Poly s k) :
    Poly s (fun i => startCap (d i) (k i)) := by
  have b := h.rank.book t
  have l := h.rank.matrixPrice t
  unfold startCap
  poly_bound

theorem Poly.outerCost (h : Poly s d) (q : Poly s b) (t : Poly s k) :
    Poly s (fun i => Binary.framePrice (d i) (b i) (k i)) :=
  h.rank.outerPrice (h.ambientSize q) (h.ambientDen q) t

theorem Poly.frameSpace (h : Poly s d) (q : Poly s b) (t : Poly s k) :
    Poly s (fun i => Binary.frameSpace (d i) (b i) (k i)) := by
  have u := h.startPrice t
  have y := h.outerCost q t
  have n := h.rank
  unfold Binary.frameSpace
  poly_bound

theorem SmallDim.frameTime (h : SmallDim s d) (q : Poly s b) (t : Poly s k) :
    Subexp s (fun i => Binary.frameTime (d i) (b i) (k i)) :=
  (h.poly.startPrice t).time.add (((h.nodes.mul h.poly.rank.jobs.time).add
    (Poly.time ((Bound.lit s.poly 3).mul h.poly))).mul (h.poly.outerCost q t).time)

end ECDLP.Gauss.Growth
