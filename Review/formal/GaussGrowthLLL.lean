import Review.formal.GaussRunCharge
import Review.formal.GaussGrowthSearch

/-!
# Polynomial closure for the binary LLL implementation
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


theorem Poly.book (h : Poly s N) (t : Poly s k) :
    Poly s (fun i => bookkeeping (N i) (k i)) := by
  unfold bookkeeping frameCap
  poly_bound

theorem Poly.matrixPrice (h : Poly s N) (t : Poly s k) :
    Poly s (fun i => matrixCap (N i) (k i)) := by
  have := h.dotPrice t
  unfold matrixCap
  poly_bound

theorem Poly.sweepPrice (h : Poly s N) (t : Poly s k) :
    Poly s (fun i => sweepCap (N i) (k i)) := by
  have b := h.book t
  have d := h.dotPrice t
  have a := t.ratPrice
  unfold sweepCap levelCap coeffCap makeCap roundCap testCap schurCap lessCap scanCap frameCap
  poly_bound

theorem Poly.fuelPrice (h : Poly s N) (t : Poly s k) :
    Poly s (fun i => fuelCap (N i) (k i)) := by
  have b := h.book t
  have a := t.ratPrice
  unfold fuelCap denCap lcmCap gcdCap potentialCap potentialStep schurCap scanCap frameCap
  poly_bound

theorem Poly.runPrice (h : Poly s N) (p : Poly s a) (q : Poly s e) (t : Poly s k) :
    Poly s (fun i => runCap (N i) (a i) (e i) (k i)) := by
  have b := h.book t
  have l := h.matrixPrice t
  have r := h.sweepPrice t
  have g := h.fuelPrice t
  unfold runCap iterationCap passes potentialBits
  poly_bound

theorem Poly.coeffWidth (h : Poly s N) (p : Poly s a) (q : Poly s e) (v : Poly s b) :
    Poly s (fun i => coefficientBits (N i) (a i) (e i) (b i)) := by
  unfold coefficientBits Recursion.inverseBits cofactorBits
  poly_bound

theorem Poly.sizeWidth (h : Poly s N) (p : Poly s a) (q : Poly s e) :
    Poly s (fun i => sizeBits (N i) (a i) (e i)) :=
  h.coeffWidth p q (p.add h)

theorem Poly.blockWidth (h : Poly s N) (p : Poly s a) (q : Poly s e) :
    Poly s (fun i => blockDenBits (N i) (a i) (e i)) := by
  unfold blockDenBits minorBits cofactorBits
  poly_bound

theorem Poly.sweepWidth (h : Poly s N) (p : Poly s a) (q : Poly s e) :
    Poly s (fun i => Binary.sweepWidth (N i) (a i) (e i)) := by
  have g := h.blockWidth p q
  have r := h.sizeWidth p g
  unfold Binary.sweepWidth levelWidth corrWidth dotWidth schurWidth comparisonWidth testWidth
    expressionWidth Binary.expand
  poly_bound

theorem Poly.fuelWidth (h : Poly s N) (p : Poly s a) (q : Poly s e) :
    Poly s (fun i => Binary.fuelWidth (N i) (a i) (e i)) := by
  have g := h.blockWidth (q.add p) (Bound.lit s.poly 0)
  unfold Binary.fuelWidth potentialWidth productWidth schurWidth potentialBits
  poly_bound

theorem Poly.runWidth (h : Poly s N) (p : Poly s a) (q : Poly s e) :
    Poly s (fun i => Binary.runWidth (N i) (a i) (e i)) := by
  have g := h.fuelWidth p q
  have r : Poly s (fun i => sweepBits (N i) (a i) (e i)) := by
    unfold sweepBits passes potentialBits
    poly_bound
  have d := h.coeffWidth p q r
  have u := h.coeffWidth r q r
  have v := h.sweepWidth r q
  unfold Binary.runWidth iterationWidth localIterWidth turnWidth dotWidth runBits
  poly_bound

theorem Poly.run_cost (h : Poly s N) (v : Poly s a) (u : Poly s e) (t : Poly s k)
    {n : ι → ℕ} {G : ∀ i, DLog.RationalGeometry.QMat (n i)} {δ : ι → ℚ}
    (w : ∀ i, Window (G i) (N i) (a i) (e i))
    (g : ∀ i, Sized (δ i) 2) (p : ∀ i, Binary.runWidth (N i) (a i) (e i) ≤ k i) :
    Poly s (fun i => (paidRun (N i) (k i) (δ i) (G i)).columns) :=
  (h.runPrice v u t).down (fun i => (run_spec (w i) (g i) (p i)).2)

end ECDLP.Gauss.Growth
