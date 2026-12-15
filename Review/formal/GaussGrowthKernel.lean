import Review.formal.GaussKernel
import Review.formal.GaussGrowthLLL

/-!
# Polynomial closure for quasi-HKZ dispatch and binary kernel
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


theorem Poly.extendPrice (h : Poly s N) (t : Poly s k) :
    Poly s (fun i => extendCap (N i) (k i)) := by
  have b := h.book t
  have v := t.framePrice
  have u := t.scanPrice
  unfold extendCap extendStepCap integrateCap bezoutCap bezoutStep mixtureCap blendCap
  have p : Poly s (fun i => frameCap (k i+k i+1)) := by unfold frameCap; poly_bound
  poly_bound

theorem Poly.controlWidth (h : Poly s N) (p : Poly s a) (q : Poly s e) :
    Poly s (fun i => controlBits (N i) (a i) (e i)) := by
  have b := h.coeffWidth p q p
  have j := h.work p q
  have u := h.sizeWidth j q
  have w : Poly s (fun i => sweepBits (N i) (workBits (N i) (a i) (e i)) (e i)) := by
    have := h.pass j q
    unfold sweepBits
    poly_bound
  have v := h.coeffWidth j q w
  unfold controlBits productBits factorMatrixBits baseBits runBits
  poly_bound

theorem Poly.kernelWidth (h : Poly s N) (p : Poly s a) (q : Poly s e) :
    Poly s (fun i => Binary.kernelWidth (N i) (a i) (e i)) := by
  have b := h.coeffWidth p q p
  have j := h.work p q
  have v := h.runWidth j q
  have l := h.sweepWidth j q
  have u := h.searchWidth p q
  have c := h.controlWidth p q
  unfold Binary.kernelWidth baseBits extendWidth turnWidth dotWidth pairWidth Binary.expand schurWidth
  poly_bound

theorem Poly.kernelPrice (h : Poly s N) (p : Poly s a) (q : Poly s e) (t : Poly s k) :
    Poly s (fun i => Binary.kernelPrice (N i) (a i) (e i) (k i)) := by
  have b := h.book t
  have v := h.runPrice (h.work p q) q t
  have l := h.sweepPrice t
  have u := h.searchPrice t
  have g := h.searchSpace t
  have c := h.extendPrice t
  have r := t.ratPrice
  have m := h.matrixPrice t
  have z := t.framePrice
  have y := t.scanPrice
  have j : Poly s (fun i => frameCap (k i+k i+1)) := by unfold frameCap; poly_bound
  unfold Binary.kernelPrice tailCap improveCap finishCap insertionCap fullRun zCap testCap₀
    turnCap pairCap lessCap schurCap
  poly_bound

theorem Poly.jobs (h : Poly s N) : Poly s (fun i => maxJobs (N i)) := by
  unfold maxJobs
  poly_bound

theorem Poly.kernel_cost (h : Poly s N) (p : Poly s a) (q : Poly s e) (t : Poly s k)
    {n B D : ι → ℕ} {G : ∀ i, DLog.RationalGeometry.QMat (n i)}
    (w : ∀ i, Call (G i) (N i) (B i) (D i))
    (v : ∀ i, Fits (B i) (a i)) (z : ∀ i, Fits (D i) (e i))
    (f : ∀ i, Binary.kernelWidth (N i) (capBits (N i) (a i)) (maxDenBits (N i) (a i) (e i)) ≤ k i)
    (r : Subexp s (fun i => DLog.ReductionSpec.cost (n i) (G i))) :
    Subexp s (fun i => (Binary.kernel (N i) (k i) (n i) (G i)).bill.spent) ∧
    Poly s (fun i => (Binary.kernel (N i) (k i) (n i) (G i)).bill.live) := by
  have u : Poly s (fun i => capBits (N i) (a i)) := by unfold capBits coreBits axisBits; poly_bound
  have x : Poly s (fun i => maxDenBits (N i) (a i) (e i)) := by
    unfold maxDenBits factorBits
    poly_bound
  have y := h.kernelPrice u x t
  have b := fun i => kernel_bound (w i) (v i) (z i) (budgeted (f i) le_rfl)
  exact ⟨((r.mul h.jobs.time).mul y.time).down (fun i => (b i).2.1),
    (((h.down (fun i => (w i).rank)).add (Bound.lit s.poly 1)).mul y).down (fun i => (b i).2.2)⟩

end ECDLP.Gauss.Growth
