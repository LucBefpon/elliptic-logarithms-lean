import Review.formal.GaussGrowth
import Review.formal.GaussPacketBits

/-!
# Asymptotic absorption for the recursive lattice and selector charges

The polynomial degree may depend on the family and precision convention,
but the exponent is uniform in all its legal inputs and internal choices.
-/

namespace ECDLP.Gauss.Growth

open ECDLP.Parameters
open scoped Matrix

variable {ι : Type*}

open ECDLP.Gauss.Quotient
open ECDLP.Gauss.Quotient.Recursion
open ECDLP.Gauss.Quotient.Ambient

variable {s : Scale ι} {d b N a e : ι → ℕ}


local macro "poly_bound" : tactic =>
  `(tactic| (repeat' first
    | assumption
    | exact Bound.lit _ _
    | apply Bound.add
    | apply Bound.mul
    | apply Bound.max
    | apply Bound.pow
    | apply Bound.log))


theorem Poly.outer (p : Poly s d) (q : Poly s b) :
    Poly s (fun i => outerBits (d i) (b i)) := by
  simp only [outerBits,stateBits,arrangedBits,partnerBits,cofactorBits,reducedBits,
    creditBits,budgetBits,denominatorBits,ambientBits]
  poly_bound

theorem Poly.kernel (p : Poly s d) (q : Poly s b) :
    Poly s (fun i => kernelBits (d i) (b i)) := by
  have := p.outer q
  unfold kernelBits capBits coreBits axisBits
  poly_bound

theorem Poly.den (p : Poly s d) (q : Poly s b) :
    Poly s (fun i => kernelDenBits (d i) (b i)) := by
  have := p.outer q
  unfold kernelDenBits maxDenBits factorBits capBits coreBits axisBits denBits
    budgetBits denominatorBits
  poly_bound

theorem Poly.work (r : Poly s N) (p : Poly s a) (q : Poly s e) :
    Poly s (fun i => workBits (N i) (a i) (e i)) := by
  simp only [workBits,turnBits,productBits,baseBits,factorMatrixBits,coefficientBits,
    Recursion.inverseBits,cofactorBits]
  poly_bound

theorem Poly.gram (p : Poly s d) (q : Poly s b) :
    Poly s (fun i => workGramBits (d i) (b i)) :=
  Poly.work ((Bound.lit s.poly 2).mul p) (p.kernel q) (p.den q)

theorem Poly.pass (r : Poly s N) (p : Poly s a) (q : Poly s e) :
    Poly s (fun i => passes (N i) (a i) (e i)) := by
  unfold passes potentialBits
  poly_bound

theorem Poly.holder (r : Poly s N) (p : Poly s a) (q : Poly s e) :
    Poly s (fun i => inverseEntryBits (N i) (a i) (e i)) := by
  unfold inverseEntryBits determinantBits minorBits cofactorBits
  poly_bound

theorem Poly.coefficients (r : Poly s N) (p : Poly s a) (q : Poly s e) :
    Poly s (fun i => listBits (N i) (a i) (e i)) := by
  have := r.holder p q
  unfold listBits stepBits endpointBits scaledBits squareBits centerDenBits Recursion.centerBits
  poly_bound

theorem Poly.residuals (r : Poly s N) (p : Poly s a) (q : Poly s e) :
    Poly s (fun i => remainingBits (N i) (a i) (e i)) := by
  have := r.holder p q
  unfold remainingBits energyStep squareBits centerDenBits
  poly_bound

theorem Poly.binary (p : Poly s b) :
    Poly s (fun i => Binary.rationalCap (b i) + Binary.frameCap (b i)) := by
  unfold Binary.rationalCap Binary.normCap Binary.gcdCap Binary.scanCap Binary.frameCap
  poly_bound

theorem SmallDim.nodes (p : SmallDim s d) : Subexp s (fun i => nodeCap (d i)) := by
  have r := p.poly
  have u : Poly s (fun i => 32*(2*d i+1)) := by poly_bound
  exact r.time.mul (u.raise (p.scale 2))

theorem SmallDim.routines (p : SmallDim s d) (q : Poly s b) :
    Subexp s (fun i => totalCap (d i) (b i)) := by
  have r := p.poly
  have k := r.gram q
  have l := r.den q
  have v : Poly s (fun i => maxJobs (2*d i)) := by unfold maxJobs; poly_bound
  have w : Poly s (fun i => toll (2*d i) (workGramBits (d i) (b i)) (kernelDenBits (d i) (b i))) := by
    have := Poly.pass ((Bound.lit s.poly 2).mul r) k l
    unfold toll
    poly_bound
  exact (p.nodes.add ((p.nodes.mul v.time).mul w.time)).add r.time

theorem SmallDim.actual (p : SmallDim s d) (q : Poly s b)
    {w : ∀ i, DLog.RationalGeometry.QV (d i)}
    {M : ∀ i, DLog.RationalGeometry.QMat (d i)}
    (hu : ∀ i j, w i j ≠ 0) (hm : ∀ i, (M i)ᵀ = M i)
    (h : ∀ i, Input (w i) (M i) (2^(b i))) :
    Subexp s (fun i => let x := buildLog (d i) (start (w i) (M i))
      x.2.count + x.2.charge + d i) ∧
    Poly s (fun i => (buildLog (d i) (start (w i) (M i))).2.peak) := by
  have y := fun i => measured_build (hu i) (hm i) (h i)
  exact ⟨(p.routines q).down (fun i => (y i).2.2.2.1),
    (((Bound.lit s.poly 5).mul p.poly).add (Bound.lit s.poly 1)).down
      (fun i => (y i).2.2.2.2)⟩

theorem SmallDim.probes (p : SmallDim s d) (q : Poly s b) {B : ι → ℕ}
    (h : ∀ i, Fits (B i) (b i)) (F : ∀ i, Frame (Fin (d i))) :
    Subexp s (fun i => ((F i).selectWithCost (B i)).probes) := by
  have r := p.poly
  have v : Poly s (fun i => Frame.fuel (d i) (B i)) := by
    have u : Poly s (fun i => detBits (d i) (b i)+1) := by unfold detBits; poly_bound
    exact u.down (fun i => Nat.succ_le_succ ((h i).det (d i)).log2)
  have g := r.add (Bound.lit s.poly 1)
  have t := (Poly.raise g p).add (Poly.time (v.mul (g.pow 2)))
  exact t.down (fun i => Frame.selectCost _ _)

end ECDLP.Gauss.Growth
