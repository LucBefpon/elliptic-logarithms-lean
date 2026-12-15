import Review.formal.NumericalGrowth

/-!
# Polynomial dependence on precision of each rational scalar program
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Growth ECDLP.Poisson
open Scalar
variable {ι κ : Type*} {s : Scale ι} {d n t k u a b e r j : ι → ℕ}
variable {q : ι → Fee}

local macro "polyfee" : tactic =>
  `(tactic| (repeat' with_reducible first
    | assumption
    | exact Bound.lit _ _
    | apply Bound.add
    | apply Bound.mul
    | apply Bound.max
    | apply Bound.pow
    | apply Bound.log))

theorem growth_exp_time (h : Poly s t) : Poly s (fun i => expTime (t i)) := by
  unfold expTime piTime arcTime chainLength
  polyfee

theorem growth_exp_bits (p : Poly s a) (h : Poly s t) :
    Poly s (fun i => expBits (a i) (t i)) := by
  have u : Poly s (fun i => argumentBits (a i) (t i)) := by
    unfold argumentBits piBits arcBits
    polyfee
  unfold expBits seriesBits chainLength
  polyfee

theorem growth_exp_word (p : Poly s a) (h : Poly s t) :
    Poly s (fun i => expWord (a i) (t i)) := by
  have u : Poly s (fun i => argumentBits (a i) (t i)) := by
    unfold argumentBits piBits arcBits
    polyfee
  have v : Poly s (fun i => piBits (t i)) := by unfold piBits arcBits; polyfee
  unfold expWord piWord arcWord arcBits chainWord seriesBits chainLength
  polyfee

theorem growth_guard (p : Poly s n) : Poly s (fun i => Boundary.guardBits (n i)) := by
  simp only [Boundary.guardBits,←windowLength_eq,Parameters.bits,windowLength,width]
  polyfee

theorem growth_kernel (p : Poly s n) (h : Poly s t) :
    Poly s (fun i => kernelTime (t i)) ∧ Poly s (fun i => kernelBits (n i) (t i)) ∧
    Poly s (fun i => kernelWord (n i) (t i)) := by
  have w : Poly s (fun i => varBits (n i)) := by unfold varBits width; polyfee
  have v : Poly s (fun i => distanceBits (n i)) := by
    unfold distanceBits atomBits levels width
    polyfee
  have r : Poly s (fun i => t i+2) := by polyfee
  have a₁ := growth_exp_time r
  have a₂ := growth_exp_bits v r
  have a₃ := growth_exp_word v r
  have a₄ : Poly s (fun i => kernelBits (n i) (t i)) := by unfold kernelBits;polyfee
  exact ⟨by unfold kernelTime;polyfee,a₄,by unfold kernelWord;polyfee⟩

theorem growth_coefficient (p : Poly s n) (h : Poly s t) :
    Poly s (fun i => deltaTime (n i) (t i)) ∧ Poly s (fun i => coeffBits (n i) (t i)) ∧
    Poly s (fun i => coefficientWord (n i) (t i)) := by
  obtain ⟨u,v,g⟩ := growth_kernel p ((growth_guard p).add h)
  have l : Poly s (fun i => windowLength (n i)) := by unfold windowLength width;polyfee
  have r : Poly s (fun i => coeffBits (n i) (t i)) := by
    unfold coeffBits deltaBits width
    polyfee
  exact ⟨by unfold deltaTime foldTime;polyfee,r,
    by unfold coefficientWord deltaWord foldWord atomBits levels width;polyfee⟩

theorem growth_weight (p : Poly s d) (q : Poly s n) (h : Poly s t) :
    Poly s (fun i => weightTime (d i) (n i) (t i)) ∧
    Poly s (fun i => weightBits (d i) (n i) (t i)) ∧
    Poly s (fun i => weightWord (d i) (n i) (t i)) := by
  obtain ⟨u,v,g⟩ := growth_coefficient q (h.add ((Bound.lit _ 2).mul p))
  exact ⟨by unfold weightTime foldTime;polyfee,by unfold weightBits;polyfee,
    by unfold weightWord foldWord;polyfee⟩

theorem growth_form (p : Poly s d) (v : Poly s r) (q : Poly s a) :
    Poly s (fun i => formBits (d i) (r i) (a i)) ∧
    Poly s (fun i => angleWord (d i) (r i) (a i)) := by
  have l : Poly s (fun i => diffBits (d i) (r i) (a i)) := by
    unfold diffBits vertexBits Packet.radius Packet.tax
    polyfee
  have g : Poly s (fun i => formBits (d i) (r i) (a i)) := by
    simp only [formBits,dotBits]
    polyfee
  have u : Poly s (fun i => lineWord (d i) (a i) (diffBits (d i) (r i) (a i))) := by
    unfold lineWord innerWord foldWord
    polyfee
  exact ⟨g,by unfold angleWord formWord innerWord foldWord dotBits;polyfee⟩

theorem growth_point (p : Poly s d) (v : Poly s r) (q : Poly s a) (u : Poly s b)
    (w : Poly s k) (h : Poly s t) :
    Affordable s (fun i => pointFee (d i) (r i) (a i) (b i) (k i) (t i)) := by
  obtain ⟨x,y⟩ := growth_form p v q
  have z : Poly s (fun i => t i+2) := by polyfee
  have g := growth_exp_time z
  have j := growth_exp_word x z
  have l := growth_exp_bits x z
  have t₀ : Poly s (fun i => termTime (d i) (t i)) := by
    unfold termTime pointTime angleTime formTime innerTime foldTime
    polyfee
  have o : Poly s (fun i => termBits (d i) (r i) (a i) (b i) (k i) (t i)) := by
    unfold termBits pointBits
    polyfee
  refine ⟨t₀.time,(Bound.lit _ 5).mul t₀,?_,o⟩
  simp only [pointFee,termWord,pointWord,pointBits]
  polyfee

end ECDLP.Numerics.Cost
