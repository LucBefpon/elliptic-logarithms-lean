import Review.formal.GridMass

/-!
A tensor perturbation inequality in absolute mass. One-dimensional errors
may be supplied only as uniform bounds on finite subsets of the integers.
This formulation avoids implicit conditionally convergent interchanges.
-/

namespace ECDLP.Tensor
open Finset

variable {ι : Type*} [DecidableEq ι]

private theorem two (a b c d : ℝ) :
    |a*b-c*d| ≤ |a| * |b-d| + |a-c| * |d| := by
  rw [←abs_mul,←abs_mul]
  convert abs_add_le (a*(b-d)) ((a-c)*d) using 2
  ring

omit [DecidableEq ι] in
private theorem dom (f g : ι → ℝ) (s : Finset ι) :
    |∏ i ∈ s, g i| ≤ ∏ i ∈ s, (|f i|+|f i-g i|) := by
  rw [abs_prod]
  apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro i _
  calc
    _ = |f i - (f i-g i)| := by rw [sub_sub_cancel]
    _ ≤ _ := abs_sub _ _

theorem difference (f g : ι → ℝ) (s : Finset ι) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤
      (∏ i ∈ s, (|f i| + |f i-g i|)) - ∏ i ∈ s, |f i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, prod_insert hi, prod_insert hi]
    refine (two _ _ _ _).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left ih (abs_nonneg (f i)))
      (mul_le_mul_of_nonneg_left (dom f g s) (abs_nonneg _))).trans ?_
    exact le_of_eq (by ring)

theorem product_budget (A D : ι → ℝ) {C δ : ℝ}
    (hC : 1 ≤ C) (hd : 0 ≤ δ)
    (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, A i ≤ C) (hu : ∀ i, A i + D i ≤ C)
    (he : ∀ i, D i ≤ δ) (hn : ∀ i, 0 ≤ D i) (s : Finset ι) :
    (∏ i ∈ s, (A i + D i)) - ∏ i ∈ s, A i ≤ s.card * C^s.card * δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi]
    have pos : 0 ≤ C := by linarith
    have l : (∏ j ∈ s, A j) ≤ C^s.card := by
      rw [←prod_const]
      exact prod_le_prod₀ (fun j _ => ha j) (fun j _ => hb j)
    have r := mul_le_mul (he i) l (prod_nonneg (fun j _ => ha j)) hd
    have u := (mul_le_mul_of_nonneg_left ih (add_nonneg (ha i) (hn i))).trans
      (mul_le_mul_of_nonneg_right (hu i) (by positivity))
    have v := mul_le_mul_of_nonneg_right hC (show 0 ≤ C^s.card*δ by positivity)
    push_cast
    rw [pow_succ]
    linarith

variable [Fintype ι]

theorem mass (f g : ι → ℤ → ℝ) {C δ : ℝ}
    (hC : 1 ≤ C) (hd : 0 ≤ δ)
    (ha : ∀ i (U : Finset ℤ), (∑ t ∈ U, |f i t|) + δ ≤ C)
    (he : ∀ i (U : Finset ℤ), (∑ t ∈ U, |f i t-g i t|) ≤ δ)
    (T : Finset (ι → ℤ)) :
    ∑ z ∈ T, |(∏ i, f i (z i)) - ∏ i, g i (z i)| ≤
      Fintype.card ι * C^(Fintype.card ι) * δ := by
  let U (i : ι) := T.image (fun z => z i)
  have sub : T ⊆ Fintype.piFinset U := by
    intro z hz
    exact Fintype.mem_piFinset.mpr (fun i => mem_image.mpr ⟨z,hz,rfl⟩)
  let H (i : ι) (x : ℤ) := |f i x| + |f i x - g i x|
  let A (i : ι) (x : ℤ) := |f i x|
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)).trans ?_
  refine (sum_le_sum (fun z _ => difference (fun i => f i (z i)) (fun i => g i (z i)) univ)).trans ?_
  rw [sum_sub_distrib, ←prod_univ_sum U H, ←prod_univ_sum U A]
  simp only [H,A,sum_add_distrib]
  apply product_budget _ _ hC hd
  · exact fun _ => sum_nonneg (fun _ _ => abs_nonneg _)
  · exact fun i => (le_add_of_nonneg_right hd).trans (ha i (U i))
  · exact fun i => (add_le_add_right (he i (U i)) _).trans (ha i (U i))
  · exact fun i => he i (U i)
  · exact fun _ => sum_nonneg (fun _ _ => abs_nonneg _)

end ECDLP.Tensor
