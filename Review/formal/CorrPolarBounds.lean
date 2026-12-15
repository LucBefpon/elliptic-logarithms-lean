import Review.formal.CorrPolarTruncation

/-!
Bounds on the number and size of the bilinear queries.  Counting all
parity vectors is allowed even when some of their progressions are empty.
-/
noncomputable section
namespace Correlation.Polar
set_option autoImplicit false
open Finset
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem box_count (D : ι → Axis) (P : ι → AP)
    (h : ∀ i, (P i).count ≤ 2*(D i).w + 2*(D i).v - 1) :
    (box P).card ≤ volume D := by
  rw [box, Fintype.card_piFinset, volume]
  refine prod_le_prod fun i _ => ?_
  rw [AP.indices, Int.card_Ico, sub_zero, width]
  exact Int.toNat_le_toNat (h i)

theorem query_norm (D : ι → Axis) (r : Bits ι) (M : Matrix (Option ι) (Option ι) ℚ) :
    ‖query (sumAP D r) (diffAP D r) M‖ ≤ (volume D : ℝ)^2 := by
  have hu := box_count D (sumAP D r) (fun i => ((D i).widths (r i)).1)
  have hz := box_count D (diffAP D r) (fun i => ((D i).widths (r i)).2)
  rw [query_eq]
  calc
    _ ≤ ∑ _k ∈ box (sumAP D r), ∑ _l ∈ box (diffAP D r), (1:ℝ) := by
      refine norm_sum_le_of_le _ fun k _ => norm_sum_le_of_le _ fun l _ => ?_
      exact (character_norm _).le
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, mul_one, sq]
      exact_mod_cast Nat.mul_le_mul hu hz

/-- Even the whole parity sum has the same bound. -/
theorem querySum_norm (D : ι → Axis) (A : Matrix ι ι ℚ) (hA : ∀ i j, A i j = A j i)
    (α β u v : ι → ℚ) (c d : ℚ) :
    ‖querySum D A (α+u) (β+v) c d‖ ≤ (volume D : ℝ)^2 := by
  rw [← enlarged_wave D A hA, enlarged]
  calc
    _ ≤ ∑ _t ∈ tags D, (1:ℝ) := by
      refine norm_sum_le_of_le _ fun t _ => ?_
      simp only [wave, norm_mul, Complex.norm_conj, character_norm, chirp_norm, one_mul, le_rfl]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast tag_count D

theorem Modes.tuple_bound (S : Modes ι) (N : ℕ) (h : ∀ i, (S.band i).card ≤ N) :
    S.tuples.card ≤ N^Fintype.card ι := by
  rw [tuples, Fintype.card_piFinset]
  exact (prod_le_prod (g := fun _ => N) (fun i _ => h i)).trans_eq
    (by rw [prod_const, card_univ])

theorem query_count (S T : Modes ι) (N : ℕ)
    (hS : ∀ i, (S.band i).card ≤ N) (hT : ∀ i, (T.band i).card ≤ N) :
    ((univ : Finset (Bits ι)) ×ˢ (S.tuples ×ˢ T.tuples)).card ≤
      2^Fintype.card ι * N^(2*Fintype.card ι) := by
  rw [card_product, card_product, card_univ, parity_count, two_mul, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (S.tuple_bound N hS) (T.tuple_bound N hT))

end Correlation.Polar
end
