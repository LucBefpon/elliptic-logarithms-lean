import Review.formal.CorrWindowMask

/-!
# Binomial subdivision and dyadic telescoping

The transition from scale `s` to `2*s` splits each averaging interval in half.
Pascal's identity combines the resulting translated terms.
-/

noncomputable section
namespace Correlation.Window

set_option autoImplicit false
open Finset

def weight (p j : ℕ) : ℝ := (p.choose j : ℝ) / 2 ^ p

theorem weight_mem (p j : ℕ) : weight p j ∈ Set.Icc 0 1 := by
  unfold weight
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast Nat.choose_le_two_pow p j

theorem weight_total (p : ℕ) : ∑ j ∈ range (p + 1), weight p j = 1 := by
  unfold weight
  rw [← sum_div, ← Nat.cast_sum, Nat.sum_range_choose]
  simp

theorem weight_pascal (p : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (p + 2), weight (p + 1) j * f j) =
      ((∑ j ∈ range (p + 1), weight p j * f j) +
      (∑ j ∈ range (p + 1), weight p j * f (j + 1))) / 2 := by
  simp only [weight, div_mul_eq_mul_div, ← sum_div]
  rw [sum_choose_succ_mul (fun j _ => f j) p, pow_succ]
  ring

private theorem mask_bisect (p s B : ℕ) (a x : ℤ) :
    mask (p + 1) (2 * s) B a x =
      (((∑ i ∈ range s, mask p (2 * s) B a (x - i)) / s) +
       ((∑ i ∈ range s, mask p (2 * s) B a (x - ↑s - i)) / s)) / 2 := by
  rw [mask, show range (2 * s) = range (s + s) by rw [two_mul], sum_range_add]
  simp only [Int.natCast_add, ← sub_sub, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem average_binomial (p s B : ℕ) (a x : ℤ)
    (ih : ∀ y : ℤ, mask p (2 * s) B a y =
      ∑ j ∈ range (p + 1), weight p j * mask p s B (a + ↑(j * s)) y) :
    ((∑ i ∈ range s, mask p (2 * s) B a (x - i)) / s) =
      ∑ j ∈ range (p + 1), weight p j * mask (p + 1) s B (a + ↑(j * s)) x := by
  simp_rw [ih]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [mask, ← mul_sum, mul_div_assoc]

theorem mask_binomial (p s B : ℕ) (a x : ℤ) :
    mask p (2 * s) B a x =
      ∑ j ∈ range (p + 1), weight p j * mask p s B (a + ↑(j * s)) x := by
  induction p generalizing x with
  | zero => simp [weight, mask]
  | succ p ih =>
    rw [mask_bisect, average_binomial p s B a x ih, average_binomial p s B a (x - s) ih,
      weight_pascal p (fun j => mask (p + 1) s B (a + ↑(j * s)) x)]
    simp only [mask_translate, Nat.succ_mul, Int.natCast_add, add_assoc]

/-- The full signed endpoint identity. The index `j+1` runs from 1 through `p`. -/
theorem mask_difference (p s B : ℕ) (a x : ℤ) :
    mask p s B a x - mask p (2 * s) B a x =
      ∑ j ∈ range p, weight p (j + 1) *
        (mask p s ((j + 1) * s) a x - mask p s ((j + 1) * s) (a + B) x) := by
  calc
    _ = ∑ j ∈ range (p + 1), weight p j *
        (mask p s B a x - mask p s B (a + ↑(j * s)) x) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, weight_total, one_mul, mask_binomial p s B a x]
    _ = _ := by
      rw [sum_range_succ']
      simp only [zero_mul, Int.natCast_zero, add_zero, sub_self, mul_zero, mask_endpoints p s B]

/-- Exact decomposition at arbitrary dyadic depth. It includes depth zero,
order zero, length zero and every relative order of the intermediate lengths. -/
theorem sharp_expansion (p n B : ℕ) (a x : ℤ) :
    sharp B a x = mask p (2 ^ n) B a x +
      ∑ r ∈ range n, ∑ j ∈ range p, weight p (j + 1) *
        (mask p (2 ^ r) ((j + 1) * 2 ^ r) a x -
         mask p (2 ^ r) ((j + 1) * 2 ^ r) (a + B) x) := by
  simp_rw [← mask_difference, ← pow_succ']
  rw [sum_range_sub' (fun r => mask p (2 ^ r) B a x), pow_zero, mask_one]
  ring

end Correlation.Window
end
