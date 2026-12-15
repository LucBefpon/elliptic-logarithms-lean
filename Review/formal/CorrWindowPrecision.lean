import Review.formal.CorrWindow

/-!
# Error budget for the normalized finite Fourier coefficient

The two input tolerances are for the raw geometric sums. Normalization divides
by the actual positive integers, including periods that are not powers of two.
-/

noncomputable section
namespace Correlation.Window

set_option autoImplicit false
open Finset

theorem normalized_error {m : ℕ} (hm : 0 < m) {z Z : ℂ} {η : ℝ} (h : ‖z - Z‖ ≤ η) :
    ‖z / m - Z / m‖ ≤ η := by
  have h₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  rw [← sub_div, norm_div, Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) h₁).trans h

/-- An induction on the number of multiplications. The possible growth of the
approximate factor is charged against the error already accumulated. -/
theorem factor_power_error {p : ℕ} {z w Z W : ℂ} {η : ℝ}
    (hη : 0 ≤ η) (hsmall : 2 * ((p : ℝ) + 1) * η ≤ 1)
    (hZ : ‖Z‖ ≤ 1) (hW : ‖W‖ ≤ 1) (hz : ‖z - Z‖ ≤ η) (hw : ‖w - W‖ ≤ η) :
    ‖z * w ^ p - Z * W ^ p‖ ≤ 2 * ((p : ℝ) + 1) * η := by
  have hw' : ‖w‖ ≤ 1 + η := by
    have h := (norm_le_norm_sub_add w W).trans (add_le_add hw hW)
    rwa [add_comm] at h
  induction p with
  | zero =>
    simp only [pow_zero, mul_one, Nat.cast_zero]
    linarith
  | succ p ih =>
    rw [Nat.cast_succ] at hsmall ⊢
    have hprev : 2 * ((p : ℝ) + 1) * η ≤ 1 := by linarith
    have ht : ‖Z * W ^ p‖ ≤ 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hW)).trans hZ
    calc
      _ = ‖(z * w ^ p - Z * W ^ p) * w + (Z * W ^ p) * (w - W)‖ := by
        rw [pow_succ, pow_succ]
        congr 1
        ring
      _ ≤ ‖(z * w ^ p - Z * W ^ p) * w‖ + ‖(Z * W ^ p) * (w - W)‖ := norm_add_le _ _
      _ ≤ 2 * ((p : ℝ) + 1) * η * (1 + η) + 1 * η := by
        rw [norm_mul, norm_mul]
        exact add_le_add
          (mul_le_mul (ih hprev) hw' (norm_nonneg _) (by positivity))
          (mul_le_mul ht hw (norm_nonneg _) zero_le_one)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hprev hη]

theorem coefficient_allowance {p : ℕ} (hp : 8 ≤ p) :
    2 * ((p : ℝ) + 1) * (1 / 2 : ℝ) ^ (2 * p) ≤ (1 / 2 : ℝ) ^ (p + 1) := by
  have hn : 4 * (p + 1) ≤ 2 ^ p := by
    induction p, hp using Nat.le_induction with
    | base => decide
    | succ p _ ih => rw [pow_succ]; omega
  have h : 4 * ((p : ℝ) + 1) ≤ (2 : ℝ) ^ p := by exact_mod_cast hn
  have h₁ : 2 * ((p : ℝ) + 1) * (1 / 2 : ℝ) ^ p ≤ 1 / 2 := by
    rw [one_div_pow]
    field_simp
    linarith
  rw [show 2 * p = p + p by omega, pow_add, ← mul_assoc, pow_succ, mul_comm _ (1 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_right h₁ (by positivity)

/-- Before the final rounding, the error consumes at most half the budget. -/
theorem coefficient_raw_error {p s B : ℕ} {a k : ℤ} {z w : ℂ}
    (hp : 8 ≤ p) (hs : 0 < s) (hB : B ≤ p * s)
    (hz : ‖z - ∑ j ∈ range B, wave (period p s) (-k) (a + j)‖ ≤ (1 / 2 : ℝ) ^ (2 * p))
    (hw : ‖w - ∑ j ∈ range s, wave (period p s) (-k) j‖ ≤ (1 / 2 : ℝ) ^ (2 * p)) :
    ‖z / (period p s : ℂ) * (w / (s : ℂ)) ^ p - coefficient (period p s) p s B a k‖ ≤
      (1 / 2 : ℝ) ^ (p + 1) := by
  have hP := period_pos (show 0 < p by omega) hs
  have hb : B ≤ period p s := (Nat.le_add_left B _).trans (period_width hB)
  have hbox : ‖boxFactor (period p s) B a k‖ ≤ 1 := by
    refine (boxFactor_bound hP B a k).trans ?_
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hb
  have hbudget := coefficient_allowance hp
  have hsmall := hbudget.trans (pow_le_one₀ (by norm_num) (by norm_num))
  exact (factor_power_error (by positivity) hsmall hbox (stepFactor_bound hs (period p s) k)
    (normalized_error hP hz) (normalized_error hs hw)).trans hbudget

/-- Coefficient accuracy for any rounded complex output satisfying the stated
rounding tolerance. No restriction on `k` is needed. -/
theorem coefficient_error {p s B : ℕ} {a k : ℤ} {z w r : ℂ}
    (hp : 8 ≤ p) (hs : 0 < s) (hB : B ≤ p * s)
    (hz : ‖z - ∑ j ∈ range B, wave (period p s) (-k) (a + j)‖ ≤ (1 / 2 : ℝ) ^ (2 * p))
    (hw : ‖w - ∑ j ∈ range s, wave (period p s) (-k) j‖ ≤ (1 / 2 : ℝ) ^ (2 * p))
    (hr : ‖r - z / (period p s : ℂ) * (w / (s : ℂ)) ^ p‖ ≤ (1 / 2 : ℝ) ^ (p + 1)) :
    ‖r - coefficient (period p s) p s B a k‖ ≤ (1 / 2 : ℝ) ^ p := by
  rw [← sub_add_sub_cancel r (z / (period p s : ℂ) * (w / (s : ℂ)) ^ p)]
  refine (norm_add_le _ _).trans ((add_le_add hr (coefficient_raw_error hp hs hB hz hw)).trans ?_)
  rw [pow_succ]
  linarith

end Correlation.Window
end
