import Review.formal.CorrWindowFourier

/-!
# Decay of a normalized interval transform

Jordan's inequality bounds the chord in the geometric series denominator,
including at the Nyquist frequency.
-/

noncomputable section
namespace Correlation.Window

set_option autoImplicit false
open Finset Complex
open scoped Real

theorem boxFactor_bound {P : ℕ} (hP : 0 < P) (B : ℕ) (a k : ℤ) :
    ‖boxFactor P B a k‖ ≤ (B : ℝ) / P := by
  rw [boxFactor, norm_div, norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (norm_sum_le _ _).trans (by simp [wave_norm])

theorem stepFactor_bound {s : ℕ} (hs : 0 < s) (P : ℕ) (k : ℤ) :
    ‖stepFactor P s k‖ ≤ 1 := by
  rw [stepFactor, norm_div, norm_natCast, div_le_iff₀ (by positivity)]
  exact (norm_sum_le _ _).trans (by simp [wave_norm])

theorem coefficient_bound {P s B : ℕ} (hP : 0 < P) (hs : 0 < s) (hB : B ≤ P)
    (p : ℕ) (a k : ℤ) : ‖coefficient P p s B a k‖ ≤ 1 := by
  rw [coefficient, norm_mul, norm_pow]
  have h₁ : ‖boxFactor P B a k‖ ≤ 1 := by
    refine (boxFactor_bound hP B a k).trans ?_
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hB
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (stepFactor_bound hs P k))).trans h₁

theorem chord_lower {P : ℕ} {k : ℤ} (hP : 0 < P) (hk : 2 * k.natAbs ≤ P) :
    4 * (k.natAbs : ℝ) / P ≤ ‖wave P k 1 - 1‖ := by
  have hp : (0 : ℝ) < P := by exact_mod_cast hP
  have hkr : 2 * (k.natAbs : ℝ) ≤ P := by exact_mod_cast hk
  have habs : |2 * π * (k : ℝ) * (↑(1 : ℤ) : ℝ) / P / 2| = π * k.natAbs / P := by
    have hka : |(k : ℝ)| = (k.natAbs : ℝ) := by
      simpa only [Int.cast_natCast, Int.cast_abs] using
        congrArg (fun n : ℤ => (n : ℝ)) (Int.natCast_natAbs k).symm
    rw [Int.cast_one, mul_one, abs_div, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * π),
        hka, abs_of_pos hp, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [wave, norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hπ := Real.pi_pos
  have harg : π * (k.natAbs : ℝ) / P ≤ π / 2 := by
    rw [div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hkr hπ.le]
  have hj := Real.mul_abs_le_abs_sin (habs.trans_le harg)
  rw [habs] at hj
  calc
    _ = 2 * (2 / π * (π * (k.natAbs : ℝ) / P)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hj (by norm_num)

private theorem geometric_bound {P : ℕ} {k : ℤ} (hP : 0 < P) (hk : 2 * k.natAbs ≤ P) (s : ℕ) :
    ‖∑ j ∈ range s, wave P k j‖ * (4 * (k.natAbs : ℝ) / P) ≤ 2 := by
  refine (mul_le_mul_of_nonneg_left (chord_lower hP hk) (norm_nonneg _)).trans ?_
  simp_rw [wave_nat]
  rw [← norm_mul, geom_sum_mul]
  exact (norm_sub_le _ _).trans (by simp [norm_pow, wave_norm]; norm_num)

theorem stepFactor_decay {P s : ℕ} {k : ℤ} (hP : 0 < P) (hs : 0 < s)
    (hk : k ∈ frequencies P) (hne : k ≠ 0) :
    ‖stepFactor P s k‖ ≤ (P : ℝ) / (2 * s * k.natAbs) := by
  have hka : 0 < k.natAbs := by omega
  have hneg : 2 * (-k).natAbs ≤ P := by simpa using centered_abs hk
  have h := geometric_bound hP hneg s
  rw [Int.natAbs_neg] at h
  rw [stepFactor, norm_div, norm_natCast]
  field_simp at h ⊢
  linarith

end Correlation.Window
end
