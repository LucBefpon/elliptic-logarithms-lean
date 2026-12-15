import Review.formal.CorrWindowTail

/-!
# Periodization and a uniform bound on truncated values

The complete series equals the mask at its representative in the period
starting at the origin. This also gives the uniform magnitude bound for
truncated masks used in product estimates.
-/

noncomputable section
namespace Correlation.Window

set_option autoImplicit false
open Finset

theorem wave_multiple {P : ℕ} (hP : 0 < P) (k q : ℤ) : wave P k (↑P * q) = 1 := by
  have he : wave P k (↑P * q) = wave P (k * (↑P * q)) 1 := by
    simp only [wave, Int.cast_one, Int.cast_mul, mul_one, mul_assoc]
  rw [he, wave_unit_eq_one hP]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem wave_mod {P : ℕ} (hP : 0 < P) (k a x : ℤ) :
    wave P k x = wave P k (a + (x - a) % (P : ℤ)) := by
  have he : a + (x - a) % (P : ℤ) + (P : ℤ) * ((x - a) / (P : ℤ)) = x := by
    rw [add_assoc, Int.emod_add_mul_ediv, add_sub_cancel]
  exact (congrArg (wave P k) he.symm).trans (by rw [wave_add, wave_multiple hP, mul_one])

theorem synthesis_periodization {P p s B : ℕ} (hP : 0 < P)
    (hwidth : p * (s - 1) + B ≤ P) (a x : ℤ) :
    synthesis P p s B a x = (mask p s B a (a + (x - a) % (P : ℤ)) : ℂ) := by
  have hp : (0 : ℤ) < P := by omega
  have hl := Int.emod_nonneg (x - a) hp.ne'
  have hr := Int.emod_lt_of_pos (x - a) hp
  rw [← synthesis_eq_mask hP (by omega) (by omega)]
  exact sum_congr rfl fun k _ => congrArg (_ * ·) (wave_mod hP k a x)

theorem synthesis_norm {P p s B : ℕ} (hP : 0 < P)
    (hwidth : p * (s - 1) + B ≤ P) (a x : ℤ) : ‖synthesis P p s B a x‖ ≤ 1 := by
  rw [synthesis_periodization hP hwidth, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mask_mem _ _ _ _ _).1]
  exact (mask_mem _ _ _ _ _).2

theorem truncated_norm {p s B : ℕ} (hp : 0 < p) (hs : 0 < s) (hB : B ≤ p * s) (a x : ℤ) :
    ‖truncated p s B a x‖ ≤ 1 + (period p s : ℝ) * (1 / 2 : ℝ) ^ p := by
  refine (norm_le_norm_sub_add _ (synthesis (period p s) p s B a x)).trans ?_
  rw [norm_sub_rev, add_comm]
  exact add_le_add (synthesis_norm (period_pos hp hs) (period_width hB) a x)
    (periodic_error hp hs hB a x)

/-- The cutoff covers the whole set of representatives at scales one and two. -/
theorem truncated_exact_small {p s : ℕ} (hs : s ≤ 2) (B : ℕ) (a x : ℤ) :
    truncated p s B a x = synthesis (period p s) p s B a x := by
  have he : retained (period p s) (16 * p) = frequencies (period p s) := by
    have hsub : retained (period p s) (16 * p) ⊆ frequencies (period p s) := filter_subset _ _
    apply eq_of_subset_of_card_le hsub
    have h := Nat.mul_le_mul_left (16 * p) hs
    rw [card_frequencies, truncation_count, period]
    omega
  rw [truncated, he]
  rfl

end Correlation.Window
end
