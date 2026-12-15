import Review.formal.CorrWindowPrecision

/-!
# Rational pairs and dyadic rounding of finite Fourier coefficients

The two divisions, powering and multiplication are exact operations on
rational pairs. Only the last operation rounds to the indicated binary grid.
-/

namespace Correlation.Window

set_option autoImplicit false
open Finset

/-- Interpret the rational real and imaginary components as a complex number. -/
noncomputable def pairVal (z : ℚ × ℚ) : ℂ := ⟨z.1, z.2⟩

def roundedCoord (n : ℕ) (x : ℚ) : ℚ := (round (x * 2 ^ n) : ℚ) / 2 ^ n

def rounded (n : ℕ) (z : ℚ × ℚ) : ℚ × ℚ := (roundedCoord n z.1, roundedCoord n z.2)

theorem rounded_grid (n : ℕ) (z : ℚ × ℚ) :
    ∃ u v : ℤ, rounded n z = ((u : ℚ) / 2 ^ n, (v : ℚ) / 2 ^ n) :=
  ⟨round (z.1 * 2 ^ n), round (z.2 * 2 ^ n), rfl⟩

theorem roundedCoord_error (n : ℕ) (x : ℚ) :
    |roundedCoord n x - x| ≤ (1 / 2 : ℚ) ^ (n + 1) := by
  have he : roundedCoord n x - x = ((round (x * 2 ^ n) : ℚ) - x * 2 ^ n) / 2 ^ n := by
    unfold roundedCoord
    field_simp
  rw [he, abs_div, abs_sub_comm, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ n)]
  refine (div_le_div_of_nonneg_right (abs_sub_round _) (by positivity)).trans_eq ?_
  rw [pow_succ, one_div_pow]
  ring

theorem rounded_error_sharp (n : ℕ) (z : ℚ × ℚ) :
    ‖pairVal (rounded n z) - pairVal z‖ ≤ (1 / 2 : ℝ) ^ n := by
  have hr (x : ℚ) : |(roundedCoord n x : ℝ) - (x : ℝ)| ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    have h := (Rat.cast_le (K := ℝ)).mpr (roundedCoord_error n x)
    push_cast at h
    exact h
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  refine (add_le_add (hr z.1) (hr z.2)).trans ?_
  rw [pow_succ]
  linarith

theorem rounded_error (n : ℕ) (z : ℚ × ℚ) :
    ‖pairVal (rounded n z) - pairVal z‖ ≤ 2 * (1 / 2 : ℝ) ^ n :=
  (rounded_error_sharp n z).trans (le_mul_of_one_le_left (by positivity) (by norm_num))

def pairMul (z w : ℚ × ℚ) : ℚ × ℚ :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def pairDivNat (z : ℚ × ℚ) (m : ℕ) : ℚ × ℚ := (z.1 / m, z.2 / m)

def pairPow (z : ℚ × ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | j + 1 => pairMul (pairPow z j) z

theorem pairVal_mul (z w : ℚ × ℚ) : pairVal (pairMul z w) = pairVal z * pairVal w := by
  apply Complex.ext <;> simp [pairVal, pairMul, Complex.mul_re, Complex.mul_im]

theorem pairVal_divNat (z : ℚ × ℚ) (m : ℕ) : pairVal (pairDivNat z m) = pairVal z / m := by
  rw [show (m : ℂ) = ((m : ℝ) : ℂ) by simp]
  apply Complex.ext <;> simp [pairVal, pairDivNat]

theorem pairVal_pow (z : ℚ × ℚ) (p : ℕ) : pairVal (pairPow z p) = pairVal z ^ p := by
  induction p with
  | zero => apply Complex.ext <;> simp [pairVal, pairPow]
  | succ p ih => rw [pairPow, pairVal_mul, ih, pow_succ]

def rawCoefficient (p s : ℕ) (z w : ℚ × ℚ) : ℚ × ℚ :=
  pairMul (pairDivNat z (period p s)) (pairPow (pairDivNat w s) p)

theorem rawCoefficient_val (p s : ℕ) (z w : ℚ × ℚ) :
    pairVal (rawCoefficient p s z w) = pairVal z / (period p s : ℂ) * (pairVal w / (s : ℂ)) ^ p := by
  rw [rawCoefficient, pairVal_mul, pairVal_divNat, pairVal_pow, pairVal_divNat]

def roundedCoefficient (p s : ℕ) (z w : ℚ × ℚ) : ℚ × ℚ :=
  rounded (p + 2) (rawCoefficient p s z w)

theorem roundedCoefficient_grid (p s : ℕ) (z w : ℚ × ℚ) :
    ∃ u v : ℤ, roundedCoefficient p s z w =
      ((u : ℚ) / 2 ^ (p + 2), (v : ℚ) / 2 ^ (p + 2)) :=
  rounded_grid _ _

theorem roundedCoefficient_error {p s B : ℕ} {a k : ℤ} {z w : ℚ × ℚ}
    (hp : 8 ≤ p) (hs : 0 < s) (hB : B ≤ p * s)
    (hz : ‖pairVal z - ∑ j ∈ range B, wave (period p s) (-k) (a + j)‖ ≤ (1 / 2 : ℝ) ^ (2 * p))
    (hw : ‖pairVal w - ∑ j ∈ range s, wave (period p s) (-k) j‖ ≤ (1 / 2 : ℝ) ^ (2 * p)) :
    ‖pairVal (roundedCoefficient p s z w) - coefficient (period p s) p s B a k‖ ≤ (1 / 2 : ℝ) ^ p := by
  apply coefficient_error hp hs hB hz hw
  rw [roundedCoefficient, ← rawCoefficient_val]
  refine (rounded_error (p + 2) (rawCoefficient p s z w)).trans ?_
  rw [pow_succ _ (p + 1)]
  linarith

end Correlation.Window
