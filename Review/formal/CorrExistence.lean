import Review.formal.CorrCount

/-!
# Consistency of the finite numerical hypothesis

For every precision the exact values can be rounded to rational pairs.
This witness is mathematical only. It supplies no efficient algorithm.
-/
noncomputable section
namespace Correlation.Reduction
set_option autoImplicit false

def rationalApprox (n : ℕ) (x : ℝ) : ℚ :=
  (round (x*(2:ℝ)^n) : ℚ) / 2^n

theorem rationalApprox_bound (n : ℕ) (x : ℝ) :
    |x - (rationalApprox n x : ℝ)| ≤ (1/2:ℝ)^(n+1) := by
  unfold rationalApprox
  push_cast
  rw [← mul_div_cancel_right₀ x (show (2:ℝ)^n ≠ 0 by positivity)] at *
  simp only [div_mul_cancel₀ _ (show (2:ℝ)^n ≠ 0 by positivity)]
  rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^n)]
  refine (div_le_div_of_nonneg_right (abs_sub_round _) (by positivity)).trans_eq ?_
  rw [pow_succ,one_div_pow]
  ring

def complexApprox (n : ℕ) (z : ℂ) : Cq :=
  (rationalApprox n z.re, rationalApprox n z.im)

theorem complexApprox_bound (n : ℕ) (z : ℂ) :
    ‖z - Window.pairVal (complexApprox n z)‖ ≤ (1/2:ℝ)^n := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  refine (add_le_add (rationalApprox_bound n z.re) (rationalApprox_bound n z.im)).trans ?_
  rw [pow_succ]
  linarith

theorem oracle_exists (d p : ℕ) : Nonempty (Oracle d p) := by
  refine ⟨⟨fun U V M => complexApprox (20*(8*p)) (Polar.rawQuery U V M), ?_⟩⟩
  intro _ _ _ _ _ _ _ _
  exact complexApprox_bound _ _

#print axioms oracle_exists

end Correlation.Reduction
end
