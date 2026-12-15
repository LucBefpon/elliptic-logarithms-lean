import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Tactic

/-!
One coordinate of the centered Gaussian. The complex cross term r includes
all the fixed coordinates. In particular r is not assumed real. The leading
root is selected for this pivot only.
-/

namespace ECDLP.Poisson

open Complex
open scoped Real

/-- The terms outside the pivot coordinate have exponent s.
Write n-a for the coordinate, b for the frequency in turns and r for the
off-diagonal entry of the complex Hessian paired with the other variables. -/
noncomputable def term (h r a b s n : ℂ) :=
  exp (-π * (h * (n-a)^2 + 2*r*(n-a) + s) + 2*π*I*b*(n-a))

/-- Fourier inversion exchanges center and frequency, with a sign. -/
theorem pivot {h : ℂ} (pos : 0 < h.re) (r a b s : ℂ) :
    (∑' n : ℤ, term h r a b s n) =
      (1 / h^(1/2 : ℂ)) *
        ∑' n : ℤ, term (1/h) (-I*r/h) b (-a) (s-r^2/h+2*I*a*b) n := by
  have nz : h ≠ 0 := by intro e; simp [e] at pos
  let B := h*a-r+I*b
  let C := -π * (h*a^2-2*r*a+s) - 2*π*I*b*a
  have src (n : ℤ) : term h r a b s n =
      exp C * exp (-π * h * n^2 + 2*π*B*n) := by
    unfold term B C
    rw [← Complex.exp_add]
    congr 1
    ring
  have dst (n : ℤ) :
      term (1/h) (-I*r/h) b (-a) (s-r^2/h+2*I*a*b) n =
        exp C * exp (-π / h * (n + I * B)^2) := by
    unfold term B C
    rw [← Complex.exp_add]
    congr 1
    rw [mul_add I, ← mul_assoc I I, Complex.I_mul_I]
    field_simp
    ring_nf
    simp [I_sq]
    ring
  simp_rw [src, dst, tsum_mul_left]
  rw [Complex.tsum_exp_neg_quadratic pos B, mul_left_comm]

/-- Scalar check of the Schur complement. No conjugation in the square. -/
theorem pivot_decay (x y u v t : ℝ) (hx : 0 < x) :
    (t - ((u+v*I : ℂ)^2 / (x+y*I))).re =
      t - u^2/x + (v-y*u/x)^2 / (x+y^2/x) := by
  have den : 0 < x^2+y^2 := by positivity
  have norm : normSq (x+y*I : ℂ) = x^2+y^2 := by
    simp [normSq_apply, sq]
  rw [sub_re, div_re, norm]
  simp [sq]
  have den' : 0 < x*x+y*y := by nlinarith
  field_simp
  ring

end ECDLP.Poisson
