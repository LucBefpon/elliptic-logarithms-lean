import Review.formal.PoissonPivot

/-!
A uniform error bound for the integer Gaussian grid, independent of the
real center. This is the quantitative cancellation used by the real
dyadic decomposition of sharp intervals.
-/
namespace ECDLP.Poisson

open scoped Real
open Complex

private theorem geometric {y : ℝ} (hy : 0 < y) (hl : y < 1) :
    HasSum (fun n : ℤ => y ^ n.natAbs) ((1-y)⁻¹ + y * (1-y)⁻¹) := by
  have u := hasSum_geometric_of_lt_one hy.le hl
  apply HasSum.of_nat_of_neg_add_one
  · simpa using u
  · have eq (n : ℕ) : ((-((n : ℤ)+1)).natAbs) = n+1 := by omega
    simpa only [eq, pow_succ'] using u.mul_left y

/-- An arbitrary unit twist does not enlarge the geometric tail bound. -/
theorem twist {y : ℝ} (hy : 0 < y) (hl : y < 1) (f : ℤ → ℂ)
    (base : f 0 = 1) (bd : ∀ z, ‖f z‖ ≤ y ^ z.natAbs) :
    ‖(∑' n, f n) - 1‖ ≤ 2*y/(1-y) := by
  have g := geometric hy hl
  have hf : Summable (fun n => ‖f n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bd g.summable
  have hd := (summable_norm_iff.mp hf).hasSum.sub (hasSum_ite_eq (0 : ℤ) (1 : ℂ))
  have gd := g.sub (hasSum_ite_eq (0 : ℤ) (1 : ℝ))
  have term (z : ℤ) :
      ‖f z - (if z=0 then 1 else 0)‖ ≤ y ^ z.natAbs - (if z=0 then 1 else 0) := by
    by_cases e : z=0
    · simp [e,base]
    · simpa [e] using bd z
  rw [← hd.tsum_eq]
  refine (norm_tsum_le_tsum_norm hd.summable.norm).trans ?_
  refine (hd.summable.norm.tsum_le_tsum term gd.summable).trans ?_
  rw [gd.tsum_eq]
  have h : 0 < 1-y := by linarith
  field_simp
  linarith

noncomputable def gauss (s a : ℝ) (n : ℤ) : ℝ :=
  Real.exp (-π * (((n : ℝ) - a)/s)^2)

/-- Scalar Poisson summation with a real displacement, normalized so the
constant Fourier coefficient is one. -/
theorem normalized {s : ℝ} (hs : 0 < s) (a : ℝ) :
    (((∑' n : ℤ, gauss s a n) / s : ℝ) : ℂ) =
    ∑' n : ℤ, exp (-π * (s:ℂ)^2 * n^2 - 2*π*I*a*n) := by
  let h := (s^2)⁻¹
  have hp : 0 < h := by unfold h; positivity
  have root : (h : ℂ) ^ (1/2 : ℂ) = (s:ℂ)⁻¹ := by
    have e : h ^ (1/2 : ℝ) = s⁻¹ := by
      rw [←Real.sqrt_eq_rpow, show h=(s^2)⁻¹ from rfl, Real.sqrt_inv, Real.sqrt_sq hs.le]
    simpa [ofReal_cpow hp.le] using congrArg Complex.ofReal e
  have snz : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have src (n : ℤ) : (gauss s a n : ℂ) = term (h:ℂ) 0 a 0 0 n := by
    unfold gauss term h
    push_cast
    congr 1
    ring
  have dst (n : ℤ) :
      term (1/(h:ℂ)) (-I*0/(h:ℂ)) 0 (-a) (0-0^2/(h:ℂ)+2*I*a*0) n =
      exp (-π * (s:ℂ)^2 * n^2 - 2*π*I*a*n) := by
    simp [term,h]
    congr 1
    ring
  rw [ofReal_div, ofReal_tsum]
  simp_rw [src]
  rw [pivot (by simpa using hp : 0 < (h:ℂ).re), root]
  simp_rw [dst]
  field_simp

theorem grid_error {s : ℝ} (hs : 0 < s) (a : ℝ) :
    |(∑' n : ℤ, gauss s a n) / s - 1| ≤
      2 * Real.exp (-π * s^2) / (1 - Real.exp (-π * s^2)) := by
  let y := Real.exp (-π*s^2)
  have hy : 0 < y := Real.exp_pos _
  have hl : y < 1 := Real.exp_lt_one_iff.mpr (by
    have := Real.pi_pos
    exact mul_neg_of_neg_of_pos (by linarith) (by positivity))
  rw [←Real.norm_eq_abs, ←Complex.norm_real, ofReal_sub, normalized hs, ofReal_one]
  apply twist hy hl
  · simp
  intro z
  rw [norm_exp]
  have eq : (-π * (s:ℂ)^2 * z^2 - 2*π*I*a*z).re = -π * s^2 * (z:ℝ)^2 := by
    simp [sq, mul_assoc]
  rw [eq]
  have eq2 : (z:ℝ)^2 = (z.natAbs:ℝ)^2 := by simp
  rw [eq2, show y=Real.exp (-π*s^2) from rfl, ←Real.exp_nat_mul, Real.exp_le_exp]
  have bd : (z.natAbs : ℝ) ≤ (z.natAbs:ℝ)^2 := by
    exact_mod_cast (show z.natAbs ≤ z.natAbs^2 by rw [sq]; exact z.natAbs.le_mul_self)
  rw [mul_comm (z.natAbs:ℝ)]
  exact mul_le_mul_of_nonpos_left bd (by nlinarith [Real.pi_pos, sq_nonneg s])

end ECDLP.Poisson
