import Review.formal.GridMass

/-!
Gaussian estimates used at every dyadic scale. The error parameter is
deliberately conservative. A second Gaussian with twice the width absorbs
the tail in a summable way, uniformly in the center.
-/
namespace ECDLP.Poisson
open Finset Real

noncomputable def bell (v : ℝ) := exp (-π*v^2)

theorem bell_pos (v : ℝ) : 0 < bell v := exp_pos _

theorem bell_even (v : ℝ) : bell (-v) = bell v := by simp [bell]

theorem bell_le (v : ℝ) : bell v ≤ 1 := by
  rw [bell, exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) (sq_nonneg v)

theorem bell_half (v : ℝ) : bell v ≤ bell (v/2) := by
  unfold bell
  rw [Real.exp_le_exp]
  apply mul_le_mul_of_nonpos_left _ (by linarith [Real.pi_pos])
  nlinarith [sq_nonneg v]

theorem bell_mono {r s : ℝ} (hr : 0 < r) (h : r ≤ s) (v : ℝ) :
    bell (v/r) ≤ bell (v/s) := by
  rw [bell, bell, exp_le_exp, div_pow, div_pow]
  apply mul_le_mul_of_nonpos_left _ (by linarith [Real.pi_pos])
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr)

theorem bell_cut {k v w : ℝ} (hk : 8 ≤ k) (far : k^2 ≤ v^2 + w^2) :
    bell v * bell w ≤ exp (-k) * bell (v/2) * bell (w/2) := by
  unfold bell
  rw [←exp_add, ←exp_add, ←exp_add, exp_le_exp]
  have e := mul_le_mul_of_nonneg_left far Real.pi_pos.le
  have u := mul_le_mul_of_nonneg_right Real.two_le_pi (sq_nonneg k)
  nlinarith

theorem bell_cut_one {k v : ℝ} (hk : 8 ≤ k) (far : k ≤ |v|) :
    bell v ≤ exp (-k) * bell (v/2) := by
  have f := pow_le_pow_left₀ (show 0 ≤ k by linarith) far 2
  rw [sq_abs] at f
  simpa [bell] using (bell_cut (v:=v) (w:=0) hk (by simpa))

theorem exp_small {k : ℝ} (hk : 8 ≤ k) : exp (-k) ≤ 1/9 := by
  rw [exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp k])

theorem grid_small {k s : ℝ} (hk : 8 ≤ k) (hs : k/2 ≤ s) (a : ℝ) :
    |(∑' n : ℤ, gauss s a n)/s - 1| ≤ 4 * exp (-k) := by
  have pos : 0<s := by linarith
  refine (grid_error pos a).trans ?_
  have w : exp (-π*s^2) ≤ exp (-k) := by
    rw [exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right Real.two_le_pi (sq_nonneg s)]
  have u := exp_small hk
  rw [div_le_iff₀ (by linarith : 0 < 1-exp (-π*s^2))]
  nlinarith [mul_le_mul_of_nonneg_left (w.trans u) (exp_pos (-k)).le]

theorem grid_summable {s : ℝ} (hs : 4 ≤ s) (a : ℝ) : Summable (gauss s a) := by
  by_contra bad
  have err := grid_small (k:=8) (by norm_num) (by linarith : 8/2 ≤ s) a
  rw [tsum_eq_zero_of_not_summable bad, zero_div, zero_sub, abs_neg, abs_one] at err
  linarith [exp_small (k:=8) (by norm_num)]

theorem mass {s : ℝ} (hs : 4 ≤ s) (a : ℝ) :
    (∑' n : ℤ, gauss s a n) ≤ 2 * s := by
  have err := (abs_sub_le_iff.mp (grid_small (k:=8) (by norm_num)
    (by linarith : 8/2 ≤ s) a)).1
  rw [←div_le_iff₀ (by linarith : 0<s)]
  linarith [exp_small (k:=8) (by norm_num)]

theorem finite_mass {s : ℝ} (hs : 0 < s) (a : ℝ) (T : Finset ℤ) :
    (∑ n ∈ T, gauss s a n) ≤ 2 * (s+4) := by
  refine le_trans (b:=∑ n ∈ T, gauss (s+4) a n)
    (sum_le_sum (fun n _ => bell_mono hs (by linarith) ((n:ℝ)-a))) ?_
  exact ((grid_summable (by linarith : 4≤s+4) a).sum_le_tsum T
    (fun _ _ => (exp_pos _).le)).trans (mass (by linarith) _)

theorem finite_mass_bell {s : ℝ} (hs : 0 < s) (a : ℝ) (T : Finset ℤ) :
    (∑ n ∈ T, bell (((n:ℝ)-a)/s)) ≤ 2 * (s+4) := finite_mass hs a T

/-- A truncated grid replacing a Gaussian of normalized coordinate v.
The distance assumption is only on omitted samples, in the product metric. -/
theorem restricted_grid {k s a v : ℝ} (hk : 8 ≤ k) (hs : k/2 ≤ s)
    (J : Finset ℤ)
    (far : ∀ n : ℤ, n ∉ J → k^2 ≤ v^2 + (((n:ℝ)-a)/s)^2) :
    |bell v - ∑ n ∈ J, bell v * bell (((n:ℝ)-a)/s) / s| ≤
      8 * exp (-k) * bell (v/2) := by
  have pos : 0<s := by linarith
  have hv := bell_pos v
  have wu := bell_pos (v/2)
  have hu := exp_pos (-k)
  have sm := grid_summable (by linarith : 4 ≤ s) a
  have sm2 := grid_summable (by linarith : 4 ≤ 2*s) a
  let f := fun n : ℤ => if n ∈ J then bell v * gauss s a n else 0
  have finite : HasSum f (∑ n ∈ J, bell v * gauss s a n) := by
    have u : HasSum f (∑ n ∈ J, f n) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => by simp [f,hn])
    convert u using 1
    exact sum_congr rfl (fun n hn => by simp [f, hn])
  have up := hasSum_le (f:=f) (g:=fun n => bell v * gauss s a n)
    (fun n => by
      dsimp only [f]
      split
      · exact le_rfl
      · exact mul_nonneg hv.le (exp_pos _).le)
    finite (sm.hasSum.mul_left _)
  have dw := hasSum_le (f:=fun n => bell v * gauss s a n)
    (g:=fun n => f n + exp (-k) * bell (v/2) * gauss (2*s) a n)
    (fun n => by
      dsimp only [f]
      split
      · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (exp_pos _).le)
      · rename_i hn
        rw [zero_add]
        change bell v * bell (((n:ℝ)-a)/s) ≤ _ * bell (((n:ℝ)-a)/(2*s))
        rw [show ((n:ℝ)-a)/(2*s) = (((n:ℝ)-a)/s)/2 by ring]
        exact bell_cut hk (far _ hn))
    (sm.hasSum.mul_left _) (finite.add (sm2.hasSum.mul_left _))
  have bound := mul_le_mul_of_nonneg_left (mass (by linarith : 4 ≤ 2*s) a)
    (show 0 ≤ exp (-k)*bell (v/2) by positivity)
  have err := mul_le_mul_of_nonneg_left (grid_small hk hs a) hv.le
  rw [←abs_of_pos hv, ←abs_mul] at err
  rw [abs_of_pos hv, mul_sub, mul_one] at err
  have err2 := mul_le_mul_of_nonneg_right (bell_half v) (show 0 ≤ 4*exp (-k) by positivity)
  change |bell v - ∑ n ∈ J, bell v * gauss s a n / s| ≤ _
  rw [←sum_div]
  rw [abs_sub_le_iff] at err ⊢
  constructor
  · have b := (div_le_div_of_nonneg_right dw pos.le)
    rw [add_div, mul_div_assoc (bell v), mul_div_assoc (exp (-k)*bell (v/2))] at b
    have bd := (div_le_div_of_nonneg_right bound pos.le)
    rw [mul_div_assoc, show exp (-k)*bell (v/2)*(2*(2*s))/s = 4*exp (-k)*bell (v/2)
      by field_simp; ring] at bd
    linarith
  · have b := div_le_div_of_nonneg_right up pos.le
    rw [mul_div_assoc] at b
    linarith [mul_pos hu wu]

end ECDLP.Poisson
