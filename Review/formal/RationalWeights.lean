import Review.formal.RationalTerm
import Review.formal.DyadicStream
import Review.formal.QuadraticMixture

/-!
# Computing the coefficients of the boundary corrections
All tests against exponentially long intervals are comparisons of two
integers. Only the short local window is constructed.
-/
namespace ECDLP.Numerics.Boundary
set_option autoImplicit false
open ECDLP.Poisson DLog.Exponentials DLog.Constants DLog.Precision
open Complex Finset

def variance (n : ℕ) : ℚ := 3*(width n:ℚ)^2/4

def distance (n : ℕ) (r s : ℤ) := ((r:ℚ)-s/2)^2/variance n

theorem var_pos (n : ℕ) : 0 < variance n := by
  have t : 0 < width n := (by have := width_lower n;omega)
  unfold variance
  positivity

theorem var_eq (n : ℕ) : (variance n:ℝ) = (scheme n).R^2 := by
  rw [variance]
  push_cast
  have u := (scheme n).square
  change 4*(scheme n).R^2 = 3*(width n:ℝ)^2 at u
  linarith

theorem sigma (n : ℕ) : Real.sqrt (variance n:ℝ) = (scheme n).R := by
  rw [var_eq,Real.sqrt_sq (scheme n).rp.le]

theorem distance_nonneg (n : ℕ) (r s : ℤ) : 0 ≤ distance n r s :=
  div_nonneg (sq_nonneg _) (var_pos n).le

theorem distance_eq (n : ℕ) (r s : ℤ) :
    (distance n r s:ℝ) = (((r:ℝ)-s/2)/(scheme n).R)^2 := by
  rw [distance,div_pow,Rat.cast_div,var_eq]
  push_cast
  rfl

def kernel (n : ℕ) (r s : ℤ) (t : ℕ) :=
  gaussian (distance n r s) (t+2) * invSqrtApprox (variance n) (t+2)

theorem kernel_error (n : ℕ) (r s : ℤ) (t : ℕ) :
    |(scheme n).weight r s - (kernel n r s t:ℝ)| ≤ eps t := by
  have h := distance_nonneg n r s
  have u : ‖(↑(Real.exp (-Real.pi*(distance n r s:ℝ))):ℂ)‖ ≤ 1 := by
    rw [norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (by exact_mod_cast h)
  have v : ‖(↑((Real.sqrt (variance n:ℝ))⁻¹):ℂ)‖ ≤ 1 := by
    rw [norm_real,Real.norm_eq_abs,sigma,abs_of_pos (inv_pos.mpr (scheme n).rp)]
    exact inv_le_one_of_one_le₀ (by linarith [(scheme n).large,(scheme n).lower])
  have e := small_product u v (gaussian_complex_error h (t+2)) (invSqrt_complex_error (var_pos n) _)
  rw [Scale.weight,bell,←distance_eq,kernel,div_eq_mul_inv,←sigma,Rat.cast_mul]
  simpa only [←ofReal_ratCast,←ofReal_mul,←ofReal_sub,norm_real,Real.norm_eq_abs] using e

def windowSize (n : ℕ) := 2*(width n:ℤ)^2

def nearby (n : ℕ) (m s : ℤ) :=
  let L := windowSize n
  (Icc (s/2-L) (s/2+L)).filter (fun r => 0 ≤ r ∧ r < m ∧ 2*r-L ≤ s ∧ s < 2*r+L)

theorem nearby_eq (n : ℕ) (m s : ℤ) :
    nearby n m s = localRange m (scheme n).L s := by
  ext r
  unfold nearby
  dsimp only
  rw [mem_filter, localRange,mem_filter]
  simp only [windowSize,line,window,mem_Ico,and_assoc,scheme]

def guardBits (n : ℕ) := Parameters.bits (2*(windowSize n).toNat+1)

def delta (n : ℕ) (m s : ℤ) (t : ℕ) : ℚ :=
  (if 0 ≤ s ∧ s < 2*m then 1 else 0) - ∑ r ∈ nearby n m s, kernel n r s (guardBits n+t)

theorem delta_error (n : ℕ) (m s : ℤ) (t : ℕ) :
    |(scheme n).delta m s - (delta n m s t:ℝ)| ≤ eps t := by
  have h : (localRange m (scheme n).L s).card ≤ 2^guardBits n :=
    (local_card ..).trans ((Nat.le_succ _).trans (Parameters.floor _))
  rw [Scale.delta,delta,nearby_eq]
  simp only [line,mem_Ico,Rat.cast_sub,apply_ite Rat.cast,Rat.cast_one,Rat.cast_zero,
    Rat.cast_sum,sub_sub_sub_cancel_left]
  rw [abs_sub_comm]
  exact Stream.sum_error _ _ _ h (fun i _ => kernel_error _ _ _ _) le_rfl

def coefficient (n : ℕ) (t : ℕ) : Atom → ℚ
  | none => 1/(width n:ℚ)
  | some ⟨j,s⟩ => delta n (2^j) s t / (width n:ℚ)

theorem coefficient_error (n t : ℕ) (a : Atom) :
    |amplitude n a - (coefficient n t a:ℝ)| ≤ eps t := by
  rcases a with _|⟨j,s⟩
  · simp [amplitude,coefficient,scheme,(eps_pos _).le]
  · rw [amplitude,coefficient,Rat.cast_div,Rat.cast_natCast]
    change |(scheme n).delta _ _/(width n:ℝ) - _| ≤ _
    rw [←sub_div,abs_div]
    exact (div_le_self (abs_nonneg _) (by
      rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ width n)]
      exact_mod_cast (by have := width_lower n;omega : 1 ≤ width n))).trans (delta_error ..)

def multiplier {d : ℕ} (n : ℕ) (x : Fin d → Atom) (t : ℕ) :=
  ∏ i, coefficient n (t+2*d) (x i)

theorem multiplier_error {d : ℕ} (n : ℕ) (x : Fin d → Atom) (t : ℕ) :
    ‖Quadratic.weight n x - (multiplier n x t:ℂ)‖ ≤ eps t := by
  rw [Quadratic.weight,multiplier,Complex.ofReal_prod,Rat.cast_prod]
  apply unit_prod
  · intro i
    simpa [Real.norm_eq_abs] using amplitude_le n (x i)
  · intro i
    rw [Fintype.card_fin,←ofReal_ratCast,←ofReal_sub,norm_real,Real.norm_eq_abs]
    exact coefficient_error .. 

end ECDLP.Numerics.Boundary
