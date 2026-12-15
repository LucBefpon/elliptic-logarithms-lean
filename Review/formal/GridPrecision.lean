import Review.formal.GridSparse

/-!
Explicit parameters. The functions of n in this file have polynomial
value, including the scale, the two window sizes and the number of levels.
No search over the box length enters the sparse representation.
-/
namespace ECDLP.Poisson
open Finset Real

def width (n : ℕ) := 256*(n+1)^2
def levels (n : ℕ) := 20+6*n
def guard (n : ℕ) := 32*(n+1)^2

theorem width_lower (n : ℕ) : 8 ≤ width n := by unfold width; have : 0<(n+1)^2 := (by positivity); omega

noncomputable def scheme (n : ℕ) : Scale where
  k := width n
  R := √3*(width n)/2
  L := 2*(width n:ℤ)^2
  large := by exact_mod_cast width_lower n
  lower := by
    have q : 1 ≤ √3 := Real.le_sqrt (by norm_num) (by norm_num) |>.mpr (by norm_num)
    nlinarith [(Nat.cast_nonneg (α:=ℝ) (width n))]
  square := by
    have h : (√3)^2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
    rw [div_pow,mul_pow,h]
    ring
  wide := by
    push_cast
    have u : √3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    nlinarith [mul_le_mul_of_nonneg_right u (sq_nonneg (width n:ℝ))]

theorem width_upper (n : ℕ) : width n ≤ 2^(8+2*n) := by
  rw [width,pow_add,mul_comm 2 n,pow_mul]
  exact Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left Nat.lt_two_pow_self 2)

theorem fine_enough (n : ℕ) {B : ℤ} (h : B ≤ 2^n) :
    2*(scheme n).k^2*(B:ℝ) ≤ (2:ℝ)^(levels n) := by
  change 2*(width n:ℝ)^2*(B:ℝ) ≤ _
  have up : (B:ℝ) ≤ 2^n := by exact_mod_cast h
  calc
    _ ≤ 2*((width n:ℝ)^2)*2^n := by gcongr
    _ ≤ 2*((2:ℝ)^(8+2*n))^2*2^n := by
      have w : (width n:ℝ) ≤ 2^(8+2*n) := by exact_mod_cast width_upper n
      gcongr
    _ = 2^(1+(8+2*n)*2+n) := by rw [pow_add _ (1+(8+2*n)*2),pow_add _ 1,pow_mul _ (8+2*n),pow_one]
    _ ≤ _ := by exact pow_le_pow_right₀ (by norm_num) (by unfold levels; omega)

theorem exponential (n : ℕ) : exp (-(n:ℝ)) ≤ 1/(2:ℝ)^n := by
  rw [exp_neg, one_div, ←mul_one (n:ℝ), exp_nat_mul]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _)

theorem margin (n : ℕ) : 9 + 2*levels n + guard n ≤ width n := by
  unfold levels guard width
  nlinarith

theorem error_budget (n : ℕ) {B : ℤ} (b : 0<B) (h : B ≤ 2^n) :
    256*((levels n:ℝ)+1) * ((B:ℝ)+2^(levels n)) * exp (-(scheme n).k) ≤
      1/(2:ℝ)^(guard n) := by
  have ln : n ≤ levels n := by unfold levels; omega
  have up : (B:ℝ) ≤ 2^(levels n) := by
    exact_mod_cast h.trans (pow_le_pow_right₀ (by decide) ln)
  have add : (levels n:ℝ)+1 ≤ 2^(levels n) := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=levels n) : levels n + 1 ≤ _)
  have bp : 0 < (B:ℝ) := by exact_mod_cast b
  have ex : exp (-(scheme n).k) ≤ 1/(2:ℝ)^(width n) := exponential _
  calc
    _ ≤ 256*(2:ℝ)^(levels n) * (2^(levels n)+2^(levels n)) * (1/(2:ℝ)^(width n)) :=
      by gcongr
    _ = (2:ℝ)^(9+2*levels n) / 2^(width n) := by
      rw [pow_add,mul_comm 2 (levels n),pow_mul]
      ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ←pow_add]
      exact pow_le_pow_right₀ (by norm_num) (margin n)

theorem interval (n : ℕ) (a : ℤ) {B : ℤ} (b : 0<B) (h : B ≤ 2^n) (T : Finset ℤ) :
    ∑ x ∈ T, |indicator a B x - (scheme n).sparse a B (levels n) x| ≤
      1/(2:ℝ)^(guard n) :=
  ((scheme n).sparse_error a b (levels n) (fine_enough n h) T).trans (error_budget n b h)

theorem terms (n : ℕ) :
    1 + (∑ i ∈ range (levels n), (band (2^i) (scheme n).L).card) ≤
    1 + levels n * (8*(width n)^2) := by
  refine ((scheme n).term_count _).trans ?_
  have h : (scheme n).L.toNat = 2 * (width n)^2 := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (scheme n).lp]
    simp [scheme]
  rw [h]
  exact le_of_eq (by ring)

end ECDLP.Poisson
