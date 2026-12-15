import Review.formal.Parameters
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
From the integer width to real asymptotic expressions. Constants are
deliberately loose. All logarithms in real-valued expressions are natural.
-/
namespace ECDLP.Parameters
set_option autoImplicit false

theorem log_two_lower : (1:ℝ)/2 ≤ Real.log 2 := by
  have u := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at u
  linarith

theorem bits_real {b : ℕ} (h : 2 ≤ b) : (bits b : ℝ) ≤ 4 * Real.log b := by
  have pos : b ≠ 0 := by omega
  have p : (2:ℝ) ≤ b := by exact_mod_cast h
  have u : (2:ℝ)^b.log2 ≤ b := by
    exact_mod_cast (Nat.le_log2 pos).mp (le_refl b.log2)
  have g := Real.log_le_log (by positivity) u
  rw [Real.log_pow] at g
  have l := log_two_lower.trans (Real.log_le_log (by norm_num) p)
  have y := mul_le_mul_of_nonneg_left log_two_lower (Nat.cast_nonneg (α:=ℝ) b.log2)
  unfold bits
  push_cast
  linarith

theorem width_real {b : ℕ} (h : 2 ≤ b) :
    (width b : ℝ) ≤ 4 * Real.sqrt ((b:ℝ) * Real.log b) := by
  have m : (width b : ℝ) * width b ≤ 4 * ((b:ℝ) * bits b) := by
    exact_mod_cast high (b:=b) (by omega)
  have u := mul_le_mul_of_nonneg_left (bits_real h) (Nat.cast_nonneg (α:=ℝ) b)
  have p := mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (Real.log_natCast_nonneg b)
  have z := Real.sq_sqrt p
  have y := Real.sqrt_nonneg ((b:ℝ)*Real.log b)
  nlinarith [Nat.cast_nonneg (α:=ℝ) (width b)]

theorem clock_real {b C t : ℕ} (h : 2 ≤ b) (u : t ≤ 2^(C*width b)) :
    (t:ℝ) ≤ (2:ℝ) ^ ((4:ℝ) * C * Real.sqrt ((b:ℝ) * Real.log b)) := by
  have g : (t:ℝ) ≤ (2:ℝ)^(C*width b) := by exact_mod_cast u
  refine g.trans ?_
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left (width_real h) (Nat.cast_nonneg (α:=ℝ) C)]

theorem two_le_bits {n : ℕ} (h : 2 ≤ n) : 2 ≤ bits n :=
  Nat.succ_le_succ ((Nat.le_log2 (by omega : n≠0)).mpr (by simpa using h))

theorem width_card {q : ℕ} (h : 16 ≤ q) :
    (width (bits q) : ℝ) ≤ 16 * Real.sqrt (Real.log q * Real.log (Real.log q)) := by
  have p : (2:ℝ)^4 ≤ q := by norm_num; exact_mod_cast h
  have g := Real.log_le_log (by positivity) p
  rw [Real.log_pow] at g
  norm_num at g
  have l : 2 ≤ Real.log q := by linarith [log_two_lower]
  have z := Real.log_le_log (by norm_num : (0:ℝ)<2) l
  have a : 2 ≤ q := by omega
  have y := two_le_bits a
  have v := bits_real a
  have r := Real.log_le_log (by exact_mod_cast (by omega : 0 < bits q)) v
  have d : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num
  rw [Real.log_mul (by norm_num) (by linarith),d] at r
  have e : Real.log (bits q) ≤ 4 * Real.log (Real.log q) := by linarith [log_two_lower]
  have u := mul_le_mul v e (Real.log_natCast_nonneg _) (by linarith : 0 ≤ 4 * Real.log q)
  have m : 0 ≤ Real.log q * Real.log (Real.log q) :=
    mul_nonneg (by linarith) (by linarith [log_two_lower])
  have t : (bits q:ℝ)*Real.log (bits q) ≤
      (4*Real.sqrt (Real.log q*Real.log (Real.log q)))^2 := by
    rw [mul_pow,Real.sq_sqrt m]
    linarith
  have k := Real.sqrt_le_sqrt t
  rw [Real.sqrt_sq (by positivity)] at k
  exact (width_real y).trans (by linarith)

theorem clock_card {q C t : ℕ} (h : 16 ≤ q) (u : t ≤ 2^(C*width (bits q))) :
    (t:ℝ) ≤ Real.exp (16 * C * Real.sqrt (Real.log q * Real.log (Real.log q))) := by
  have g : (t:ℝ) ≤ (2:ℝ)^(C*width (bits q)) := by exact_mod_cast u
  refine g.trans ?_
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
  have v := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have a := mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) (C*width (bits q)))
  have b := mul_le_mul_of_nonneg_left (width_card h) (Nat.cast_nonneg (α:=ℝ) C)
  push_cast at *
  linarith

end ECDLP.Parameters
