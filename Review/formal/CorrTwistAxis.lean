import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic characters with low bits prescribed

A single coordinate has denominator `2^m`, low `r` bits `b` and free high
part `a`. Summing its character over that high part gives a divisibility
condition on the integer argument, without a size or sign restriction.
-/

namespace Correlation.Twist
set_option autoImplicit false
open Finset Complex
open scoped Real ComplexConjugate

/-- Character at frequency `a / M`. -/
noncomputable def turn (z : ℤ) (M a : ℕ) : ℂ :=
  exp ((a : ℂ) * ((z : ℂ) / M * (2 * π * I)))

theorem turn_inner (z w : ℤ) (M a : ℕ) :
    turn z M a * conj (turn w M a) = turn (z - w) M a := by
  unfold turn
  rw [← exp_conj, ← exp_add]
  congr 1
  simp only [map_mul, map_div₀, map_intCast, conj_I, conj_ofReal, conj_natCast,
    map_ofNat, Int.cast_sub]
  ring

/-- A complete character sum detects arbitrary multiples of the period. -/
theorem turn_sum {M : ℕ} (hM : 0 < M) (z : ℤ) :
    ∑ a : Fin M, turn z M a.val = if (M : ℤ) ∣ z then (M : ℂ) else 0 := by
  have nz : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  by_cases h : (M : ℤ) ∣ z
  · rw [ite_eq_left h]
    obtain ⟨k, rfl⟩ := h
    have e : ((M : ℂ) * k) / M = k := by
      field_simp
    simp [turn, exp_nat_mul, e, exp_int_mul_two_pi_mul_I]
  rw [ite_eq_right h, Fin.sum_univ_eq_sum_range (turn z M)]
  have tn : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  have neq : exp ((z : ℂ) / M * (2 * π * I)) ≠ 1 := by
    intro bad
    obtain ⟨k, hk⟩ := exp_eq_one_iff.mp bad
    have he := (div_eq_iff nz).mp (mul_right_cancel₀ tn hk)
    have ze : z = k * (M : ℤ) := by exact_mod_cast he
    exact h ⟨k, ze.trans (mul_comm _ _)⟩
  simp only [turn, exp_nat_mul]
  rw [geom_sum_eq neq, ← exp_nat_mul,
    show (M : ℂ) * ((z : ℂ) / M * (2 * π * I)) = (z : ℂ) * (2 * π * I) by field_simp,
    exp_int_mul_two_pi_mul_I, sub_self, zero_div]

/-- Conditional character mean with `r` low bits fixed. -/
noncomputable def factor (m r b : ℕ) (z : ℤ) : ℂ :=
  if (2 : ℤ) ^ (m - r) ∣ z then turn z (2 ^ m) b else 0

theorem turn_low {m r : ℕ} (hr : r ≤ m) (b a : ℕ) (z : ℤ) :
    turn z (2 ^ m) (b + 2 ^ r * a) =
      turn z (2 ^ m) b * turn z (2 ^ (m - r)) a := by
  unfold turn
  rw [← exp_add]
  congr 1
  push_cast
  rw [← pow_mul_pow_sub (2 : ℂ) hr]
  field_simp

theorem factor_sum {m r : ℕ} (hr : r ≤ m) (b : ℕ) (z : ℤ) :
    ∑ a : Fin (2 ^ (m - r)), turn z (2 ^ m) (b + 2 ^ r * a.val) =
      (2 : ℂ) ^ (m - r) * factor m r b z := by
  simp_rw [turn_low hr]
  rw [← mul_sum, turn_sum (by positivity)]
  unfold factor
  push_cast
  split <;> simp [mul_comm]

private theorem sum_even_odd (f : ℕ → ℂ) (n : ℕ) :
    ∑ a ∈ range (2 * n), f a =
      (∑ a ∈ range n, f (2 * a)) + ∑ a ∈ range n, f (2 * a + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    ring

/-- The next bit splits the current mean into two equally weighted means. -/
theorem factor_split {m r : ℕ} (hr : r < m) (b : ℕ) (z : ℤ) :
    factor m (r + 1) b z + factor m (r + 1) (b + 2 ^ r) z =
      2 * factor m r b z := by
  let n := m - (r + 1)
  have he : m - r = n + 1 := by unfold n; omega
  have aux (s : ℕ) (hs : s ≤ m) (c : ℕ) :
      ∑ a ∈ range (2 ^ (m - s)), turn z (2 ^ m) (c + 2 ^ s * a) =
        (2 : ℂ) ^ (m - s) * factor m s c z := by
    rw [← Fin.sum_univ_eq_sum_range (fun a => turn z (2 ^ m) (c + 2 ^ s * a))]
    exact factor_sum hs c z
  apply mul_left_cancel₀ (show (2 : ℂ) ^ (m - (r + 1)) ≠ 0 from pow_ne_zero _ (by norm_num))
  rw [mul_add, ← aux _ hr, ← aux _ hr,
    show (2 : ℂ) ^ (m - (r + 1)) * (2 * factor m r b z) =
      2 ^ (m - r) * factor m r b z by rw [he, pow_succ, mul_assoc],
    ← aux _ hr.le, he, pow_succ' (2 : ℕ) n, sum_even_odd]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro a _
    rw [pow_succ, mul_assoc]
  · apply sum_congr rfl
    intro a _
    apply congrArg (turn z (2 ^ m))
    rw [pow_succ]
    ring

end Correlation.Twist
