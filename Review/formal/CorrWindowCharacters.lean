import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Centered finite Fourier characters

One representative is used for every frequency, with the positive Nyquist
frequency included and its negative excluded. The period need not be dyadic.
-/

noncomputable section
namespace Correlation.Window

set_option autoImplicit false
open Finset Complex
open scoped Real

/-- The integer representatives in `(-P/2, P/2]` for either parity of `P`. -/
def frequencies (P : ℕ) : Finset ℤ := Ioc (↑(P / 2) - (P : ℤ)) ↑(P / 2)

theorem mem_frequencies {P : ℕ} {k : ℤ} :
    k ∈ frequencies P ↔ -(P : ℤ) < 2 * k ∧ 2 * k ≤ (P : ℤ) := by
  rw [frequencies, mem_Ioc]
  omega

theorem card_frequencies (P : ℕ) : (frequencies P).card = P := by
  rw [frequencies, Int.card_Ioc]
  omega

theorem centered_abs {P : ℕ} {k : ℤ} (hk : k ∈ frequencies P) :
    2 * k.natAbs ≤ P := by
  rw [mem_frequencies] at hk
  omega

theorem centered_gap {P : ℕ} {k l : ℤ} (hk : k ∈ frequencies P) (hl : l ∈ frequencies P) :
    (k - l).natAbs < P := by
  rw [mem_frequencies] at hk hl
  omega

/-- Positive Fourier sign. -/
def wave (P : ℕ) (k x : ℤ) : ℂ := exp (I * ((2 * π * k * x / P : ℝ) : ℂ))

theorem wave_norm (P : ℕ) (k x : ℤ) : ‖wave P k x‖ = 1 := by
  rw [wave, mul_comm, norm_exp_ofReal_mul_I]

theorem wave_swap (P : ℕ) (k x : ℤ) : wave P k x = wave P x k := by
  unfold wave
  rw [mul_right_comm (2 * π) (k : ℝ) (x : ℝ)]

theorem wave_add (P : ℕ) (k x y : ℤ) :
    wave P k (x + y) = wave P k x * wave P k y := by
  unfold wave
  rw [← exp_add]
  push_cast
  congr 1
  ring

theorem wave_sub (P : ℕ) (k x y : ℤ) :
    wave P k (x - y) = wave P k x * wave P (-k) y := by
  unfold wave
  rw [← exp_add]
  push_cast
  congr 1
  ring

theorem wave_diff (P : ℕ) (k l x : ℤ) :
    wave P k x * wave P (-l) x = wave P (k - l) x := by
  unfold wave
  rw [← exp_add]
  push_cast
  congr 1
  ring

theorem wave_nat (P : ℕ) (k : ℤ) (n : ℕ) : wave P k n = wave P k 1 ^ n := by
  unfold wave
  rw [← exp_nat_mul]
  push_cast
  congr 1
  ring

theorem wave_unit (P : ℕ) (k : ℤ) :
    wave P k 1 = exp ((k : ℂ) / P * (2 * π * I)) := by
  unfold wave
  push_cast
  congr 1
  ring

theorem wave_period {P : ℕ} (hP : 0 < P) (k : ℤ) : wave P k 1 ^ P = 1 := by
  have h : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  rw [wave_unit, ← exp_nat_mul, ← mul_assoc, mul_div_cancel₀ _ h,
    exp_int_mul_two_pi_mul_I]

theorem wave_unit_eq_one {P : ℕ} (hP : 0 < P) (k : ℤ) :
    wave P k 1 = 1 ↔ (P : ℤ) ∣ k := by
  have h : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hπ : (2 * π * I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  rw [wave_unit, exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    have eq := (div_eq_iff h).mp (mul_right_cancel₀ hπ hm)
    refine ⟨m, ?_⟩
    rw [mul_comm]
    exact_mod_cast eq
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast
    field_simp

theorem sum_wave_range {P : ℕ} (hP : 0 < P) (k a : ℤ) :
    (∑ j ∈ range P, wave P k (a + j)) =
      if (P : ℤ) ∣ k then (P : ℂ) else 0 := by
  simp_rw [wave_add, wave_nat, ← mul_sum]
  by_cases hd : (P : ℤ) ∣ k
  · have hz : wave P k a = 1 := by
      have eq : wave P k a = wave P (k * a) 1 := by
        simp only [wave, Int.cast_one, Int.cast_mul, mul_one, mul_assoc]
      rw [eq, wave_unit_eq_one hP]
      exact dvd_mul_of_dvd_left hd a
    simp [hd, hz, (wave_unit_eq_one hP k).mpr hd]
  · have ne := (wave_unit_eq_one hP k).not.mpr hd
    rw [ite_eq_right hd, geom_sum_eq ne, wave_period hP, sub_self, zero_div, mul_zero]

theorem sum_wave_small {P : ℕ} (hP : 0 < P) {k : ℤ} (hk : k.natAbs < P) (a : ℤ) :
    (∑ j ∈ range P, wave P k (a + j)) = if k = 0 then (P : ℂ) else 0 := by
  rw [sum_wave_range hP]
  have iff : (P : ℤ) ∣ k ↔ k = 0 :=
    ⟨fun h => Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by simpa), by rintro rfl; simp⟩
  simp only [iff]

theorem sum_centered_small {P : ℕ} (hP : 0 < P) {x : ℤ} (hx : x.natAbs < P) :
    (∑ k ∈ frequencies P, wave P k x) = if x = 0 then (P : ℂ) else 0 := by
  let a : ℤ := ↑(P / 2) - (P : ℤ) + 1
  rw [← sum_wave_small hP hx a]
  symm
  refine sum_bij' (fun j _ => a + j) (fun k _ => (k - a).toNat) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_range] at hj
    rw [frequencies, mem_Ioc]
    dsimp [a]
    omega
  · intro k hk
    rw [frequencies, mem_Ioc] at hk
    rw [mem_range]
    dsimp [a]
    omega
  · intro j _
    omega
  · intro k hk
    rw [frequencies, mem_Ioc] at hk
    dsimp [a]
    omega
  · intro j _
    exact wave_swap _ _ _

end Correlation.Window
end
