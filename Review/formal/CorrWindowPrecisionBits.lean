import Review.formal.CorrWindowRounding

/-!
# Sizes of the reduced components of a rounded rational pair

These are direct bounds for the actual numerator and denominator stored by
the rationals, allowing common factors of two to be cancelled.
-/

namespace Correlation.Window

set_option autoImplicit false
open Finset

theorem roundedCoord_den (n : ℕ) (x : ℚ) : (roundedCoord n x).den ∣ 2 ^ n := by
  have hd := Rat.den_dvd (round (x * 2 ^ n)) ((2 : ℤ) ^ n)
  rw [Rat.divInt_eq_div, Int.cast_pow, Int.cast_ofNat] at hd
  unfold roundedCoord
  exact_mod_cast hd

theorem rounded_den (n : ℕ) (z : ℚ × ℚ) :
    (rounded n z).1.den ∣ 2 ^ n ∧ (rounded n z).2.den ∣ 2 ^ n :=
  ⟨roundedCoord_den n z.1, roundedCoord_den n z.2⟩

theorem rat_num_bound {q : ℚ} {n m : ℕ} (hden : q.den ∣ 2 ^ n) (hq : |(q : ℝ)| ≤ 2 ^ m) :
    q.num.natAbs ≤ 2 ^ (m + n) := by
  have hpos : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hd : (q.den : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.le_of_dvd (by positivity) hden
  have he : (q.num : ℝ) = (q : ℝ) * (q.den : ℝ) := by
    apply (div_eq_iff hpos.ne').mp
    have h := congrArg (fun t : ℚ => (t : ℝ)) (Rat.num_div_den q)
    push_cast at h
    exact h
  have hu : (q.num.natAbs : ℝ) ≤ 2 ^ (m + n) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, he, abs_mul,
      abs_of_pos hpos, pow_add]
    exact mul_le_mul hq hd hpos.le (by positivity)
  exact_mod_cast hu

theorem rounded_numerators {m n : ℕ} {z : ℚ × ℚ} (hz : ‖pairVal (rounded n z)‖ ≤ 2 ^ m) :
    (rounded n z).1.num.natAbs ≤ 2 ^ (m + n) ∧
    (rounded n z).2.num.natAbs ≤ 2 ^ (m + n) := by
  have hd := rounded_den n z
  exact ⟨rat_num_bound hd.1 ((Complex.abs_re_le_norm _).trans hz),
    rat_num_bound hd.2 ((Complex.abs_im_le_norm _).trans hz)⟩

/-- An input with norm at most `2^m` can gain at most one integral bit.
The reduced denominator still divides the grid denominator. -/
theorem rounded_size (n : ℕ) {m : ℕ} {z : ℚ × ℚ} (hz : ‖pairVal z‖ ≤ 2 ^ m) :
    ((rounded n z).1.den ∣ 2 ^ n ∧ (rounded n z).2.den ∣ 2 ^ n) ∧
    (rounded n z).1.num.natAbs ≤ 2 ^ (m + 1 + n) ∧
    (rounded n z).2.num.natAbs ≤ 2 ^ (m + 1 + n) := by
  refine ⟨rounded_den n z, rounded_numerators (m := m + 1) ?_⟩
  refine (norm_le_norm_sub_add _ (pairVal z)).trans
    ((add_le_add (rounded_error_sharp n z) hz).trans ?_)
  have h₁ : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h₂ : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  rw [pow_succ]
  linarith

theorem roundedCoefficient_norm {p s B : ℕ} {a k : ℤ} {z w : ℚ × ℚ}
    (hp : 8 ≤ p) (hs : 0 < s) (hB : B ≤ p * s)
    (hz : ‖pairVal z - ∑ j ∈ range B, wave (period p s) (-k) (a + j)‖ ≤ (1 / 2 : ℝ) ^ (2 * p))
    (hw : ‖pairVal w - ∑ j ∈ range s, wave (period p s) (-k) j‖ ≤ (1 / 2 : ℝ) ^ (2 * p)) :
    ‖pairVal (roundedCoefficient p s z w)‖ ≤ 2 := by
  have hP := period_pos (show 0 < p by omega) hs
  have hb : B ≤ period p s := (Nat.le_add_left B _).trans (period_width hB)
  refine (norm_le_norm_sub_add _ (coefficient (period p s) p s B a k)).trans
    ((add_le_add (roundedCoefficient_error hp hs hB hz hw) (coefficient_bound hP hs hb p a k)).trans ?_)
  have h₁ : (1 / 2 : ℝ) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem roundedCoefficient_size {p s B : ℕ} {a k : ℤ} {z w : ℚ × ℚ}
    (hp : 8 ≤ p) (hs : 0 < s) (hB : B ≤ p * s)
    (hz : ‖pairVal z - ∑ j ∈ range B, wave (period p s) (-k) (a + j)‖ ≤ (1 / 2 : ℝ) ^ (2 * p))
    (hw : ‖pairVal w - ∑ j ∈ range s, wave (period p s) (-k) j‖ ≤ (1 / 2 : ℝ) ^ (2 * p)) :
    let r := roundedCoefficient p s z w
    (r.1.den ∣ 2 ^ (p + 2) ∧ r.2.den ∣ 2 ^ (p + 2)) ∧
    r.1.num.natAbs ≤ 2 ^ (p + 3) ∧ r.2.num.natAbs ≤ 2 ^ (p + 3) := by
  have h := roundedCoefficient_norm hp hs hB hz hw
  refine ⟨rounded_den (p + 2) (rawCoefficient p s z w), ?_⟩
  rw [show p + 3 = 1 + (p + 2) by omega]
  exact rounded_numerators (m := 1) (by rw [pow_one]; exact h)

end Correlation.Window
