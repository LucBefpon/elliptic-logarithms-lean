import Review.formal.CorrWindowDyadic
import Mathlib.Data.Nat.Log

/-!
# A finite family of signed targets for one sharp interval

The outer option represents the coarse mask. The two Boolean choices give
the positive left and negative right endpoints. All coefficients share the
denominator `2^p`.
-/

noncomputable section
namespace Correlation.Window

set_option autoImplicit false
open Finset

abbrev Index (p B : ℕ) := Option (Fin (Nat.clog 2 B) × Fin p × Bool)

theorem index_card (p B : ℕ) : Fintype.card (Index p B) = 1 + 2 * p * Nat.clog 2 B := by
  simp [Index]
  ring

structure Target where
  depth : ℕ
  length : ℕ
  origin : ℤ
  numerator : ℤ

def Target.scale (t : Target) : ℕ := 2 ^ t.depth

def Target.factor (t : Target) (p : ℕ) : ℝ := (t.numerator : ℝ) / 2 ^ p

def Target.value (t : Target) (p : ℕ) (x : ℤ) : ℝ :=
  t.factor p * mask p t.scale t.length t.origin x

def target (p B : ℕ) (a : ℤ) : Index p B → Target
  | none => ⟨Nat.clog 2 B, B, a, 2 ^ p⟩
  | some (r, j, left) =>
      ⟨r.val, (j.val + 1) * 2 ^ r.val, if left then a else a + B,
        if left then ↑(p.choose (j.val + 1)) else -↑(p.choose (j.val + 1))⟩

theorem target_depth {p B : ℕ} (a : ℤ) (i : Index p B) :
    (target p B a i).depth ≤ Nat.clog 2 B := by
  rcases i with _ | ⟨r, j, b⟩
  · exact le_rfl
  · exact r.isLt.le

theorem target_scale {p B : ℕ} (a : ℤ) (i : Index p B) :
    0 < (target p B a i).scale ∧ (target p B a i).scale ≤ 2 ^ Nat.clog 2 B := by
  unfold Target.scale
  exact ⟨by positivity, Nat.pow_le_pow_right (by decide) (target_depth a i)⟩

theorem target_length {p B : ℕ} (hp : 0 < p) (hB : 0 < B) (a : ℤ) (i : Index p B) :
    0 < (target p B a i).length ∧ (target p B a i).length ≤ p * (target p B a i).scale := by
  rcases i with _ | ⟨r, j, b⟩
  · exact ⟨hB, (Nat.le_pow_clog (by decide : 1 < 2) B).trans (Nat.le_mul_of_pos_left _ hp)⟩
  · simp only [target, Target.scale]
    exact ⟨by positivity, Nat.mul_le_mul_right _ j.isLt⟩

theorem target_numerator {p B : ℕ} (a : ℤ) (i : Index p B) :
    (target p B a i).numerator.natAbs ≤ 2 ^ p := by
  rcases i with _ | ⟨r, j, b⟩
  · simp [target]
  · cases b <;> simp [target, Nat.choose_le_two_pow]

theorem target_factor {p B : ℕ} (a : ℤ) (i : Index p B) :
    |(target p B a i).factor p| ≤ 1 := by
  rw [Target.factor, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ p),
    div_le_iff₀ (by positivity), one_mul, ← Int.cast_abs, ← Int.natCast_natAbs]
  exact_mod_cast target_numerator a i

/-- This uses precisely the terms indexed above, with their signs and common
denominator. It also holds when `B = 0` or `p = 0`. -/
theorem sharp_targets (p B : ℕ) (a x : ℤ) :
    sharp B a x = ∑ i : Index p B, (target p B a i).value p x := by
  rw [sharp_expansion p (Nat.clog 2 B), Fintype.sum_option]
  simp only [sum_range, Fintype.sum_prod_type, Fintype.sum_bool,
    Target.value, target, Target.factor, Target.scale, weight, Bool.false_eq_true,
    ↓reduceIte, Int.cast_neg, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
  rw [div_self (by positivity : (2 : ℝ) ^ p ≠ 0), one_mul]
  congr 1
  refine sum_congr rfl fun r _ => sum_congr rfl fun j _ => ?_
  ring

end Correlation.Window
end
