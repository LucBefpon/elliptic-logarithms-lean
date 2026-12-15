import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Compact masks on the integers

Each convolution averages over a finite interval. Lengths and orders are natural
numbers, origins and evaluation points are arbitrary integers. The length of the
interval being smoothed need not be bounded by the scale.
-/

noncomputable section
namespace Correlation.Window

set_option autoImplicit false
open Finset

/-- Indicator of the half-open integer interval starting at `a` of length `B`. -/
def sharp (B : ℕ) (a x : ℤ) : ℝ := if a ≤ x ∧ x < a + B then 1 else 0

/-- The convolution of `sharp B a` with `p` copies of the uniform mask on `[0,s)`. -/
def mask : ℕ → ℕ → ℕ → ℤ → ℤ → ℝ
  | 0, _, B, a, x => sharp B a x
  | p + 1, s, B, a, x => (∑ i ∈ range s, mask p s B a (x - i)) / s

theorem mask_one (p B : ℕ) (a x : ℤ) : mask p 1 B a x = sharp B a x := by
  induction p with
  | zero => rfl
  | succ p ih => simp [mask, ih]

theorem mask_empty (p s : ℕ) (a x : ℤ) : mask p s 0 a x = 0 := by
  induction p generalizing x with
  | zero => simp [mask, sharp]
  | succ p ih => simp [mask, ih]

theorem mask_translate (p s B : ℕ) (a b x : ℤ) :
    mask p s B a (x - b) = mask p s B (a + b) x := by
  induction p generalizing x with
  | zero =>
    simp only [mask, sharp]
    congr 1
    exact propext (by omega)
  | succ p ih =>
    rw [mask, mask]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [sub_right_comm, ih]

theorem mask_mem (p s B : ℕ) (a x : ℤ) : mask p s B a x ∈ Set.Icc 0 1 := by
  induction p generalizing x with
  | zero => simp only [mask, sharp]; split <;> simp
  | succ p ih =>
    rw [mask]
    refine ⟨div_nonneg (sum_nonneg fun i _ => (ih (x - i)).1) (by positivity), ?_⟩
    by_cases hs : s = 0
    · simp [hs]
    have hpos : 0 < (s : ℝ) := by positivity
    rw [div_le_iff₀ hpos, one_mul]
    simpa using sum_le_sum (s := range s) (fun i _ => (ih (x - i)).2)

/-- Sharp upper bound on the support, including the order zero case. -/
theorem mask_support {p s B : ℕ} {a x : ℤ} (h : mask p s B a x ≠ 0) :
    a ≤ x ∧ x < a + ↑(p * (s - 1)) + B := by
  induction p generalizing x with
  | zero =>
    simp only [mask, sharp] at h
    split at h
    · simpa
    · contradiction
  | succ p ih =>
    rw [mask] at h
    have nz : ∑ i ∈ range s, mask p s B a (x - i) ≠ 0 :=
      fun he => h (by rw [he, zero_div])
    obtain ⟨i, hi, hi'⟩ := exists_ne_zero_of_sum_ne_zero nz
    have := ih hi'
    rw [mem_range] at hi
    rw [Nat.succ_mul, Int.natCast_add]
    omega

/-- All admissible sums of offsets occur, including both ends. -/
theorem mask_pos_iff {p s B : ℕ} {a x : ℤ} (hs : 0 < s) (hB : 0 < B) :
    0 < mask p s B a x ↔ a ≤ x ∧ x < a + ↑(p * (s - 1)) + B := by
  refine ⟨fun h => mask_support h.ne', ?_⟩
  induction p generalizing x with
  | zero =>
    simp only [zero_mul, Int.natCast_zero, add_zero, mask, sharp]
    intro hx
    simp [hx]
  | succ p ih =>
    rw [Nat.succ_mul, Int.natCast_add]
    intro hx
    rw [mask]
    refine div_pos (sum_pos' (fun i _ => (mask_mem p s B a (x - i)).1) ?_) (by positivity)
    refine ⟨min (x - a).toNat (s - 1), mem_range.mpr (by omega), ih ?_⟩
    omega

theorem mask_compact {p s B : ℕ} {a x : ℤ} (hB : B ≤ p * s) (h : mask p s B a x ≠ 0) :
    a ≤ x ∧ x < a + ↑(2 * p * s) := by
  have hw := Nat.mul_le_mul_left p (Nat.sub_le s 1)
  have hx := mask_support h
  rw [mul_assoc]
  omega

/-- Every summand in the convolution equals one throughout the plateau. -/
theorem mask_plateau {p s B : ℕ} {a x : ℤ} (hs : 0 < s)
    (hl : a + ↑(p * (s - 1)) ≤ x) (hr : x < a + B) : mask p s B a x = 1 := by
  induction p generalizing x with
  | zero => simp [mask, sharp, show a ≤ x by omega, hr]
  | succ p ih =>
    rw [Nat.succ_mul, Int.natCast_add] at hl
    have eq : ∀ i ∈ range s, mask p s B a (x - i) = 1 := by
      intro i hi
      rw [mem_range] at hi
      exact ih (by omega) (by omega)
    rw [mask, sum_congr rfl eq]
    simp [hs.ne']

theorem reference_plateau {p s : ℕ} (hp : 0 < p) (hs : 0 < s) :
    mask p s (if s = 1 then 1 else p * s) 0 ↑(p * (s - 1)) = 1 := by
  apply mask_plateau hs (by simp)
  split
  · subst s; simp
  · have : p * (s - 1) < p * s := Nat.mul_lt_mul_of_pos_left (by omega) hp
    omega

/-- Exchanging the two lengths leaves the same difference at the endpoints,
even when the intervals are disjoint or either one is empty. -/
theorem mask_endpoints (p s B j : ℕ) (a x : ℤ) :
    mask p s B a x - mask p s B (a + j) x =
      mask p s j a x - mask p s j (a + B) x := by
  induction p generalizing x with
  | zero =>
    simp only [mask, sharp]
    split_ifs <;> first | omega | norm_num
  | succ p ih =>
    simp only [mask, ← sub_div, ← sum_sub_distrib, ih]

end Correlation.Window
end
