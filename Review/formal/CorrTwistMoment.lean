import Review.formal.CorrTwistGrid

/-!
# Endpoints and one-bit recurrences for the restricted correlation
-/

namespace Correlation.Twist
set_option autoImplicit false
open Finset Complex
open scoped ComplexConjugate

variable {d : ℕ} {m r b : Fin d → ℕ} {s : Finset (Fin d → ℤ)}

/-- Distinct points of the summation set have distinct grid residues. -/
def Separates (m : Fin d → ℕ) (s : Finset (Fin d → ℤ)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, (∀ i, (2 : ℤ) ^ m i ∣ x i - y i) → x = y

theorem separates_of_small
    (h : ∀ x ∈ s, ∀ y ∈ s, ∀ i, (x i - y i).natAbs < (2 : ℕ) ^ m i) :
    Separates m s := by
  intro x hx y hy e
  funext i
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (e i)
    (by simpa using h x hx y hy i))

theorem separates_of_box (a : Fin d → ℤ)
    (h : ∀ x ∈ s, ∀ i, a i ≤ x i ∧ x i < a i + (2 : ℤ) ^ m i) :
    Separates m s := by
  apply separates_of_small
  intro x hx y hy i
  have h₁ := h x hx i
  have h₂ := h y hy i
  have he : (2 : ℤ) ^ m i = ↑((2 : ℕ) ^ m i) := by push_cast; rfl
  rw [he] at h₁ h₂
  omega

/-- Initial moment, when no bits have been fixed. -/
theorem correlation_initial (hs : Separates m s) (w : (Fin d → ℤ) → ℂ) :
    correlation m s w 0 0 = ↑(∑ x ∈ s, ‖w x‖ ^ 2) := by
  rw [correlation, ofReal_sum]
  apply sum_congr rfl
  intro x hx
  rw [sum_eq_single_of_mem x hx]
  · simp [character, turn, mul_conj, Complex.sq_norm]
  · intro y hy hne
    apply ite_eq_right
    intro h
    exact hne (hs x hx y hy (by simpa using h)).symm

theorem one_le_initial (hs : Separates m s) {w : (Fin d → ℤ) → ℂ}
    (hw : ∃ x ∈ s, ‖w x‖ = 1) :
    1 ≤ (correlation m s w 0 0).re := by
  rw [correlation_initial hs, ofReal_re]
  obtain ⟨x, hx, he⟩ := hw
  have h := single_le_sum (f := fun y => ‖w y‖ ^ 2)
    (fun _ _ => sq_nonneg _) hx
  simpa [he] using h

/-- Parseval lower bound over the entire product grid. -/
theorem one_le_average (hs : Separates m s) {w : (Fin d → ℤ) → ℂ}
    (hw : ∃ x ∈ s, ‖w x‖ = 1) :
    1 ≤ (∑ a : High m 0, ‖amplitude m s w (fill m 0 0 a)‖ ^ 2) /
      (Fintype.card (High m 0) : ℝ) := by
  have hv : (0 : Fin d → ℕ) ≤ m := fun i => Nat.zero_le (m i)
  have h := one_le_initial hs hw
  rwa [← conditional_mean hv, ofReal_re] at h

/-- Final moment, when all bits have been fixed. -/
theorem correlation_final (m : Fin d → ℕ) (s : Finset (Fin d → ℤ))
    (w : (Fin d → ℤ) → ℂ) (b : Fin d → ℕ) :
    correlation m s w m b = ↑(‖amplitude m s w b‖ ^ 2) := by
  rw [Complex.sq_norm, ← mul_conj]
  simp only [amplitude, map_sum, sum_mul, mul_sum, correlation,
    Nat.sub_self, pow_zero, one_dvd, implies_true, ite_true]
  rw [sum_comm]

/-- Number of fixed bits after visiting axis `i`. -/
def advance (r : Fin d → ℕ) (i : Fin d) : Fin d → ℕ :=
  Function.update r i (r i + 1)

/-- Set the new bit of coordinate `i`. Leaving it unset preserves `b`. -/
def setBit (r b : Fin d → ℕ) (i : Fin d) : Fin d → ℕ :=
  Function.update b i (b i + 2 ^ r i)

theorem fits_children (hb : Fits r b) (i : Fin d) :
    Fits (advance r i) b ∧ Fits (advance r i) (setBit r b i) := by
  constructor <;> intro j <;> by_cases h : j = i
  · subst j
    simp only [advance, Function.update_self, pow_succ]
    have := hb i
    omega
  · simpa [advance, h] using hb j
  · subst j
    simp only [advance, setBit, Function.update_self, pow_succ]
    have := hb i
    omega
  · simpa [advance, setBit, h] using hb j

theorem kernel_split {i : Fin d} (hi : r i < m i) (b : Fin d → ℕ) (x y : Fin d → ℤ) :
    kernel m (advance r i) b x y + kernel m (advance r i) (setBit r b i) x y =
      2 * kernel m r b x y := by
  let p (r' b' : Fin d → ℕ) (j : Fin d) :=
    factor (m j) (r' j) (b' j) (x j - y j)
  have eq₀ : ∏ j ∈ univ.erase i, p (advance r i) b j = ∏ j ∈ univ.erase i, p r b j := by
    apply prod_congr rfl
    intro j hj
    simp [p, advance, (mem_erase.mp hj).1]
  have eq₁ : ∏ j ∈ univ.erase i, p (advance r i) (setBit r b i) j =
      ∏ j ∈ univ.erase i, p r b j := by
    apply prod_congr rfl
    intro j hj
    simp [p, advance, setBit, (mem_erase.mp hj).1]
  rw [kernel, kernel, kernel, ← mul_prod_erase _ (p (advance r i) b) (mem_univ i),
    ← mul_prod_erase _ (p (advance r i) (setBit r b i)) (mem_univ i),
    ← mul_prod_erase _ (p r b) (mem_univ i), eq₀, eq₁, ← add_mul, ← mul_assoc]
  simp only [p, advance, setBit, Function.update_self, factor_split hi]

/-- The two child correlations add up to twice their parent's correlation. -/
theorem correlation_split {i : Fin d} (hi : r i < m i) (b : Fin d → ℕ)
    (s : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℂ) :
    correlation m s w (advance r i) b + correlation m s w (advance r i) (setBit r b i) =
      2 * correlation m s w r b := by
  simp only [correlation_eq, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [← mul_add, kernel_split hi, mul_left_comm]

end Correlation.Twist
