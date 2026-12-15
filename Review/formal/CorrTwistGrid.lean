import Review.formal.CorrTwistAxis

/-!
# Conditional second moments of finite twisted sums

Coordinates can have different bit widths. The grid of high parts
parametrizes the low-bit class exactly, including widths zero.
-/

namespace Correlation.Twist
set_option autoImplicit false
open Finset Complex
open scoped Real ComplexConjugate

variable {d : ℕ}

/-- Each coordinate of `b` uses at most the specified number of bits. -/
def Fits (r b : Fin d → ℕ) : Prop := ∀ i, b i < 2 ^ r i

/-- The still free high bits, after prescribing `r i` low bits on axis `i`. -/
abbrev High (m r : Fin d → ℕ) := ∀ i, Fin (2 ^ (m i - r i))

def fill (m r b : Fin d → ℕ) (a : High m r) : Fin d → ℕ :=
  fun i => b i + 2 ^ r i * (a i).val

theorem fill_spec {m r b : Fin d → ℕ} (hr : r ≤ m) (hb : Fits r b) (a : High m r) :
    Fits m (fill m r b a) ∧ ∀ i, fill m r b a i % (2 ^ r i) = b i := by
  constructor
  · intro i
    have bound := Nat.mul_le_mul_left (2 ^ r i) (a i).isLt
    rw [pow_mul_pow_sub _ (hr i)] at bound
    unfold fill
    apply lt_of_lt_of_le _ bound
    rw [Nat.mul_succ]
    have := hb i
    omega
  · intro i
    rw [fill, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hb i)]

theorem fill_injective (m r b : Fin d → ℕ) : Function.Injective (fill m r b) := by
  intro a c e
  funext i
  apply Fin.ext
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ r i)
    (Nat.add_left_cancel (congrFun e i))

theorem fill_iff {m r b k : Fin d → ℕ} (hr : r ≤ m) (hb : Fits r b) :
    (∃! a : High m r, fill m r b a = k) ↔
      Fits m k ∧ ∀ i, k i % (2 ^ r i) = b i := by
  constructor
  · rintro ⟨a, rfl, _⟩
    exact fill_spec hr hb a
  · rintro ⟨hk, he⟩
    let a : High m r := fun i => ⟨k i / (2 ^ r i), Nat.div_lt_of_lt_mul
      (by rw [pow_mul_pow_sub _ (hr i)]; exact hk i)⟩
    have ha : fill m r b a = k := by
      funext i
      rw [fill, ← he i]
      exact Nat.mod_add_div _ _
    exact ⟨a, ha, fun a' h => fill_injective m r b (h.trans ha.symm)⟩

/-- Product of characters at the rational twist `k i / 2 ^ m i`. -/
noncomputable def character (m k : Fin d → ℕ) (x : Fin d → ℤ) : ℂ :=
  ∏ i, turn (x i) (2 ^ m i) (k i)

theorem character_eq (m k : Fin d → ℕ) (x : Fin d → ℤ) :
    character m k x =
      exp (2 * π * I * ↑(∑ i, (((k i : ℚ) / 2 ^ m i : ℚ) : ℝ) * (x i : ℝ))) := by
  unfold character turn
  rw [ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  apply prod_congr rfl
  intro i _
  congr 1
  push_cast
  ring

/-- The fixed quadratic phase can be absorbed into the complex weights. -/
noncomputable def amplitude (m : Fin d → ℕ) (s : Finset (Fin d → ℤ))
    (w : (Fin d → ℤ) → ℂ) (k : Fin d → ℕ) : ℂ :=
  ∑ x ∈ s, w x * character m k x

/-- The correlation is restricted coordinatewise on the *differences*. -/
noncomputable def correlation (m : Fin d → ℕ) (s : Finset (Fin d → ℤ))
    (w : (Fin d → ℤ) → ℂ) (r b : Fin d → ℕ) : ℂ :=
  ∑ x ∈ s, ∑ y ∈ s,
    if ∀ i, (2 : ℤ) ^ (m i - r i) ∣ x i - y i then
      (w x * character m b x) * conj (w y * character m b y)
    else 0

noncomputable def kernel (m r b : Fin d → ℕ) (x y : Fin d → ℤ) : ℂ :=
  ∏ i, factor (m i) (r i) (b i) (x i - y i)

theorem correlation_eq (m : Fin d → ℕ) (s : Finset (Fin d → ℤ))
    (w : (Fin d → ℤ) → ℂ) (r b : Fin d → ℕ) :
    correlation m s w r b =
      ∑ x ∈ s, ∑ y ∈ s, w x * conj (w y) * kernel m r b x y := by
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  unfold kernel factor
  rw [Fintype.prod_ite_zero]
  split
  · simp only [character, map_mul, map_prod, ← turn_inner, prod_mul_distrib]
    ring
  · rw [mul_zero]

theorem kernel_sum {m r : Fin d → ℕ} (hr : r ≤ m) (b : Fin d → ℕ)
    (x y : Fin d → ℤ) :
    ∑ a : High m r, character m (fill m r b a) x * conj (character m (fill m r b a) y) =
      (Fintype.card (High m r) : ℂ) * kernel m r b x y := by
  simp only [character, map_prod, ← prod_mul_distrib, turn_inner, fill]
  rw [← Fintype.prod_sum (fun i (a : Fin (2 ^ (m i - r i))) =>
    turn (x i - y i) (2 ^ m i) (b i + 2 ^ r i * a.val))]
  simp_rw [fun i => factor_sum (hr i)]
  simp [High, Fintype.card_pi, kernel, prod_mul_distrib]

/-- Unnormalized second moment avoiding any inverse-cardinality convention. -/
theorem sum_sq {m r : Fin d → ℕ} (hr : r ≤ m) (b : Fin d → ℕ)
    (s : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℂ) :
    ↑(∑ a : High m r, ‖amplitude m s w (fill m r b a)‖ ^ 2) =
      (Fintype.card (High m r) : ℂ) * correlation m s w r b := by
  have sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [mul_conj, Complex.sq_norm]
  simp only [ofReal_sum, sq, amplitude, map_sum, map_mul]
  calc
    _ = ∑ x ∈ s, ∑ y ∈ s, (w x * conj (w y)) * ∑ a : High m r,
          character m (fill m r b a) x * conj (character m (fill m r b a) y) := by
      simp only [sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro a _
      ring
    _ = _ := by
      rw [correlation_eq]
      simp only [kernel_sum hr, mul_sum]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      ring

/-- Conditional second moment over all completions equals the restricted
correlation as a complex number, so its imaginary part is zero. -/
theorem conditional_mean {m r : Fin d → ℕ} (hr : r ≤ m) (b : Fin d → ℕ)
    (s : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℂ) :
    ↑((∑ a : High m r, ‖amplitude m s w (fill m r b a)‖ ^ 2) /
        (Fintype.card (High m r) : ℝ)) = correlation m s w r b := by
  have : Nonempty (High m r) := ⟨fun _ => ⟨0, by positivity⟩⟩
  have hc : (Fintype.card (High m r) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [ofReal_div, ofReal_natCast, sum_sq hr, mul_div_cancel_left₀ _ hc]

end Correlation.Twist
