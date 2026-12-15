import Review.formal.CorrTwistGreedy
import Mathlib.Data.Nat.Log

/-!
# Nonvanishing twists for reference sums

The length bound uses the product of the enclosing periods, so no
enumeration of the full grid is required by the selection routine.
-/

namespace Correlation.Twist
set_option autoImplicit false
open Finset Complex
open scoped Real

variable {d : ℕ} {m : Fin d → ℕ} {s : Finset (Fin d → ℤ)}
  {w : (Fin d → ℤ) → ℂ} {e : Estimate d}

/-- The rational error budget in the finite reduction. -/
def tolerance (R : ℕ) : ℚ := 1 / 2 ^ (10 * R)

theorem tolerance_pos (R : ℕ) : 0 < (tolerance R : ℝ) := by
  unfold tolerance
  positivity

theorem tolerance_bound (R : ℕ) :
    2 * (R : ℝ) * (tolerance R : ℝ) ≤ 1 / 4 := by
  by_cases h : R = 0
  · simp [h]
  have h₁ : 8 * R ≤ 2 ^ (10 * R) := calc
    _ ≤ 8 * 2 ^ R := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2 ^ (3 + R) := by rw [pow_add]; norm_num
    _ ≤ 2 ^ (10 * R) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : 8 * (R : ℝ) ≤ 2 ^ (10 * R) := by exact_mod_cast h₁
  unfold tolerance
  push_cast
  field_simp
  linarith

/-- Rounding the exact real means down on one dyadic mesh witnesses
consistency of the estimator hypothesis. This gives no evaluation cost. -/
theorem exists_accurate (m : Fin d → ℕ) (s : Finset (Fin d → ℤ))
    (w : (Fin d → ℤ) → ℂ) (R : ℕ) :
    ∃ e, Accurate m s w (tolerance R) e := by
  let D : ℝ := 2 ^ (10 * R)
  have hD : 0 < D := by unfold D; positivity
  have aux (x : ℝ) : |((⌊x * D⌋ : ℚ) / 2 ^ (10 * R) : ℚ) - x| ≤ (tolerance R : ℝ) := by
    unfold tolerance
    push_cast
    change |(⌊x * D⌋ : ℝ) / D - x| ≤ 1 / D
    rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add, div_le_iff₀ hD,
      add_mul, div_mul_cancel₀ _ hD.ne', ← add_div, le_div_iff₀ hD]
    exact ⟨by linarith [Int.floor_le (x * D)], by linarith [Int.lt_floor_add_one (x * D)]⟩
  exact ⟨fun r b => (⌊(correlation m s w r b).re * D⌋ : ℚ) / 2 ^ (10 * R),
    fun _ _ _ _ => aux _⟩

theorem select_lower {ε : ℝ} (he : Accurate m s w ε e)
    (hs : Separates m s) (hw : ∃ x ∈ s, ‖w x‖ = 1) :
    1 - (∑ i, m i : ℕ) * ε ≤ ‖amplitude m s w (select m e).1‖ ^ 2 := by
  have h := one_le_initial hs hw
  rw [correlation_initial hs, ofReal_re] at h
  exact sub_le_iff_le_add.mpr (h.trans (select_spec he hs).2.2)

/-- The `3/4` threshold uses the paper's tolerance, even for a zero-bit grid. -/
theorem select_nonvanishing {R : ℕ} (hR : (∑ i, m i) ≤ R)
    (he : Accurate m s w (tolerance R) e) (hs : Separates m s)
    (hw : ∃ x ∈ s, ‖w x‖ = 1) :
    3 / 4 ≤ ‖amplitude m s w (select m e).1‖ ^ 2 ∧
    amplitude m s w (select m e).1 ≠ 0 := by
  have h₁ : ((∑ i, m i : ℕ) : ℝ) ≤ R := by exact_mod_cast hR
  have h₂ := mul_le_mul_of_nonneg_right h₁ (tolerance_pos R).le
  have h₃ : 3 / 4 ≤ ‖amplitude m s w (select m e).1‖ ^ 2 := by
    linarith [select_lower he hs hw, tolerance_bound R]
  refine ⟨h₃, fun h => ?_⟩
  rw [h, norm_zero] at h₃
  norm_num at h₃

/-- Accuracy on just the recorded queries suffices. Complete the estimates
elsewhere by dyadic rounding and use the replay lemma. -/
theorem select_nonvanishing_on_trace {R : ℕ} (hR : (∑ i, m i) ≤ R)
    (he : ∀ q ∈ (select m e).2,
      |(e q.1 q.2 : ℝ) - (correlation m s w q.1 q.2).re| ≤ (tolerance R : ℝ))
    (hs : Separates m s) (hw : ∃ x ∈ s, ‖w x‖ = 1) :
    3 / 4 ≤ ‖amplitude m s w (select m e).1‖ ^ 2 ∧
    amplitude m s w (select m e).1 ≠ 0 := by
  obtain ⟨g, hg⟩ := exists_accurate m s w R
  let f : Estimate d := fun r b => if (r, b) ∈ (select m e).2 then e r b else g r b
  have hf : Accurate m s w (tolerance R) f := by
    intro r hr b hb
    unfold f
    split
    · next h => exact he (r, b) h
    · exact hg r hr b hb
  have eq : select m e = select m f := by
    apply run_congr
    intro q hq
    exact (ite_eq_left (show (q.1, q.2) ∈ (select m e).2 from hq)).symm
  rw [eq]
  exact select_nonvanishing hR hf hs hw

theorem exists_nonvanishing (hs : Separates m s) (hw : ∃ x ∈ s, ‖w x‖ = 1) :
    ∃ k, Fits m k ∧ 3 / 4 ≤ ‖amplitude m s w k‖ ^ 2 ∧ amplitude m s w k ≠ 0 := by
  obtain ⟨e, he⟩ := exists_accurate m s w (∑ i, m i)
  exact ⟨(select m e).1, (select_spec he hs).1, select_nonvanishing le_rfl he hs hw⟩

/-- The chosen grid widths for scales `u`, rounding each support length up. -/
def widths (p : ℕ) (u : Fin d → ℕ) : Fin d → ℕ :=
  fun i => Nat.clog 2 (2 * p * u i)

theorem widths_minimal (p : ℕ) (u : Fin d → ℕ) (i : Fin d) (n : ℕ) :
    widths p u i ≤ n ↔ 2 * p * u i ≤ 2 ^ n :=
  Nat.clog_le_iff_le_pow (by decide)

theorem widths_separate {p : ℕ} {u : Fin d → ℕ}
    (h : ∀ x ∈ s, ∀ i, 0 ≤ x i ∧ x i < (↑(2 * p * u i) : ℤ)) :
    Separates (widths p u) s := by
  apply separates_of_box 0
  intro x hx i
  obtain ⟨ha, hb⟩ := h x hx i
  refine ⟨ha, hb.trans_le ?_⟩
  simp only [Pi.zero_apply, zero_add]
  exact_mod_cast (widths_minimal p u i _).mp le_rfl

theorem widths_cost {p R : ℕ} {u : Fin d → ℕ} (hp : 0 < p) (hu : ∀ i, 0 < u i)
    (hR : (∏ i, 16 * p * u i) ≤ 2 ^ R) :
    (∑ i, widths p u i) ≤ R := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [← prod_pow_eq_pow_sum]
  apply le_trans _ hR
  apply prod_le_prod
  intro i _
  have ht : 1 < 2 * p * u i :=
    calc
      1 < 2 * p := by omega
      _ ≤ 2 * p * u i := Nat.le_mul_of_pos_right _ (hu i)
  have he := Nat.pow_pred_clog_lt_self 2 ht
  have hn := Nat.clog_pos (by decide : 1 < 2) ht
  have ha : Nat.clog 2 (2 * p * u i) = (Nat.clog 2 (2 * p * u i)).pred + 1 :=
    (Nat.succ_pred_eq_of_pos hn).symm
  rw [widths, ha, pow_succ]
  calc
    _ ≤ 2 * p * u i * 2 := Nat.mul_le_mul_right _ he.le
    _ = 4 * p * u i := by ring
    _ ≤ 16 * p * u i := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- A real mask with an arbitrary fixed real phase, e.g. the unchanged
quadratic part of the reference. -/
noncomputable def phaseWeight (W Q : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℂ :=
  W x * exp (2 * π * I * (Q x : ℂ))

theorem phaseWeight_norm (W Q : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    ‖phaseWeight W Q x‖ = |W x| := by
  rw [phaseWeight, norm_mul, norm_real,
    show 2 * (π : ℂ) * I * (Q x : ℂ) = ↑(2 * π * Q x : ℝ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]

theorem amplitude_phase (m : Fin d → ℕ) (s : Finset (Fin d → ℤ))
    (W Q : (Fin d → ℤ) → ℝ) (k : Fin d → ℕ) :
    amplitude m s (phaseWeight W Q) k =
      ∑ x ∈ s, (W x : ℂ) * exp (2 * π * I *
        ↑(Q x + ∑ i, (((k i : ℚ) / 2 ^ m i : ℚ) : ℝ) * (x i : ℝ))) := by
  apply sum_congr rfl
  intro x _
  rw [phaseWeight, character_eq, ofReal_add, mul_add, exp_add, mul_assoc]

/-- Specialized to the enclosing reference box and budget of the reduction.
The only numerical resource used here is an estimate of each child
correlation's real part. -/
theorem reference_selection {p R : ℕ} {u : Fin d → ℕ} {W Q : (Fin d → ℤ) → ℝ}
    (hp : 0 < p) (hu : ∀ i, 0 < u i) (hR : (∏ i, 16 * p * u i) ≤ 2 ^ R)
    (hs : ∀ x ∈ s, ∀ i, 0 ≤ x i ∧ x i < (↑(2 * p * u i) : ℤ))
    (hw : ∃ x ∈ s, W x = 1)
    (he : Accurate (widths p u) s (phaseWeight W Q) (tolerance R) e) :
    let m := widths p u
    let result := select m e
    Fits m result.1 ∧ result.2.length ≤ 2 * R ∧
    (∀ q ∈ result.2, q.1 ≤ m ∧ Fits q.1 q.2) ∧
    3 / 4 ≤ ‖amplitude m s (phaseWeight W Q) result.1‖ ^ 2 ∧
    amplitude m s (phaseWeight W Q) result.1 ≠ 0 := by
  have hcost := widths_cost hp hu hR
  have hsep := widths_separate hs
  have h₁ := select_spec he hsep
  refine ⟨h₁.1, ?_, h₁.2.1, select_nonvanishing hcost he hsep ?_⟩
  · rw [select_queries]
    exact Nat.mul_le_mul_left _ hcost
  · obtain ⟨x, hx, h⟩ := hw
    exact ⟨x, hx, by rw [phaseWeight_norm, h, abs_one]⟩

end Correlation.Twist
