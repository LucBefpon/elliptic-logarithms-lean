import Review.formal.CorrWindowDecay

/-!
# Pointwise truncation for the compact masks

The prescribed period is `16*p*s`. The cutoff `16*p` is inclusive, and the
Nyquist endpoint is counted once even when the cutoff covers the full period.
-/

noncomputable section
namespace Correlation.Window

set_option autoImplicit false
open Finset

def period (p s : ℕ) : ℕ := 16 * p * s

def retained (P M : ℕ) : Finset ℤ := (frequencies P).filter (fun k => k.natAbs ≤ M)

theorem card_retained (P M : ℕ) : (retained P M).card = min P (2 * M + 1) := by
  rcases le_total P (2 * M + 1) with h | h
  · have he : retained P M = frequencies P := by
      ext k
      rw [retained, mem_filter, mem_frequencies]
      omega
    rw [he, card_frequencies, min_eq_left h]
  · have he : retained P M = Icc (-(M : ℤ)) (M : ℤ) := by
      ext k
      rw [retained, mem_filter, mem_frequencies, mem_Icc]
      omega
    rw [he, Int.card_Icc, min_eq_right h]
    omega

theorem period_pos {p s : ℕ} (hp : 0 < p) (hs : 0 < s) : 0 < period p s := by
  unfold period
  positivity

theorem period_width {p s B : ℕ} (hB : B ≤ p * s) : p * (s - 1) + B ≤ period p s := by
  have := Nat.mul_le_mul_left p (Nat.sub_le s 1)
  rw [period, mul_assoc]
  omega

theorem high_step_bound {p s : ℕ} {k : ℤ} (hp : 0 < p) (hs : 0 < s)
    (hk : k ∈ frequencies (period p s)) (hhi : 16 * p < k.natAbs) :
    ‖stepFactor (period p s) s k‖ ≤ 1 / 2 := by
  have hka : 0 < k.natAbs := by omega
  refine (stepFactor_decay (period_pos hp hs) hs hk (by omega)).trans ?_
  have h : period p s ≤ s * k.natAbs := by
    rw [period, mul_comm s]
    exact Nat.mul_le_mul_right s hhi.le
  have hr : (period p s : ℝ) ≤ s * (k.natAbs : ℝ) := by exact_mod_cast h
  field_simp
  linarith

theorem high_coefficient_bound {p s B : ℕ} {k : ℤ} (hp : 0 < p) (hs : 0 < s)
    (hB : B ≤ p * s) (a : ℤ) (hk : k ∈ frequencies (period p s)) (hhi : 16 * p < k.natAbs) :
    ‖coefficient (period p s) p s B a k‖ ≤ (1 / 2 : ℝ) ^ p := by
  have hP := period_pos hp hs
  have hb : B ≤ period p s := (Nat.le_add_left B _).trans (period_width hB)
  have hbox : ‖boxFactor (period p s) B a k‖ ≤ 1 := by
    refine (boxFactor_bound hP B a k).trans ?_
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hb
  rw [coefficient, norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (by positivity) hbox).trans
    (pow_le_pow_left₀ (norm_nonneg _) (high_step_bound hp hs hk hhi) p)

/-- Finite expansion with at most `32*p+1` modes. -/
def truncated (p s B : ℕ) (a x : ℤ) : ℂ :=
  ∑ k ∈ retained (period p s) (16 * p), coefficient (period p s) p s B a k * wave (period p s) k x

theorem truncation_count (p s : ℕ) :
    (retained (period p s) (16 * p)).card = min (period p s) (32 * p + 1) := by
  rw [card_retained, ← mul_assoc]
  rfl

/-- Pointwise bound for every integer argument of the full Fourier series. -/
theorem periodic_error {p s B : ℕ} (hp : 0 < p) (hs : 0 < s) (hB : B ≤ p * s)
    (a x : ℤ) :
    ‖synthesis (period p s) p s B a x - truncated p s B a x‖ ≤
      (period p s : ℝ) * (1 / 2 : ℝ) ^ p := by
  let T := frequencies (period p s) \ retained (period p s) (16 * p)
  let f := fun k => coefficient (period p s) p s B a k * wave (period p s) k x
  have hsub : retained (period p s) (16 * p) ⊆ frequencies (period p s) := filter_subset _ _
  have ht : synthesis (period p s) p s B a x - truncated p s B a x = ∑ k ∈ T, f k :=
    (sub_eq_iff_eq_add.mpr (sum_sdiff (f := f) hsub).symm)
  have hm : ∀ k ∈ T, ‖f k‖ ≤ (1 / 2 : ℝ) ^ p := by
    intro k hk
    obtain ⟨hk₁, hk₂⟩ := mem_sdiff.mp hk
    have hhi : 16 * p < k.natAbs :=
      lt_of_not_ge (fun h => hk₂ (mem_filter.mpr ⟨hk₁, h⟩))
    dsimp only [f]
    rw [norm_mul, wave_norm, mul_one]
    exact high_coefficient_bound hp hs hB a hk₁ hhi
  have hc : T.card ≤ period p s :=
    (card_le_card sdiff_subset).trans_eq (card_frequencies _)
  rw [ht]
  refine (norm_sum_le _ _).trans ((sum_le_sum hm).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

/-- The integer strip needed after the sum and difference change of variables. -/
theorem strip_synthesis {p s B : ℕ} {a x : ℤ} (hp : 0 < p) (hs : 0 < s) (hB : B ≤ p * s)
    (hl : -(↑(2 * p * s) : ℤ) ≤ x - a) (hr : x - a ≤ ↑(4 * p * s)) :
    synthesis (period p s) p s B a x = (mask p s B a x : ℂ) := by
  have hw := Nat.mul_le_mul_left p (Nat.sub_le s 1)
  have hps := Nat.mul_pos hp hs
  rw [mul_assoc] at hl hr
  apply synthesis_eq_mask (period_pos hp hs)
  · rw [period, mul_assoc]
    omega
  · rw [period, mul_assoc]
    omega

/-- The pointwise error for the original integer mask, with the period and
cutoff fixed exactly as in the finite reduction. -/
theorem truncation_error {p s B : ℕ} {a x : ℤ} (hp : 0 < p) (hs : 0 < s) (hB : B ≤ p * s)
    (hl : -(↑(2 * p * s) : ℤ) ≤ x - a) (hr : x - a ≤ ↑(4 * p * s)) :
    ‖(mask p s B a x : ℂ) - truncated p s B a x‖ ≤
      (period p s : ℝ) * (1 / 2 : ℝ) ^ p := by
  rw [← strip_synthesis hp hs hB hl hr]
  exact periodic_error hp hs hB a x

end Correlation.Window
end
