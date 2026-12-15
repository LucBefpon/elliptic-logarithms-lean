import Review.formal.CorrPolarDyadic

/-!
Entrywise matrix truncation and its effect on the bilinear exponential.
The frequency input may have arbitrary signs and integer parts.
-/

noncomputable section
namespace Correlation.Polar
set_option autoImplicit false
open Finset Matrix

variable {κ : Type}

theorem dyadic_grid (n : ℕ) (M : Matrix κ κ ℚ) : DyadicGrid n (dyadicMatrix n M) := by
  intro i j
  let x := Int.fract (M i j)
  have hx : 0 ≤ x := Int.fract_nonneg _
  have h1 : x < 1 := Int.fract_lt_one _
  refine ⟨⌊x * (2:ℚ)^n⌋₊, ?_, rfl⟩
  rw [Nat.floor_lt (by positivity), Nat.cast_pow, Nat.cast_ofNat]
  exact mul_lt_of_lt_one_left (by positivity) h1

theorem dyadic_entry_error (n : ℕ) (x : ℚ) :
    |Int.fract x - dyadicEntry n x| ≤ (1/2:ℚ)^n := by
  have hn : (0:ℚ) < 2^n := by positivity
  have hf : 0 ≤ Int.fract x := Int.fract_nonneg _
  have lo := Nat.floor_le (mul_nonneg hf hn.le)
  have hi := Nat.lt_floor_add_one (Int.fract x * (2:ℚ)^n)
  rw [dyadicEntry, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hn).mpr lo)),
    one_div_pow, sub_div' hn.ne']
  exact (div_le_div_iff_of_pos_right hn).mpr (by linarith)

theorem character_bound (u v : ℚ) :
    ‖character u - character v‖ ≤ 8 * |((u-v:ℚ):ℝ)| := by
  have he : character u - character v = (character (u-v)-1) * character v := by
    rw [sub_mul, ← character_add, sub_add_cancel, one_mul]
  have hc : character (u-v) = Complex.exp
      (Complex.I * ((2*Real.pi*((u-v:ℚ):ℝ):ℝ):ℂ)) := by
    rw [character]
    congr 1
    push_cast
    ring
  rw [he, norm_mul, character_norm, mul_one, hc]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (abs_nonneg _)

theorem dyadic_matrix_error (n : ℕ) (M : Matrix κ κ ℚ) (i j : κ) :
    |((M.map Int.fract i j - dyadicMatrix n M i j : ℚ) : ℝ)| ≤ (1/2:ℝ)^n := by
  rw [← Rat.cast_abs]
  have h := (Rat.cast_le (K := ℝ)).mpr (dyadic_entry_error n (M i j))
  rw [Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
  exact h

variable [Fintype κ]

theorem phase_difference (M N : Matrix κ κ ℚ) (x y : Point κ) :
    embed x ⬝ᵥ M *ᵥ embed y - embed x ⬝ᵥ N *ᵥ embed y =
      ∑ i, ∑ j, (x i:ℚ) * ((M i j - N i j) * (y j:ℚ)) := by
  simp only [embed, dotProduct, mulVec, sub_mul, mul_sub, mul_sum, sum_sub_distrib]

/-- Common upper bound on the dimension and the coordinate magnitudes. -/
theorem phase_error (M N : Matrix κ κ ℚ) (x y : Point κ) {L δ : ℝ}
    (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hd : (Fintype.card κ:ℝ) ≤ L)
    (hx : ∀ i, |(x i:ℝ)| ≤ L) (hy : ∀ i, |(y i:ℝ)| ≤ L)
    (hM : ∀ i j, |((M i j - N i j:ℚ):ℝ)| ≤ δ) :
    |((embed x ⬝ᵥ M *ᵥ embed y - embed x ⬝ᵥ N *ᵥ embed y:ℚ):ℝ)| ≤ L^4 * δ := by
  rw [phase_difference]
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
  calc
    _ ≤ ∑ _i : κ, ∑ _j : κ, L * (δ * L) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_mul]
      exact mul_le_mul (hx i) (mul_le_mul (hM i j) (hy j) (abs_nonneg _) hδ)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hL
    _ ≤ _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      rw [← mul_assoc, ← sq]
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2)
        (by positivity)).trans_eq ?_
      ring

theorem bilinear_error (n : ℕ) (M : Matrix κ κ ℚ) (x y : Point κ) {L : ℝ}
    (hL : 0 ≤ L) (hd : (Fintype.card κ:ℝ) ≤ L)
    (hx : ∀ i, |(x i:ℝ)| ≤ L) (hy : ∀ i, |(y i:ℝ)| ≤ L) :
    ‖bilinear M x y - bilinear (dyadicMatrix n M) x y‖ ≤ 8 * (L^4 * (1/2:ℝ)^n) := by
  rw [← bilinear_fract M x y]
  exact (character_bound _ _).trans (mul_le_mul_of_nonneg_left
    (phase_error _ _ x y hL (by positivity) hd hx hy (dyadic_matrix_error n M)) (by norm_num))

end Correlation.Polar
end
