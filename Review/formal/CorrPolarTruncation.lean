import Review.formal.CorrPolarMasks

/-!
Transfer a uniform error on each one-dimensional periodic synthesis to
the full sum of shifted queries, including the zero-dimensional case.
-/
noncomputable section
namespace Correlation.Polar
set_option autoImplicit false
open Finset
open scoped ComplexConjugate

variable {ι : Type}

theorem product_error (I : Finset ι) (z w : ι → ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hz : ∀ i, ‖z i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 2) (he : ∀ i, ‖z i - w i‖ ≤ δ) :
    ‖(∏ i ∈ I, z i) - ∏ i ∈ I, w i‖ ≤ (I.card : ℝ) * 2^(I.card-1) * δ := by
  classical
  have bound (s : Finset ι) : ‖∏ i ∈ s, w i‖ ≤ 2^s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [prod_insert ha, card_insert_of_notMem ha, norm_mul, pow_succ']
      exact mul_le_mul (hw a) ih (norm_nonneg _) (by norm_num)
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one]
    have hpow := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (Nat.sub_le s.card 1)
    have h1 := ih.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg s.card)) hδ)
    calc
      _ = ‖z a * ((∏ i ∈ s, z i) - ∏ i ∈ s, w i) +
          (z a - w a) * ∏ i ∈ s, w i‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ 1 * ((s.card : ℝ) * 2^s.card * δ) + δ * 2^s.card := by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul (hz a) h1 (norm_nonneg _) zero_le_one)
          (mul_le_mul (he a) (bound s) (norm_nonneg _) hδ)
      _ = _ := by ring

variable [Fintype ι]

def both (f g : Masks ι) (x y : Point ι) : ι ⊕ ι → ℂ
  | Sum.inl i => f i (x i)
  | Sum.inr i => conj (g i (y i))

theorem both_prod (f g : Masks ι) (x y : Point ι) :
    ∏ i, both f g x y i = paired f g x y := by
  rw [Fintype.prod_sum_type, paired, productMask, productMask, map_prod]
  rfl

def factorError (d : ℕ) (δ : ℝ) := ((2*d:ℕ):ℝ) * 2^(2*d-1) * δ

theorem paired_error (f g F G : Masks ι) (x y : Point ι) (δ : ℝ) (hδ : 0 ≤ δ) (h1 : δ ≤ 1)
    (hf : ∀ i, ‖f i (x i)‖ ≤ 1) (hg : ∀ i, ‖g i (y i)‖ ≤ 1)
    (hF : ∀ i, ‖f i (x i) - F i (x i)‖ ≤ δ)
    (hG : ∀ i, ‖g i (y i) - G i (y i)‖ ≤ δ) :
    ‖paired f g x y - paired F G x y‖ ≤ factorError (Fintype.card ι) δ := by
  have hz : ∀ i, ‖both f g x y i‖ ≤ 1 := by
    rintro (i|i)
    · exact hf i
    · rw [both, Complex.norm_conj]
      exact hg i
  have he : ∀ i, ‖both f g x y i - both F G x y i‖ ≤ δ := by
    rintro (i|i)
    · exact hF i
    · rw [both, both, ← map_sub, Complex.norm_conj]
      exact hG i
  have hw : ∀ i, ‖both F G x y i‖ ≤ 2 := fun i =>
    (norm_le_norm_add_norm_sub _ _).trans ((add_le_add (hz i) ((he i).trans h1)).trans
      (by norm_num))
  have hp := product_error univ _ _ δ hδ hz hw he
  rw [both_prod, both_prod, card_univ, Fintype.card_sum, ← two_mul] at hp
  exact hp

variable [DecidableEq ι]

theorem mask_queries_error (D : ι → Axis) (f g : Masks ι)
    (hf : ∀ i n, n ∉ (D i).left → f i n = 0)
    (hg : ∀ i n, n ∉ (D i).right → g i n = 0)
    (bf : ∀ i n, ‖f i n‖ ≤ 1) (bg : ∀ i n, ‖g i n‖ ≤ 1)
    (S T : Modes ι) (δ : ℝ) (hδ : 0 ≤ δ) (h1 : δ ≤ 1)
    (hs : ∀ i n, ‖f i (residue (D i).a (D i).w n) - S.synth i n‖ ≤ δ)
    (ht : ∀ i n, ‖g i (residue (D i).b (D i).v n) - T.synth i n‖ ≤ δ)
    (A : Matrix ι ι ℚ) (hA : ∀ i j, A i j = A j i) (α β : ι → ℚ) (c d : ℚ) :
    ‖corr D (paired f g) A α β c d -
      ∑ k ∈ S.tuples, ∑ l ∈ T.tuples,
        (S.coefficient k * conj (T.coefficient l)) *
          querySum D A (α+S.shift k) (β+T.shift l) c d‖ ≤
      (volume D : ℝ)^2 * factorError (Fintype.card ι) δ := by
  have hE (x y : Point ι) (h : envelope D x y) :
      ‖paired f g x y - expansion (S.tuples ×ˢ T.tuples) (S.joint T)
        (S.shift ∘ Prod.fst) (T.shift ∘ Prod.snd) x y‖ ≤ factorError (Fintype.card ι) δ := by
    rw [← paired_synth]
    refine paired_error _ _ _ _ _ _ _ hδ h1 (fun i => bf i _) (fun i => bg i _) ?_ ?_
    · intro i
      have hi := hs i (x i)
      rw [periodized_eq (D i).pw (h i).1 (f i) (hf i)] at hi
      exact hi
    · intro i
      have hi := ht i (y i)
      rw [periodized_eq (D i).pv (h i).2 (g i) (hg i)] at hi
      exact hi
  have h := corr_error D _ (paired_supported D f g hf hg) _ _ _ _ _
    (show 0 ≤ factorError (Fintype.card ι) δ by unfold factorError; positivity) hE A hA α β c d
  rw [sum_product] at h
  exact h

end Correlation.Polar
end
