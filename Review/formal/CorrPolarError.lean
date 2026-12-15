import Review.formal.CorrPolarSum

/-!
Disjointness of the parity boxes and an error estimate for a truncated
weight expansion.  The point count charges the entire rectangle only once.
-/
noncomputable section
namespace Correlation.Polar
set_option autoImplicit false
open Finset
open scoped ComplexConjugate

variable {ι τ : Type} [Fintype ι] [DecidableEq ι]

def width (B : Axis) := (2*B.w + 2*B.v - 1).toNat

def volume (D : ι → Axis) := ∏ i, width (D i)

def sumIntervals (D : ι → Axis) := Fintype.piFinset fun i =>
  Ico ((D i).a + (D i).b) ((D i).a + (D i).b + 2*(D i).w + 2*(D i).v - 1)

def diffIntervals (D : ι → Axis) := Fintype.piFinset fun i =>
  Ico ((D i).a - (D i).b + 1 - 2*(D i).v) ((D i).a - (D i).b + 2*(D i).w)

def transform (p : Point ι × Point ι) : Point ι × Point ι := (p.1 + p.2, p.1 - p.2)

omit [Fintype ι] [DecidableEq ι] in
theorem transform_injective : Function.Injective (transform (ι := ι)) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ he
  have hp : x + y = u + v := congrArg Prod.fst he
  have hm : x - y = u - v := congrArg Prod.snd he
  apply Prod.ext
  · funext i
    exact (undo_sum_diff (x i) (y i)).1.symm.trans
      ((congrArg₂ plusHalf (congrFun hp i) (congrFun hm i)).trans (undo_sum_diff _ _).1)
  · funext i
    exact (undo_sum_diff (x i) (y i)).2.symm.trans
      ((congrArg₂ minusHalf (congrFun hp i) (congrFun hm i)).trans (undo_sum_diff _ _).2)

theorem tag_count (D : ι → Axis) : (tags D).card ≤ (volume D)^2 := by
  have hs : (sumIntervals D).card = volume D := by
    rw [sumIntervals, Fintype.card_piFinset, volume]
    refine prod_congr rfl fun i _ => ?_
    rw [Int.card_Ico, width]
    congr 1
    ring
  have hd : (diffIntervals D).card = volume D := by
    rw [diffIntervals, Fintype.card_piFinset, volume]
    refine prod_congr rfl fun i _ => ?_
    rw [Int.card_Ico, width]
    congr 1
    ring
  have hvol : (sumIntervals D ×ˢ diffIntervals D).card = volume D ^ 2 := by
    rw [card_product, hs, hd, sq]
  rw [← hvol]
  refine card_le_card_of_injOn (transform ∘ decode D) ?_
    (fun _ ha _ hb he => decode_inj ha hb (transform_injective he))
  intro t ht
  obtain ⟨hk,hl⟩ := (mem_tags D t).mp ht
  obtain ⟨hu,hz⟩ := inv_coords hk hl
  change (invX D t.1 t.2.1 t.2.2 + invY D t.1 t.2.1 t.2.2,
    invX D t.1 t.2.1 t.2.2 - invY D t.1 t.2.1 t.2.2) ∈ sumIntervals D ×ˢ diffIntervals D
  rw [hu, hz, mem_product]
  exact ⟨Fintype.mem_piFinset.mpr fun i => mem_Ico.mpr (rect_of_mem hk hl i).hu,
    Fintype.mem_piFinset.mpr fun i => mem_Ico.mpr (rect_of_mem hk hl i).hz⟩

omit [DecidableEq ι] in
theorem volume_le (D : ι → Axis) : volume D ≤ ∏ i, (16*(D i).w).toNat := by
  refine prod_le_prod fun i _ => Int.toNat_le_toNat ?_
  have := (D i).vw
  have := (D i).pw
  omega

theorem parity_count : Fintype.card (Bits ι) = 2 ^ Fintype.card ι := by
  unfold Bits
  rw [Fintype.card_fun, Fintype.card_fin]

theorem character_norm (q : ℚ) : ‖character q‖ = 1 := by
  rw [character, ← Complex.ofReal_ratCast]
  simp [Complex.norm_exp]

omit [DecidableEq ι] in
theorem chirp_norm (A : Matrix ι ι ℚ) (α : ι → ℚ) (c : ℚ) (x : Point ι) :
    ‖chirp A α c x‖ = 1 := character_norm _

/-- A pointwise estimate on the enlarged envelope suffices, even when
the approximation has no support restriction. -/
theorem corr_error (D : ι → Axis) (W : Weight ι) (hW : Supported D W)
    (T : Finset τ) (a : τ → ℂ) (u v : τ → ι → ℚ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hE : ∀ x y, envelope D x y → ‖W x y - expansion T a u v x y‖ ≤ δ)
    (A : Matrix ι ι ℚ) (hA : ∀ i j, A i j = A j i) (α β : ι → ℚ) (c d : ℚ) :
    ‖corr D W A α β c d - ∑ t ∈ T, a t * querySum D A (α+u t) (β+v t) c d‖ ≤
      (volume D : ℝ)^2 * δ := by
  rw [corr_eq_enlarged D W hW, ← enlarged_expansion D T a u v A hA,
    enlarged, enlarged, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _t ∈ tags D, δ := by
      refine norm_sum_le_of_le _ fun t ht => ?_
      rw [← sub_mul, norm_mul, norm_mul, Complex.norm_conj, chirp_norm, chirp_norm,
        one_mul, mul_one]
      exact hE _ _ (envelope_decode ht)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast tag_count D) hδ

end Correlation.Polar
end
