import Review.formal.MaskObstruction

/-! # Fourier tests with coincident labels -/

noncomputable section
namespace ECDLP.Mask
open Finset

variable {J P : Type} [Fintype J] [DecidableEq J] [Fintype P] {M : ℕ}

omit [Fintype P] in
theorem equal_terms (s : Finset P) (z : P → ℂ)
    (same : ∀ p ∈ s, ∀ q ∈ s, z p = z q) :
    ∑ p ∈ s, ‖z p‖^2 ≤ ‖∑ p ∈ s, z p‖^2 := by
  rcases s.eq_empty_or_nonempty with rfl|⟨q,hq⟩
  · simp
  have le : (1:ℝ) ≤ #s := by exact_mod_cast (card_pos.mpr ⟨q,hq⟩ : 1 ≤ #s)
  rw [sum_congr rfl (fun p hp => congrArg (fun w : ℂ => ‖w‖^2) (same p hp q hq)),
      sum_congr rfl (fun p hp => same p hp q hq)]
  simp only [sum_const,nsmul_eq_mul,norm_mul,Complex.norm_natCast,mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

theorem fiber_bound (hM : 0 < M) {tag : P → J → ℤ}
    (small : ∀ p q j, (tag p j - tag q j).natAbs < M)
    (z : P → ℂ) (same : ∀ p q, tag p = tag q → z p = z q) {ε : ℝ}
    (good : ∀ a : Cube J M, ‖∑ p, z p * sample tag a p‖ ≤ ε) :
    ∑ p, ‖z p‖^2 ≤ ε^2 := by
  let key := Set.rangeFactorization tag
  let _ : Fintype ↥(Set.range tag) := Fintype.ofSurjective key Set.rangeFactorization_surjective
  let block := fun t : ↥(Set.range tag) => univ.filter (fun p => key p = t)
  let group := fun t => ∑ p ∈ block t, z p
  let val : ↥(Set.range tag) → J → ℤ := Subtype.val
  have short (t u : ↥(Set.range tag)) (j : J) : (val t j - val u j).natAbs < M := by
    obtain ⟨p,hp⟩ := t.property
    obtain ⟨q,hq⟩ := u.property
    unfold val
    rw [←hp, ←hq]
    exact small _ _ _
  have hs (a : Cube J M) :
      ∑ t, group t * sample val a t = ∑ p, z p * sample tag a p := by
    rw [←sum_fiberwise univ key (fun p => z p * sample tag a p)]
    apply sum_congr rfl
    intro t _
    unfold group block
    rw [sum_mul]
    apply sum_congr rfl
    intro p hp
    rw [← (mem_filter.mp hp).2]
    rfl
  rw [←sum_fiberwise univ key (fun p => ‖z p‖^2)]
  have hg := recover_l2 hM (tag:=val) Subtype.val_injective short group
    (ε:=ε) (fun a => by rw [hs]; exact good a)
  refine le_trans (sum_le_sum ?_) hg
  intro t _
  apply equal_terms
  intro p hp q hq
  apply same
  exact congrArg val ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)

end ECDLP.Mask
end
