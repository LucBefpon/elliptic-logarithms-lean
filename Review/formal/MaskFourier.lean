import Review.formal.MaskBound

/-!
# Finite sampling test for a diagonal mask

The family of frequencies is allowed to be arbitrarily large. It is
only used as a mathematical test of a representation that stays fixed
when the input phase varies.
-/

noncomputable section
namespace ECDLP.Mask
open Finset Complex
open scoped Real ComplexConjugate

variable {J P Ω : Type} {M : ℕ}

def turn (z : ℤ) (M a : ℕ) : ℂ :=
  exp ((a:ℂ) * ((z:ℂ)/M * (2*π*I)))

theorem turn_inner (z w : ℤ) (M a : ℕ) :
    turn z M a * conj (turn w M a) = turn (z-w) M a := by
  unfold turn
  rw [←exp_conj, ←exp_add]
  congr 1
  simp only [map_mul, map_div₀, map_intCast, conj_I, conj_ofReal, conj_natCast,
    map_ofNat, Int.cast_sub]
  ring

theorem turn_sum (hM : 0 < M) {z : ℤ} (small : z.natAbs < M) :
    ∑ a : Fin M, turn z M a.val = if z = 0 then (M:ℂ) else 0 := by
  by_cases e : z = 0
  · simp [turn,e]
  rw [ite_eq_right e, Fin.sum_univ_eq_sum_range (turn z M)]
  have nz : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have tn : (2*π*I:ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  have neq : exp ((z:ℂ)/M * (2*π*I)) ≠ 1 := by
    intro bad
    obtain ⟨k,hk⟩ := exp_eq_one_iff.mp bad
    have h := (div_eq_iff nz).mp (mul_right_cancel₀ tn hk)
    have ze : z = k * (M:ℤ) := by exact_mod_cast h
    exact e (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d:=(M:ℤ))
      ⟨k,by rw [ze,mul_comm]⟩ (by simpa))
  simp only [turn,exp_nat_mul]
  rw [geom_sum_eq neq, ←exp_nat_mul,
    show (M:ℂ)*((z:ℂ)/M * (2*π*I)) = (z:ℂ)*(2*π*I) by field_simp,
    exp_int_mul_two_pi_mul_I,sub_self,zero_div]

variable [Fintype J] [DecidableEq J]

def sample (tag : P → J → ℤ) (a : Cube J M) (p : P) : ℂ :=
  ∏ j, turn (tag p j) M (a j).val

theorem orthogonal [DecidableEq P] (hM : 0 < M) {tag : P → J → ℤ}
    (inj : Function.Injective tag)
    (small : ∀ p q j, (tag p j - tag q j).natAbs < M) (p q : P) :
    ∑ a : Cube J M, sample tag a p * conj (sample tag a q) =
      if p = q then (Fintype.card (Cube J M) : ℂ) else 0 := by
  simp only [sample, map_prod, ← prod_mul_distrib, turn_inner]
  rw [← Fintype.prod_sum (fun (j : J) (a : Fin M) => turn (tag p j-tag q j) M a.val)]
  simp_rw [fun j => turn_sum hM (small p q j)]
  rw [prod_ite_zero]
  have eq : (∀ j ∈ (@univ J _), tag p j - tag q j = 0) ↔ p = q := by
    simp only [mem_univ,forall_const,sub_eq_zero,← funext_iff,inj.eq_iff]
  simp only [eq]
  simp [Cube]

variable [Fintype P] [Fintype Ω]

theorem sq_as_pair (z : ℂ) : ((‖z‖^2 : ℝ):ℂ) = z * conj z := by
  rw [mul_conj,Complex.sq_norm]

theorem energy [DecidableEq P] (K : Ω → P → ℂ)
    (hK : ∀ p q, ∑ a, K a p * conj (K a q) =
      if p = q then (Fintype.card Ω : ℂ) else 0) (z : P → ℂ) :
    ∑ a, ‖∑ p, z p * K a p‖^2 = (Fintype.card Ω:ℝ) * ∑ p, ‖z p‖^2 := by
  apply Complex.ofReal_injective
  simp only [ofReal_sum,ofReal_mul,ofReal_natCast,sq_as_pair,map_sum,map_mul]
  calc
    _ = ∑ p, ∑ q, (z p * conj (z q)) * ∑ a, K a p * conj (K a q) := by
      simp only [sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      apply sum_congr rfl
      intro a _
      ring
    _ = _ := by
      simp_rw [hK, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
      rw [←sum_mul,mul_comm]

theorem recover_l2 [DecidableEq P] (hM : 0 < M) {tag : P → J → ℤ}
    (inj : Function.Injective tag)
    (small : ∀ p q j, (tag p j - tag q j).natAbs < M)
    (z : P → ℂ) {ε : ℝ}
    (h : ∀ a : Cube J M, ‖∑ p, z p * sample tag a p‖ ≤ ε) :
    ∑ p, ‖z p‖^2 ≤ ε^2 := by
  let _ : NeZero M := ⟨hM.ne'⟩
  have pos : 0 < (Fintype.card (Cube J M):ℝ) := by positivity
  apply le_of_mul_le_mul_left _ pos
  rw [← energy (fun a p => sample tag a p) (orthogonal hM inj small)]
  refine (sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (h a) 2).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]

end ECDLP.Mask
end
