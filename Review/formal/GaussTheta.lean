import Review.formal.GaussGram
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# Absolute summability for the centered lattice Gaussian

A compact-unit-sphere argument gives a positive lower bound in the
coordinate supremum norm. This bound is used only for Fubini. None of
the computational estimates rely on an effective lower spectral bound.
-/

noncomputable section
namespace ECDLP.Gauss
open Complex Matrix
open scoped Matrix ComplexConjugate Real

structure Packet (ι : Type) where
  H : Matrix ι ι ℂ
  a : ι → ℝ
  b : ι → ℝ
  c : ℝ

namespace Packet
open ECDLP.Gauss.Metric
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Valid (s : Packet ι) : Prop := s.Hᵀ=s.H ∧ Positive s.H

def lattice (x : ι → ℤ) := fun i => (x i : ℝ)

def point (s : Packet ι) (x : ι → ℤ) := lattice x - s.a

def term (s : Packet ι) (x : ι → ℤ) : ℂ :=
  Complex.exp (-π * quad s.H (cV (s.point x)) +
    2*π*I*((s.b ⬝ᵥ s.point x+s.c : ℝ):ℂ))

def theta (s : Packet ι) : ℂ := ∑' x, s.term x

variable {s : Packet ι}

omit [DecidableEq ι] in
theorem real_quad (H : Matrix ι ι ℂ) (x : ι → ℝ) :
    (quad H (cV x)).re = x ⬝ᵥ H.map re *ᵥ x := by
  have split : reV (H *ᵥ cV x) = H.map re *ᵥ x := by simp [re_mul]
  rw [← split]
  simp only [quad, dotProduct, re_sum, cV, re_ofReal_mul, reV]

omit [DecidableEq ι] in
theorem norm_term (s : Packet ι) (x : ι → ℤ) :
    ‖s.term x‖ = Real.exp (-π * (s.point x ⬝ᵥ s.H.map re *ᵥ s.point x)) := by
  rw [term, Complex.norm_exp, add_re, neg_mul, neg_re, re_ofReal_mul, real_quad]
  simp

omit [DecidableEq ι] in
private theorem unit_vector {x : ι → ℝ} (hx : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ _root_.Metric.sphere (0 : ι → ℝ) 1 := by
  rw [_root_.Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

omit [DecidableEq ι] in
theorem lower_bound (hs : s.Valid) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ι → ℝ, δ*‖x‖^2 ≤ x ⬝ᵥ s.H.map re *ᵥ x := by
  let q (x : ι → ℝ) := x ⬝ᵥ s.H.map re *ᵥ x
  have pos (x : ι → ℝ) (hx : x ≠ 0) : 0 < q x := by
    have ne : cV x ≠ 0 := by
      intro e
      apply hx
      funext i
      exact ofReal_eq_zero.mp (congrFun e i)
    unfold q
    rw [← energy_real hs.1]
    exact hs.2 _ ne
  have ct : Continuous q := by
    unfold q
    simp only [mulVec, dotProduct]
    fun_prop
  have scale (t : ℝ) (y : ι → ℝ) : q (t • y) = q y * t^2 := by
    unfold q
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  by_cases ne : (_root_.Metric.sphere (0 : ι → ℝ) 1).Nonempty
  · obtain ⟨w,hw,hm⟩ := (isCompact_sphere (0:ι → ℝ) 1).exists_isMinOn ne ct.continuousOn
    have hn : w ≠ 0 := by intro h; simp [h] at hw
    refine ⟨q w, pos _ hn, ?_⟩
    intro x
    by_cases hx : x = 0
    · simp [hx]
    have ml := hm (unit_vector hx)
    let v := ‖x‖⁻¹ • x
    have ex : ‖x‖ • v = x := by
      rw [show v=‖x‖⁻¹ • x from rfl, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
    calc
      _ ≤ q v * ‖x‖^2 := mul_le_mul_of_nonneg_right ml (sq_nonneg _)
      _ = q (‖x‖ • v) := (scale _ _).symm
      _ = _ := by rw [ex]
  · refine ⟨1,one_pos,?_⟩
    intro x
    have hx : x = 0 := by by_contra h; exact ne ⟨_,unit_vector h⟩
    simp [hx]

theorem line_summable {t : ℝ} (ht : 0 < t) (a : ℝ) :
    Summable (fun n : ℤ => Real.exp (-t*((n:ℝ)-a)^2)) := by
  let r := Real.exp (-t/2)
  have g : Summable (fun n : ℕ => r^n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have gz : Summable (fun n : ℤ => r^n.natAbs) := by
    apply Summable.of_nat_of_neg_add_one
    · simpa only [Int.natAbs_natCast] using g
    · have e (n : ℕ) : (-((n:ℤ)+1)).natAbs = n+1 := by omega
      simpa only [e, pow_succ] using (g.mul_right r)
  apply Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) _ (gz.mul_left (Real.exp (t*a^2)))
  intro n
  have eq : (n.natAbs:ℝ)^2 = (n:ℝ)^2 := by simp
  have b : (n.natAbs:ℝ) ≤ (n:ℝ)^2 := by
    rw [← eq]
    exact_mod_cast (show n.natAbs ≤ n.natAbs^2 by rw [sq]; exact n.natAbs.le_mul_self)
  change _ ≤ Real.exp (t*a^2) * Real.exp (-t/2)^n.natAbs
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have d : 0 ≤ t * ((n:ℝ)-2*a)^2 := mul_nonneg ht.le (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left b ht.le]

theorem product_summable (f : ι → ℤ → ℝ)
    (hf : ∀ i z, 0 ≤ f i z) (hs : ∀ i, Summable (f i)) :
    Summable (fun x : ι → ℤ => ∏ i, f i (x i)) := by
  apply summable_of_sum_le (c := ∏ i, ∑' z, f i z)
    (fun x => Finset.prod_nonneg (fun i _ => hf _ _))
  intro s
  let t (i : ι) := s.image (fun x => x i)
  have e : s ⊆ Fintype.piFinset t := by
    intro x hx
    exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_image_of_mem _ hx)
  apply (Finset.sum_le_sum_of_subset_of_nonneg e
    (fun _ _ _ => Finset.prod_nonneg (fun _ _ => hf _ _))).trans
  rw [← Finset.prod_univ_sum t f]
  apply Finset.prod_le_prod₀
  · exact fun _ _ => Finset.sum_nonneg (fun _ _ => hf _ _)
  · exact fun i _ => (hs i).sum_le_tsum _ (fun _ _ => hf _ _)

theorem summable (hs : s.Valid) : Summable s.term := by
  obtain ⟨δ,hd,hδ⟩ := lower_bound hs
  let D := (Fintype.card ι : ℝ)+1
  have dp : 0 < D := by unfold D; positivity
  let t := π * δ / D
  have ht : 0 < t := div_pos (mul_pos Real.pi_pos hd) dp
  let f (i : ι) (n : ℤ) := Real.exp (-t*((n:ℝ)-s.a i)^2)
  apply summable_norm_iff.mp
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (product_summable f
    (fun _ _ => (Real.exp_pos _).le) (fun _ => line_summable ht _))
  intro x
  let v := s.point x
  have bound : (∑ i, (v i)^2) ≤ D*‖v‖^2 := by
    have hi : (∑ i, (v i)^2) ≤ ∑ _i : ι, ‖v‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      have m := norm_le_pi_norm v i
      rw [Real.norm_eq_abs] at m
      nlinarith [sq_abs (v i), abs_nonneg (v i)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hi
    unfold D
    linarith [sq_nonneg ‖v‖]
  rw [norm_term]
  change _ ≤ ∏ i, Real.exp (-t * (v i)^2)
  rw [← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum]
  calc
    _ ≤ -π * (δ*‖v‖^2) :=
      mul_le_mul_of_nonpos_left (hδ v) (neg_nonpos.mpr Real.pi_pos.le)
    _ = -t * (D*‖v‖^2) := by unfold t; field_simp
    _ ≤ _ := mul_le_mul_of_nonpos_left bound (neg_nonpos.mpr ht.le)

end Packet
end ECDLP.Gauss
