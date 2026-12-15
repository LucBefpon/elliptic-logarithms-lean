import Review.formal.GaussTheta
import Mathlib.Tactic

/-!
A rational quadratic phase and its centered Gaussian packet. There is no
restriction on denominators, definiteness, or rank of the phase matrix.
The Gaussian damping is strictly positive in every coordinate.
-/
noncomputable section
namespace ECDLP
open Complex Matrix Gauss Gauss.Metric
open scoped Real Matrix

structure Quadratic (ι : Type) where
  A : Matrix ι ι ℚ
  symm : Aᵀ = A
  b : ι → ℚ
  c : ℚ

namespace Quadratic
variable {ι : Type} (p : Quadratic ι)

def mat := p.A.map (fun r => (r:ℝ))

def lin := fun i => (p.b i:ℝ)

theorem symmetric : p.matᵀ = p.mat := by rw [mat,←transpose_map,p.symm]

variable [Fintype ι]

def eval (x : ι → ℝ) := x ⬝ᵥ p.mat *ᵥ x / 2 + p.lin ⬝ᵥ x + p.c

def twist (x : ι → ℤ) : ℂ := exp (2*π*I*(p.eval (Packet.lattice x):ℂ))

theorem unit_twist (x : ι → ℤ) : ‖p.twist x‖ = 1 := by
  simp [twist,norm_exp]

theorem recenter (a x : ι → ℝ) :
    p.eval x = (x-a) ⬝ᵥ p.mat *ᵥ (x-a) / 2 + (p.lin+p.mat *ᵥ a) ⬝ᵥ (x-a) + p.eval a := by
  have comm (u v : ι → ℝ) : u ⬝ᵥ p.mat *ᵥ v = v ⬝ᵥ p.mat *ᵥ u := by
    rw [dotProduct_mulVec, ←mulVec_transpose,p.symmetric,dotProduct_comm]
  simp only [eval,mulVec_sub,sub_dotProduct,dotProduct_sub,add_dotProduct]
  rw [comm a x,dotProduct_comm (p.mat *ᵥ a) x,dotProduct_comm (p.mat *ᵥ a) a]
  ring

variable [DecidableEq ι]

def gramian (s : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.of (fun i j => (diagonal (fun i => (s i ^ 2)⁻¹) i j : ℝ) - I*(p.mat i j:ℂ))

def packet (s a : ι → ℝ) : Packet ι where
  H := p.gramian s
  a := a
  b := p.lin + p.mat *ᵥ a
  c := p.eval a

omit [Fintype ι] in
theorem sym_gramian (s : ι → ℝ) : (p.gramian s)ᵀ = p.gramian s := by
  ext i j : 1
  have u : p.mat j i = p.mat i j := congrArg (fun M => M i j) p.symmetric
  simp only [gramian,transpose_apply,of_apply,u]
  simp [diagonal_apply,eq_comm]
  split
  · rename_i e; rw [e]
  · rfl

omit [Fintype ι] in
theorem real (s : ι → ℝ) :
    (p.gramian s).map re = diagonal (fun i => (s i ^ 2)⁻¹) := by
  ext i j
  simp [gramian]

omit [Fintype ι] in
theorem imag (s : ι → ℝ) : (p.gramian s).map im = -p.mat := by
  ext i j
  simp [gramian]

theorem square (s z : ι → ℝ) :
    z ⬝ᵥ (p.gramian s).map re *ᵥ z = ∑ i, (z i / s i)^2 := by
  rw [p.real]
  unfold dotProduct
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mulVec_diagonal]
  rw [div_pow]
  ring

theorem valid {s : ι → ℝ} (hs : ∀ i, 0 < s i) (a : ι → ℝ) :
    (p.packet s a).Valid := by
  refine ⟨p.sym_gramian s, ?_⟩
  intro z hz
  change 0 < energy (p.gramian s) z
  rw [energy_split (p.sym_gramian _), p.square, p.square, ←Finset.sum_add_distrib]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  have ne : (z i).re ≠ 0 ∨ (z i).im ≠ 0 := by
    by_contra! bad
    exact hi (Complex.ext bad.1 bad.2)
  refine Finset.sum_pos' (fun _ _ => by positivity) ⟨i,Finset.mem_univ _,?_⟩
  rcases ne with r|u
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (div_ne_zero r (hs i).ne')) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (div_ne_zero u (hs i).ne'))

theorem complex_form (s z : ι → ℝ) :
    quad (p.gramian s) (cV z) =
    ((∑ i, (z i / s i)^2:ℝ):ℂ) - I * ((z ⬝ᵥ p.mat *ᵥ z:ℝ):ℂ) := by
  apply Complex.ext
  · rw [Packet.real_quad, p.square]
    simp only [sub_re,ofReal_re,I_mul_re,ofReal_im,neg_zero,sub_zero]
  · have eq : imV (p.gramian s *ᵥ cV z) = -(p.mat *ᵥ z) := by
      rw [Metric.im_mul,p.imag,im_cV,re_cV,mulVec_zero,zero_add,neg_mulVec]
    have q : (quad (p.gramian s) (cV z)).im = z ⬝ᵥ imV (p.gramian s *ᵥ cV z) := by
      simp only [quad,dotProduct,cV,imV,im_sum,im_ofReal_mul]
    rw [q,eq]
    simp only [sub_im,ofReal_im,I_mul_im,ofReal_re,zero_sub,dotProduct_neg]

end Quadratic
end ECDLP
