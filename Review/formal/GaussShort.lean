import Review.formal.GaussCube
import Review.formal.GaussReindex
import Mathlib.Analysis.Matrix.Order

/-!
# A short vector in the real symplectic Gaussian metric

This is a geometric existence theorem. The auxiliary real factors S,T
are used only to compare volume and a sum of squares. The metric itself
can be evaluated using rational arithmetic when H has rational entries.
-/

noncomputable section
namespace ECDLP.Gauss
open Complex Matrix ECDLP.Gauss.Metric
open scoped Matrix MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s : Packet ι}

namespace Metric
def lengthSq (H : Matrix ι ι ℂ) (p q : ι → ℝ) : ℝ :=
  (p + H.map im *ᵥ q) ⬝ᵥ (H.map re)⁻¹ *ᵥ (p + H.map im *ᵥ q) +
    q ⬝ᵥ H.map re *ᵥ q

theorem gram_eval (H : Matrix ι ι ℂ) (F : Frame ι) (x : ι → ℝ) :
    x ⬝ᵥ gram H F *ᵥ x =
      lengthSq H (asR F.p *ᵥ x) (asR F.q *ᵥ x) := by
  rw [gram, add_mulVec, dotProduct_add, lengthSq]
  simp only [← mulVec_mulVec, dotProduct_mulVec x _ _, vecMul_transpose]
  simp only [diff, add_mulVec, ← mulVec_mulVec]

theorem gram_axis (H : Matrix ι ι ℂ) (F : Frame ι) (i : ι) :
    gram H F i i =
      lengthSq H (fun j => (F.p j i : ℝ)) (fun j => (F.q j i : ℝ)) := by
  have e := gram_eval H F (Pi.single i 1)
  simp [asR,Matrix.col] at e
  exact e

omit [DecidableEq ι] in
theorem real_posdef (hs : s.Valid) : (s.H.map re).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← transpose_map, hs.1]
  intro x hx
  have ne : cV x ≠ 0 := by
    intro e
    apply hx
    funext i
    exact ofReal_eq_zero.mp (congrFun e i)
  simpa [energy_real hs.1] using hs.2 _ ne

private theorem factor {Y : Matrix ι ι ℝ} (hy : Y.PosDef) :
    ∃ T : Matrix ι ι ℝ, Tᵀ * T = Y := by
  obtain ⟨T,ht⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hy.posSemidef.nonneg
  exact ⟨T, by simpa [star_eq_conjTranspose] using ht.symm⟩

theorem realize (hs : s.Valid) :
    ∃ A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ, |A.det| = 1 ∧
    ∀ x : ι ⊕ ι → ℝ, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) =
      lengthSq s.H (x ∘ Sum.inl) (x ∘ Sum.inr) := by
  obtain ⟨S,hS⟩ := factor (real_posdef hs).inv
  obtain ⟨T,hT⟩ := factor (real_posdef hs)
  let A := Matrix.fromBlocks S (S * s.H.map im) 0 T
  refine ⟨A,?_,?_⟩
  · have e : (Sᵀ*S)*(Tᵀ*T) = 1 := by
      rw [hS,hT,nonsing_inv_mul _ (hs.2.unit hs.1)]
    have d := congrArg Matrix.det e
    simp only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at d
    have sq : A.det^2 = 1 := by
      unfold A
      rw [det_fromBlocks_zero₂₁, mul_pow, pow_two, pow_two,d]
    nlinarith [sq_abs A.det,abs_nonneg A.det]
  intro x
  unfold A
  rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim, zero_mulVec, zero_add,
    ← mulVec_mulVec, ← Matrix.mulVec_add]
  have q (M : Matrix ι ι ℝ) (v : ι → ℝ) : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) =
      v ⬝ᵥ (Mᵀ*M) *ᵥ v := by
    rw [← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]
  rw [q, q T, hS, hT]
  rfl

/-- In positive dimension there is an integral nonzero column with
squared metric length at most twice the original dimension. -/
theorem short (hs : s.Valid) (i : ι) :
    ∃ F : Frame ι, 0 < gram s.H F i i ∧
      gram s.H F i i ≤ 2 * (Fintype.card ι:ℝ) := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨A,hA,eq⟩ := realize hs
  obtain ⟨z,nz,hz⟩ := Cube.vector A hA
  let x := fun j => (z j : ℝ)
  let w := A *ᵥ x
  let F : Frame ι := ⟨Matrix.of fun j _ => z (Sum.inl j),Matrix.of fun j _ => z (Sum.inr j)⟩
  have e : gram s.H F i i = w ⬝ᵥ w := (gram_axis _ _ i).trans (eq x).symm
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr
    (fun f => by rw [f, abs_zero] at hA; exact zero_ne_one hA)
  have nw : w ≠ 0 := by
    intro f
    have x0 : x = 0 := by
      rw [← one_mulVec x, ← nonsing_inv_mul A hu, ← mulVec_mulVec]
      exact (congrArg (A⁻¹.mulVec) f).trans (mulVec_zero _)
    apply nz
    funext j
    exact Int.cast_eq_zero.mp (congrFun x0 j)
  refine ⟨F,?_,?_⟩
  · rw [e, dotProduct]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp nw
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨j,Finset.mem_univ j,mul_self_pos.mpr hj⟩
  · rw [e, dotProduct]
    calc
      _ ≤ ∑ _j : ι ⊕ ι, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        have le := (norm_le_pi_norm w j).trans hz
        rw [Real.norm_eq_abs, abs_le] at le
        nlinarith [le.1,le.2]
      _ = _ := by simp [two_mul]

end Metric
end ECDLP.Gauss

