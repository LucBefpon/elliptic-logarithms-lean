import Review.formal.GaussWordBits

/-!
# A short generating family survives all Kannan projections

It is enough that every nonzero integral linear functional is detected
by some vector with squared norm at most B. This weaker formulation
does not need a chosen basis of short vectors, even at a quotient.
The bound is unchanged both by unimodular changes and by projections.
-/

namespace ECDLP.Gauss.Quotient
open Matrix
open DLog.RationalGeometry (QMat QV QCols castMatrix castVec)
open DLog.GramMatrix (Valid change)
open DLog.Realization (ZMat)
open DLog.Kannan (onTail project)
open DLog.FastMatrix (tabulate tabulate_eq)
open scoped Matrix

variable {n : ℕ}

variable {k m D L : ℕ}

variable {N P A B : ℕ}

open DLog.Triangular (Mat Positive Z)
open DLog.Segment (ProjectedShortest)
open DLog.SizeReduction (SizeReduced)
open DLog.GramShortest (normSq first normSq_first search)
open DLog.ReductionSpec (Reduced Tail change_mul project_valid)
open DLog.Kannan (Step reduce save tailStep improve)
variable {G : QMat n}


def Spans (G : QMat n) (B : ℕ) :=
  ∀ f : Z n, f ≠ 0 → ∃ z : Z n, f ⬝ᵥ z ≠ 0 ∧ normSq G z ≤ (B:ℚ)

theorem norm_unit (G : QMat n) (i : Fin n) : normSq G (Pi.single i 1) = G i i := by
  simp [normSq,Pi.single_apply,dotProduct,mulVec]

theorem QLimit.spans (h : QLimit G B) : Spans G B := by
  intro f nf
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nf
  exact ⟨Pi.single i 1, by rw [dotProduct_single,mul_one]; exact hi,
    by rw [norm_unit]; exact (le_abs_self _).trans (h _ _)⟩

theorem Spans.change (h : Spans G B) {U : ZMat n} (hu : IsUnit U) :
    Spans (DLog.GramMatrix.change G U) B := by
  have u := U.isUnit_iff_isUnit_det.mp hu
  intro f nf
  have ne : f ᵥ* U⁻¹ ≠ 0 := by
    intro q
    apply nf
    have e := congrArg (fun w => w ᵥ* U) q
    simpa only [vecMul_vecMul,nonsing_inv_mul _ u,vecMul_one,zero_vecMul] using e
  obtain ⟨z,nz,b⟩ := h _ ne
  refine ⟨U⁻¹ *ᵥ z,by rw [dotProduct_mulVec]; exact nz,?_⟩
  rw [DLog.ReductionSpec.normSq_change,mulVec_mulVec,mul_nonsing_inv _ u,one_mulVec]
  exact b

theorem project_is (G : QMat (n+1)) :
    DLog.RationalLLL.project G (DLog.RationalLLL.coefficients G) = project G := by
  ext i j
  simp [DLog.RationalLLL.project,DLog.RationalLLL.coefficients,project_entry,mul_div_assoc]

theorem Spans.project {G : QMat (n+1)} (h : Spans G B) (hv : Valid G) :
    Spans (DLog.Kannan.project G) B := by
  intro f nf
  have ne : head 0 f ≠ 0 := by
    intro q
    exact nf (funext fun i => congrFun q i.succ)
  obtain ⟨z,nz,b⟩ := h _ ne
  rw [dot_head,zero_mul,zero_add] at nz
  refine ⟨z ∘ Fin.succ,nz,?_⟩
  rw [← project_is]
  exact (DLog.RationalLLL.projection_le hv z).2.trans b

theorem Spans.vector (h : Spans G B) (hn : 0 < n) :
    ∃ z : Z n, z ≠ 0 ∧ normSq G z ≤ (B:ℚ) := by
  obtain ⟨z,nz,b⟩ := h _ (DLog.GramShortest.first_ne_zero hn)
  exact ⟨z,fun e => nz (by rw [e,dotProduct_zero]),b⟩

theorem axis_le {G : QMat (n+1)} (h : Spans G B) (hg : Reduced G) : G 0 0 ≤ (B:ℚ) := by
  obtain ⟨z,nz,b⟩ := h.vector (by omega)
  rw [← normSq_first G]
  exact (hg.head z nz).trans b

theorem tri_rep (hg : Valid G) : ∃ R : Mat n, Positive R ∧ castMatrix G = Rᵀ*R := by
  obtain ⟨F,hn,hf⟩ := hg
  obtain ⟨U,hu,hr⟩ := DLog.Triangular.triangularize hn
  exact ⟨_,hr,by rw [hf,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ,hu,Matrix.one_mul]⟩

theorem triangular_cap {R : Mat n} (hr : Positive R) (hz : SizeReduced R)
    (he : castMatrix G = Rᵀ*R) (b : ∀ i, R i i ^ 2 ≤ (B:ℝ)) : QLimit G (n*B) := by
  have hg : Valid G := ⟨R,hr.det_pos.ne',he⟩
  apply limit_of_diagonal hg
  intro i
  rw [← Rat.cast_le (K:=ℝ),Rat.cast_natCast,Nat.cast_mul]
  change castMatrix G i i ≤ _
  rw [he,Matrix.mul_apply]
  calc
    _ ≤ ∑ _ : Fin n, (B:ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [transpose_apply,← sq,← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (reduced_entry hr hz j i) 2).trans (b j)
    _ = _ := by simp

theorem gram_axis_le {R : Mat n} (he : castMatrix G = Rᵀ*R) (h : QLimit G A) :
    ∀ i, R i i ^ 2 ≤ (A:ℝ) := by
  intro i
  have e : (G i i:ℝ) ≤ (A:ℝ) := by exact_mod_cast (le_abs_self _).trans (h i i)
  change castMatrix G i i ≤ _ at e
  rw [he,Matrix.mul_apply] at e
  rw [sq]
  exact le_trans (Finset.single_le_sum (f:=fun j => R j i*R j i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)) e

end ECDLP.Gauss.Quotient
