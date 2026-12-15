import Review.formal.GaussSVP

/-!
# Rational state for constructive symplectic quotients

G is the squared-norm matrix of the current basis and J records the
alternating pairing. For the recursion we only need det G ≤ 1, and the
ordinary Cauchy inequality for the alternating pairing. Both conditions
survive quotient formation. In particular we can work with a nonstandard
symplectic basis, avoiding a new integral kernel calculation at each step.
-/

namespace ECDLP.Gauss
open Matrix DLog.RationalGeometry
open DLog.GramMatrix (Valid change)
open DLog.Realization (ZMat)
open scoped Matrix

namespace SVP
variable {n : ℕ} {G : QMat n}

theorem real_pos (h : Valid G) : (castMatrix G).PosDef := by
  obtain ⟨A,ha,e⟩ := h
  have hu := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr ha)
  rw [e]
  apply PosDef.of_dotProduct_mulVec_pos
  · rw [IsHermitian,conjTranspose_eq_transpose_of_trivial,transpose_mul,
      transpose_transpose]
  intro x hx
  have ne : A *ᵥ x ≠ 0 := fun he =>
    hx (mulVec_injective_of_isUnit hu (he.trans (mulVec_zero A).symm))
  rw [star_trivial,← mulVec_mulVec,dotProduct_mulVec x,vecMul_transpose]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨j,Finset.mem_univ j,mul_self_pos.mpr hj⟩

theorem symm (h : Valid G) : Gᵀ = G := by
  have he : (castMatrix G)ᵀ = castMatrix G :=
    isHermitian_iff_isSymm.mp (real_pos h).isHermitian
  ext i j
  exact Rat.cast_injective (α:=ℝ) (congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) he)

theorem pos (h : Valid G) : G.PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (symm h))
  intro x hx
  have ne : castVec x ≠ 0 := by
    intro e
    apply hx
    funext i
    exact Rat.cast_eq_zero.mp (congrFun e i)
  rw [star_trivial, ← Rat.cast_pos (K:=ℝ),cast_dot,cast_mulVec]
  simpa using (real_pos h).dotProduct_mulVec_pos ne

theorem small_cube (hn : 0 < n) (h : Valid G) (hd : G.det ≤ 1) :
    DLog.GramShortest.normSq G (shortest G) ≤ (n:ℚ) := by
  obtain ⟨A,ne,e⟩ := h
  let i : Fin n := ⟨0,hn⟩
  have : Nonempty (Fin n) := ⟨i⟩
  have d : |A.det| ≤ 1 := by
    rw [← Rat.cast_le (K:=ℝ),cast_det,e,Rat.cast_one,det_mul,det_transpose] at hd
    nlinarith [sq_abs A.det]
  let B := A.updateRow i (A.det⁻¹ • A i)
  have hb : |B.det| = 1 := by
    unfold B
    rw [det_updateRow_smul,updateRow_eq_self,inv_mul_cancel₀ ne,abs_one]
  obtain ⟨z,nz,hz⟩ := Cube.vector B hb
  let x := fun j => (z j:ℝ)
  have le (j : Fin n) : |(A *ᵥ x) j| ≤ 1 := by
    have b := (norm_le_pi_norm (B *ᵥ x) j).trans hz
    rw [Real.norm_eq_abs] at b
    by_cases ji : j=i
    · subst j
      have eq : (A *ᵥ x) i = A.det * (B *ᵥ x) i := by
        change A i ⬝ᵥ x = A.det * (A.updateRow i (A.det⁻¹ • A i) i ⬝ᵥ x)
        rw [updateRow_self, smul_dotProduct, smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ ne,one_mul]
      rw [eq,abs_mul]
      exact (mul_le_mul d b (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · simpa only [B,Matrix.mulVec,updateRow_ne ji] using b
  apply (shortest_spec ⟨A,ne,e⟩ z nz).trans
  rw [← Rat.cast_le (K:=ℝ),Rat.cast_natCast,norm_cast,e,← mulVec_mulVec,
    dotProduct_mulVec,vecMul_transpose]
  calc
    _ ≤ ∑ _j : Fin n, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      have t := abs_le.mp (le j)
      change (A *ᵥ x) j * (A *ᵥ x) j ≤ _
      nlinarith [t.1,t.2]
    _ = _ := by simp
end SVP

namespace Quotient
variable {n : ℕ}

structure State (n : ℕ) where
  G : QMat n
  J : ZMat n

def asQ : ZMat n →+* QMat n := (Int.castRingHom ℚ).mapMatrix

def Compatible (G J : QMat n) : Prop :=
  ∀ x y : QV n, (x ⬝ᵥ J *ᵥ y)^2 ≤ (x ⬝ᵥ G *ᵥ x)*(y ⬝ᵥ G *ᵥ y)

structure Regular (s : State n) : Prop where
  valid : Valid s.G
  vol : s.G.det ≤ 1
  skew : s.Jᵀ = -s.J
  unit : IsUnit s.J
  bound : Compatible s.G (asQ s.J)

def State.turn (s : State n) (U : ZMat n) : State n :=
  ⟨change s.G U,DLog.FastMatrix.tabulate (Uᵀ*s.J*U)⟩

theorem State.turn_G (s : State n) (U : ZMat n) :
    (s.turn U).G = (asQ U)ᵀ*s.G*asQ U := by
  simp only [turn,change,DLog.FastMatrix.tabulate_eq]
  rfl

theorem State.turn_J (s : State n) (U : ZMat n) :
    (s.turn U).J = Uᵀ*s.J*U := by simp [turn]

theorem asQ_t (U : ZMat n) : asQ Uᵀ = (asQ U)ᵀ := rfl

theorem congr_form (A U : QMat n) (x y : QV n) :
    x ⬝ᵥ (Uᵀ*A*U) *ᵥ y = (U *ᵥ x) ⬝ᵥ A *ᵥ (U *ᵥ y) := by
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec x,vecMul_transpose]

variable {s : State n} {U : ZMat n}

theorem Regular.turn (h : Regular s) (hu : IsUnit U) : Regular (s.turn U) := by
  have d := U.isUnit_iff_isUnit_det.mp hu
  refine ⟨h.valid.change hu,?_,?_,?_,?_⟩
  · rw [State.turn_G,Matrix.det_mul,Matrix.det_mul,det_transpose,
      mul_right_comm,show (asQ U).det = (U.det:ℚ) from ((Int.castRingHom ℚ).map_det U).symm,
      ← Int.cast_mul,Int.isUnit_mul_self d,Int.cast_one,one_mul]
    exact h.vol
  · rw [State.turn_J,transpose_mul,transpose_mul,transpose_transpose,
      h.skew,neg_mul,mul_neg,← Matrix.mul_assoc]
  · rw [State.turn_J]
    exact ((Uᵀ.isUnit_iff_isUnit_det.mpr (by rw [det_transpose]; exact d)).mul h.unit).mul hu
  · intro x y
    rw [State.turn_G,State.turn_J,map_mul,map_mul,asQ_t,
      congr_form,congr_form,congr_form]
    exact h.bound _ _

theorem State.turn_mul (s : State n) (U V : ZMat n) :
    (s.turn U).turn V = s.turn (U*V) := by
  simp [turn,← DLog.ReductionSpec.change_mul, transpose_mul, Matrix.mul_assoc]

theorem Regular.short (h : Regular s) (hn : 0 < n) (i : Fin n) (hi : i.val=0) :
    (s.turn (SVP.basis s.G)).G i i ≤ (n:ℚ) := by
  cases n with
  | zero => omega
  | succ n =>
    have hz : i = 0 := Fin.ext hi
    rw [hz]
    change change s.G (SVP.basis s.G) 0 0 ≤ _
    rw [← DLog.GramShortest.normSq_first (G:=change s.G (SVP.basis s.G)),DLog.ReductionSpec.normSq_change]
    exact SVP.small_cube hn h.valid h.vol

end Quotient
end ECDLP.Gauss

