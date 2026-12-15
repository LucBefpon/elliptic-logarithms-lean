import Review.formal.GaussCube
import DLog.KannanCost
import Mathlib.Analysis.Matrix.Order

/-!
# Exact rational shortest vectors and the reduction node count

The executable reduction and its call and enumeration-node recurrence
are from Kaiyi Zhang's DLog, ported under the MIT license in Review/port.
Here we specialize them to rational positive Gram matrices. The height
of all intermediate rationals and the cost per node are separate issues.
-/
namespace ECDLP.Gauss.SVP
open Matrix
open scoped Matrix MatrixOrder
open DLog.RationalGeometry (QMat castMatrix)
open DLog.GramMatrix (Valid change)
open DLog.GramShortest (normSq first first_ne_zero)
open DLog.ReductionSpec (cost reduce_correct normSq_change)

variable {n : ℕ} {G : QMat n}

/-- The unimodular matrix itself witnesses primitivity of the result. -/
def basis (G : QMat n) := (DLog.Kannan.reduce n G).matrix

def shortest (G : QMat n) : Fin n → ℤ := basis G *ᵥ first n

theorem valid_of_pos (h : (castMatrix G).PosDef) : Valid G := by
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.posSemidef.nonneg
  have gram : castMatrix G = Aᵀ*A := by simpa [star_eq_conjTranspose] using hA
  have ne := ((castMatrix G).isUnit_iff_isUnit_det.mp h.isUnit).ne_zero
  rw [gram,det_mul,det_transpose] at ne
  exact ⟨A, right_ne_zero_of_mul ne, gram⟩

theorem basis_unit (h : Valid G) : IsUnit (basis G) := (reduce_correct n G h).2.1

theorem nonzero (hn : 0 < n) (h : Valid G) : shortest G ≠ 0 := by
  intro e
  exact first_ne_zero hn (mulVec_injective_of_isUnit (basis_unit h)
    (e.trans (mulVec_zero (basis G)).symm))

theorem shortest_spec (h : Valid G) (z : Fin n → ℤ) (hz : z ≠ 0) :
    normSq G (shortest G) ≤ normSq G z := by
  let B := basis G
  have unit : IsUnit B.det := B.isUnit_iff_isUnit_det.mp (basis_unit h)
  let u := B⁻¹ *ᵥ z
  have eq : B *ᵥ u = z := by
    unfold u
    rw [mulVec_mulVec,mul_nonsing_inv _ unit,one_mulVec]
  have ne : u ≠ 0 := by
    intro e
    apply hz
    rw [← eq,e,mulVec_zero]
  have red := (reduce_correct n G h).2.2.head u ne
  change normSq (change G B) _ ≤ normSq (change G B) u at red
  rw [normSq_change, normSq_change, eq] at red
  exact red

theorem norm_cast (G : QMat n) (z : Fin n → ℤ) : (normSq G z : ℝ) =
    (fun j => (z j:ℝ)) ⬝ᵥ castMatrix G *ᵥ (fun j => (z j:ℝ)) := by
  rw [normSq,DLog.RationalGeometry.cast_dot,DLog.RationalGeometry.cast_mulVec,
      DLog.RationalGeometry.cast_int]

/-- Exact rank bound for every positive unimodular metric. -/
theorem cube_bound (hn : 0 < n) (h : Valid G) (hd : (castMatrix G).det = 1) :
    normSq G (shortest G) ≤ (n:ℚ) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨A,ne,hA⟩ := h
  have h1 : |A.det| = 1 := by
    rw [hA,det_mul,det_transpose] at hd
    nlinarith [sq_abs A.det,abs_nonneg A.det]
  obtain ⟨z,nz,hz⟩ := Cube.vector A h1
  apply (shortest_spec ⟨A,ne,hA⟩ z nz).trans
  rw [← Rat.cast_le (K:=ℝ),Rat.cast_natCast,norm_cast,hA,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  let w := A *ᵥ (fun j => (z j:ℝ))
  change (∑ j, w j * w j) ≤ _
  calc
    _ ≤ ∑ _j : Fin n, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      have t := (norm_le_pi_norm w j).trans hz
      rw [Real.norm_eq_abs,abs_le] at t
      nlinarith [t.1,t.2]
    _ = _ := by simp

theorem count_le (h : Valid G) {D : ℕ} (hd : n ≤ D) :
    cost n G ≤ (32*(D+1))^D := by
  have a : Real.sqrt n ≤ (D:ℝ)+1 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have le : (n:ℝ) ≤ D := by exact_mod_cast hd
    nlinarith [Nat.cast_nonneg (α:=ℝ) D]
  have b := DLog.ReductionSpec.cost_le h
  rw [← mul_pow] at b
  have c : (cost n G:ℝ) ≤ (32*((D:ℝ)+1))^D :=
    b.trans ((pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left a
      (by norm_num : (0:ℝ) ≤ 32)) n).trans
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) D]) hd))
  exact_mod_cast c

/-- One call per positive-rank symplectic quotient, all ranks at most 2d.
The measure counts recursive reductions and enumeration nodes. -/
theorem quotient_count {d : ℕ} (rank : Fin d → ℕ) (g : (i : Fin d) → QMat (rank i))
    (hg : ∀ i, Valid (g i)) (hr : ∀ i, rank i ≤ 2*d) :
    (∑ i, cost (rank i) (g i)) ≤ d * (32*(2*d+1))^(2*d) := by
  calc
    _ ≤ ∑ _i : Fin d, (32*(2*d+1))^(2*d) :=
      Finset.sum_le_sum fun i _ => count_le (hg i) (hr i)
    _ = _ := by simp

end ECDLP.Gauss.SVP

