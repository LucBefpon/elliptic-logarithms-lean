import Review.formal.GaussBuild

/-!
# The input lattice for rational widths and a symmetric phase

On the two blocks its rational basis is [S, SM; 0, S⁻¹].
The determinant is one. Its alternating pairing gives exactly the
Cauchy bound in Regular. All matrices supplied to build are rational.
-/

namespace ECDLP.Gauss.Quotient.Ambient
open Matrix
open DLog.RationalGeometry (QMat QV QCols castMatrix castVec)
open DLog.GramMatrix (Valid change)
open DLog.Realization (ZMat)
open DLog.Kannan (onTail project)
open DLog.FastMatrix (tabulate tabulate_eq)
open scoped Matrix

variable {n : ℕ}

variable {d : ℕ}
abbrev Both (d : ℕ) := Fin d ⊕ Fin d

def order (d : ℕ) : Fin (rank d) ≃ Both d :=
  (finCongr ((rank_eq d).trans (two_mul d))).trans finSumFinEquiv.symm

def skew (R : Type) [Ring R] (d : ℕ) : Matrix (Both d) (Both d) R :=
  fromBlocks 0 1 (-1) 0

def omega (d : ℕ) : ZMat (rank d) := (skew ℤ d).submatrix (order d) (order d)

def lattice (w : QV d) (M : QMat d) : Matrix (Both d) (Both d) ℚ :=
  fromBlocks (diagonal w) (diagonal w * M) 0 (diagonal (fun i => (w i)⁻¹))

def basis (w : QV d) (M : QMat d) : QMat (rank d) :=
  tabulate ((lattice w M).submatrix (order d) (order d))

def start (w : QV d) (M : QMat d) : State (rank d) :=
  let F := basis w M
  ⟨tabulate (Fᵀ * F),omega d⟩

theorem start_G (w : QV d) (M : QMat d) : (start w M).G = (basis w M)ᵀ * basis w M := by
  simp [start]

theorem omega_skew (d : ℕ) : (omega d)ᵀ = -omega d := by
  have e : (skew ℤ d)ᵀ = -skew ℤ d := by
    simp [skew,fromBlocks_transpose,fromBlocks_neg]
  rw [omega,transpose_submatrix,e]
  rfl

theorem omega_orth (d : ℕ) : (omega d)ᵀ * omega d = 1 := by
  have e : (skew ℤ d)ᵀ * skew ℤ d = 1 := by
    simp [skew,fromBlocks_transpose,fromBlocks_multiply,fromBlocks_one]
  rw [omega,transpose_submatrix,submatrix_mul_equiv,e,submatrix_one_equiv]

theorem omega_asQ (d : ℕ) :
    asQ (omega d) = (skew ℚ d).submatrix (order d) (order d) := by
  have e : ((Int.castRingHom ℚ).mapMatrix (skew ℤ d)) = skew ℚ d := by
    rw [skew,RingHom.mapMatrix_apply,fromBlocks_map,skew]
    simp
    ext i j
    simp [Matrix.one_apply]
  exact congrArg (fun B : Matrix (Both d) (Both d) ℚ => B.submatrix (order d) (order d)) e

variable {w : QV d} {M : QMat d}
theorem basis_det (hw : ∀ i, w i ≠ 0) (M : QMat d) : (basis w M).det = 1 := by
  rw [basis,tabulate_eq,det_submatrix_equiv_self,lattice,det_fromBlocks_zero₂₁,
    det_diagonal,det_diagonal,← Finset.prod_mul_distrib]
  simp [hw]

theorem symplectic (hw : ∀ i, w i ≠ 0) (hm : Mᵀ=M) :
    (basis w M)ᵀ * asQ (omega d) * basis w M = asQ (omega d) := by
  let S := diagonal w
  let T := diagonal fun i => (w i)⁻¹
  have a : S*T = 1 := by unfold S T; rw [diagonal_mul_diagonal]; simp [hw]
  have b : T*S = 1 := by unfold S T; rw [diagonal_mul_diagonal]; simp [hw]
  have t : (lattice w M)ᵀ * skew ℚ d * lattice w M = skew ℚ d := by
    change (fromBlocks S (S*M) 0 T)ᵀ * fromBlocks 0 1 (-1) 0 * fromBlocks S (S*M) 0 T =
      fromBlocks 0 1 (-1) 0
    have st : Sᵀ=S := by simp [S]
    have tt : Tᵀ=T := by simp [T]
    simp [fromBlocks_transpose,fromBlocks_multiply,transpose_mul,st,tt,hm,b,← Matrix.mul_assoc,
      a]
    rw [Matrix.mul_assoc,a,Matrix.mul_one,neg_add_cancel]
  rw [basis,tabulate_eq,omega_asQ,transpose_submatrix,submatrix_mul_equiv,
    submatrix_mul_equiv,t]

theorem regular (hw : ∀ i, w i ≠ 0) (hm : Mᵀ=M) : Regular (start w M) := by
  let F := basis w M
  let J := asQ (omega d)
  have det : F.det=1 := basis_det hw M
  have sym : Fᵀ*J*F=J := symplectic hw hm
  have orth : Jᵀ*J=1 := by
    unfold J
    rw [← asQ_t,← map_mul,omega_orth,map_one]
  have gr : (start w M).G = Fᵀ * F := start_G w M
  constructor
  · refine ⟨castMatrix F, ?_,?_⟩
    · rw [← DLog.RationalGeometry.cast_det, det,Rat.cast_one]
      exact one_ne_zero
    · rw [gr,DLog.RationalGeometry.cast_mul,DLog.RationalGeometry.cast_transpose]
  · rw [gr,det_mul,det_transpose,det,one_mul]
  · exact omega_skew _
  · exact isUnit_iff_exists_inv.mpr ⟨(omega d)ᵀ,mul_eq_one_comm.mp (omega_orth d)⟩
  · intro x y
    have c := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (F *ᵥ x) (J *ᵥ F *ᵥ y)
    simp only [sq] at c
    have norm (z : QV (rank d)) : (J *ᵥ z) ⬝ᵥ (J *ᵥ z) = z ⬝ᵥ z := by
      conv_lhs => lhs; rw [← vecMul_transpose J z]
      rw [← dotProduct_mulVec, mulVec_mulVec,orth,one_mulVec]
    have scalar (z : QV (rank d)) : z ⬝ᵥ (Fᵀ*F) *ᵥ z = (F *ᵥ z) ⬝ᵥ (F *ᵥ z) := by
      rw [← mulVec_mulVec,dotProduct_mulVec z,vecMul_transpose]
    change (x ⬝ᵥ J *ᵥ y)^2 ≤ _
    rw [gr, scalar,scalar,← sym,congr_form,← norm (F *ᵥ y),sq]
    exact c

end ECDLP.Gauss.Quotient.Ambient

