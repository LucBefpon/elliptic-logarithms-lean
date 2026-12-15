import Review.formal.GaussPartner

/-!
# Exact rational projection and one-coordinate rounding

Removing the first coordinate uses a Schur complement. The lift of a
quotient column is obtained by rounding the unconstrained minimizer in
that one coordinate. This form also defines the rational recursion.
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

variable {R : Type}

def head (x : R) (v : Fin n → R) : Fin (n+1) → R := Fin.cons x v

@[simp] theorem head_zero (x : R) (v : Fin n → R) : head x v 0 = x := rfl

@[simp] theorem head_succ (x : R) (v : Fin n → R) (i : Fin n) :
    head x v i.succ = v i := rfl

def tail (G : Matrix (Fin (n+1)) (Fin (n+1)) R) := G.submatrix Fin.succ Fin.succ

def row (G : Matrix (Fin (n+1)) (Fin (n+1)) R) (i : Fin n) := G 0 i.succ

variable [CommRing R]

theorem dot_head (a : R) (x : Fin n → R) (v : Fin (n+1) → R) :
    head a x ⬝ᵥ v = a*v 0 + x ⬝ᵥ (fun i => v i.succ) := by
  rw [dotProduct,Fin.sum_univ_succ]
  rfl

theorem mul_head (G : Matrix (Fin (n+1)) (Fin (n+1)) R) (b : R)
    (y : Fin n → R) (j : Fin (n+1)) :
    (G *ᵥ head b y) j = G j 0*b + (fun i : Fin n => G j i.succ) ⬝ᵥ y := by
  change (G j) ⬝ᵥ head b y = _
  rw [dotProduct,Fin.sum_univ_succ]
  rfl

theorem expand (G : Matrix (Fin (n+1)) (Fin (n+1)) R) (a b : R) (x y : Fin n → R) :
    head a x ⬝ᵥ G *ᵥ head b y =
      a*(G 0 0*b + row G ⬝ᵥ y) + (x ⬝ᵥ (fun i => G i.succ 0))*b +
        x ⬝ᵥ tail G *ᵥ y := by
  rw [dot_head,mul_head]
  simp_rw [mul_head]
  unfold dotProduct
  simp only [mul_add,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]
  unfold tail row
  simp only [add_assoc]
  rfl

theorem embed (G : Matrix (Fin (n+1)) (Fin (n+1)) R) (x y : Fin n → R) :
    head 0 x ⬝ᵥ G *ᵥ head 0 y = x ⬝ᵥ tail G *ᵥ y := by
  simp [expand]

theorem project_entry (G : QMat (n+1)) (i j : Fin n) :
    project G i j = G i.succ j.succ - G i.succ 0 * G 0 j.succ / G 0 0 := by
  simp [project]

theorem project_mul (G : QMat (n+1)) (x y : QV n) :
    x ⬝ᵥ project G *ᵥ y = x ⬝ᵥ tail G *ᵥ y -
      (x ⬝ᵥ (fun i => G i.succ 0)) * (row G ⬝ᵥ y) / G 0 0 := by
  have e (i : Fin n) : (project G *ᵥ y) i = (tail G *ᵥ y) i -
      G i.succ 0*(row G ⬝ᵥ y)/G 0 0 := by
    simp only [Matrix.mulVec,dotProduct,project_entry,tail,submatrix_apply,row,sub_mul,
      Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [dotProduct,dotProduct,dotProduct]
  simp only [e,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

def minimizer (G : QMat (n+1)) (x : QV n) : ℚ := -(row G ⬝ᵥ x) / G 0 0

theorem splitting {G : QMat (n+1)} (h : Valid G) (a : ℚ) (x : QV n) :
    head a x ⬝ᵥ G *ᵥ head a x = x ⬝ᵥ project G *ᵥ x + G 0 0 * (a-minimizer G x)^2 := by
  have hn : G 0 0 ≠ 0 := (SVP.pos h).diag_pos.ne'
  have e : (fun i : Fin n => G i.succ 0) = row G := by
    funext i
    exact congrArg (fun B : QMat (n+1) => B 0 i.succ) (SVP.symm h)
  rw [expand,project_mul,e,dotProduct_comm x (row G),minimizer]
  field_simp
  ring

theorem minimum {G : QMat (n+1)} (h : Valid G) (x : QV n) :
    head (minimizer G x) x ⬝ᵥ G *ᵥ head (minimizer G x) x = x ⬝ᵥ project G *ᵥ x := by
  simp [splitting h]

theorem det_project {G : QMat (n+1)} (h : Valid G) :
    G.det = G 0 0 * (project G).det := by
  have eq : DLog.RationalLLL.project G (DLog.RationalLLL.coefficients G) = project G := by
    ext i j
    simp [DLog.RationalLLL.project,DLog.RationalLLL.coefficients,project_entry,mul_div_assoc]
  rw [DLog.RationalLLL.det_eq_pivot_mul h,eq]

theorem det_tail {G : QMat (n+1)} (h : Valid G) :
    (tail G).det = G.det * G⁻¹ 0 0 := by
  have ne := (SVP.pos h).det_pos.ne'
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ ne, one_mul, Matrix.adjugate_fin_succ_eq_det_submatrix,
    Fin.succAbove_zero]
  simp [tail]

end ECDLP.Gauss.Quotient

