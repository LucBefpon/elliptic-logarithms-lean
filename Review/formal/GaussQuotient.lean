import Review.formal.GaussSchur

/-!
# The quotient remains regular

The pairing only needs an upper Cauchy bound. Apply it to the first
basis vector and the minimum lift of a vector of the projected lattice.
This bounds a single diagonal entry of the projected inverse. Its
cofactor identity proves the determinant bound for the next quotient.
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

def State.child (s : State (n+2)) : State n :=
  ⟨tabulate (tail (project s.G)), tabulate (tail (tail s.J))⟩

@[simp] theorem State.child_G (s : State (n+2)) : s.child.G = tail (project s.G) := by
  simp [child]

@[simp] theorem State.child_J (s : State (n+2)) : s.child.J = tail (tail s.J) := by
  simp [child]

variable {s : State (n+2)}

theorem Paired.other (h : Paired s) (i : Fin n) : s.J i.succ.succ 0 = 0 := by
  have e : s.J i.succ.succ 0 = -s.J 0 i.succ.succ :=
    congrArg (fun A : ZMat (n+2) => A 0 i.succ.succ) h.regular.skew
  rw [e,h.zero,neg_zero]

theorem Paired.first (h : Paired s) (x : Fin (n+2) → ℤ) :
    (s.J *ᵥ x) 0 = x 1 := by
  change s.J 0 ⬝ᵥ x = x 1
  rw [dotProduct,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp [h.regular.self,h.partner,h.zero]

theorem Paired.firstQ (h : Paired s) (x : QV (n+2)) :
    (asQ s.J *ᵥ x) 0 = x 1 := by
  change asQ s.J 0 ⬝ᵥ x = x 1
  rw [dotProduct,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp [asQ,h.regular.self,h.partner,h.zero]

theorem Paired.unit (h : Paired s) : IsUnit s.child.J := by
  rw [State.child_J,← Matrix.mulVec_surjective_iff_isUnit]
  intro v
  obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr h.regular.unit (head 0 (head 0 v))
  have x1 : x 1 = 0 := (h.first _).symm.trans (by rw [hx,head_zero])
  refine ⟨fun i => x i.succ.succ,?_⟩
  funext i
  have g : (s.J *ᵥ x) i.succ.succ = v i := by rw [hx,head_succ,head_succ]
  change s.J i.succ.succ ⬝ᵥ x = _ at g
  rw [dotProduct,Fin.sum_univ_succ,Fin.sum_univ_succ] at g
  simpa [tail,Matrix.mulVec,dotProduct,h.other,x1] using g

theorem remove_pair {R : Type} [CommRing R] (A : Matrix (Fin (n+2)) (Fin (n+2)) R)
    (d : A 0 0 = 0) (r : ∀ i : Fin n, A 0 i.succ.succ = 0)
    (c : ∀ i : Fin n, A i.succ.succ 0 = 0)
    (a b : R) (x y : Fin n → R) :
    head a (head 0 x) ⬝ᵥ A *ᵥ head b (head 0 y) =
      x ⬝ᵥ tail (tail A) *ᵥ y := by
  rw [expand, embed, dot_head]
  have e : row A ⬝ᵥ head 0 y = 0 := by
    rw [dotProduct,Fin.sum_univ_succ]
    simp [row,r]
  simp [d,e,c]

theorem Paired.remove_int (h : Paired s) (a b : ℤ) (x y : Fin n → ℤ) :
    head a (head 0 x) ⬝ᵥ s.J *ᵥ head b (head 0 y) = x ⬝ᵥ s.child.J *ᵥ y := by
  rw [State.child_J]
  exact remove_pair _ (h.regular.self _) h.zero h.other a b x y

theorem Paired.remove_rat (h : Paired s) (a b : ℚ) (x y : QV n) :
    head a (head 0 x) ⬝ᵥ asQ s.J *ᵥ head b (head 0 y) =
      x ⬝ᵥ asQ s.child.J *ᵥ y := by
  rw [State.child_J]
  apply remove_pair (asQ s.J)
  · simp [asQ,h.regular.self]
  · simp [asQ,h.zero]
  · simp [asQ,h.other]

theorem Paired.child_bound (h : Paired s) : Compatible s.child.G (asQ s.child.J) := by
  intro x y
  let v := head (0:ℚ) x
  let w := head (0:ℚ) y
  have eq := h.regular.bound (head (minimizer s.G v) v) (head (minimizer s.G w) w)
  rw [minimum h.regular.valid,minimum h.regular.valid] at eq
  unfold v w at eq
  rw [h.remove_rat,embed,embed] at eq
  rw [State.child_G]
  exact eq

theorem Paired.inverse_bound (h : Paired s) : (project s.G)⁻¹ 0 0 ≤ s.G 0 0 := by
  let A := project s.G
  have vp : Valid A := DLog.ReductionSpec.project_valid h.regular.valid
  have ua : IsUnit A.det := isUnit_iff_ne_zero.mpr (SVP.pos vp).det_pos.ne'
  let z : QV (n+1) := Pi.single 0 1
  let x := A⁻¹ *ᵥ z
  have ax : A *ᵥ x = z := by
    unfold x
    rw [mulVec_mulVec, mul_nonsing_inv _ ua, one_mulVec]
  have x0 : x 0 = A⁻¹ 0 0 := by simp [x,z,Matrix.col]
  have main := h.regular.bound (Pi.single 0 1) (head (minimizer s.G x) x)
  rw [minimum h.regular.valid,single_dotProduct,h.firstQ,single_dotProduct] at main
  have qq : x ⬝ᵥ project s.G *ᵥ x = A⁻¹ 0 0 := by
    change x ⬝ᵥ A *ᵥ x = _
    rw [ax,show z=Pi.single 0 1 from rfl,dotProduct_single,x0,mul_one]
  rw [qq, show head (minimizer s.G x) x 1 = x 0 from rfl,x0,
    mulVec_single_one, Matrix.col_apply, one_mul,one_mul,pow_two] at main
  exact le_of_mul_le_mul_right main (SVP.pos vp).inv.diag_pos

theorem Paired.child_vol (h : Paired s) : s.child.G.det ≤ 1 := by
  have vp := DLog.ReductionSpec.project_valid h.regular.valid
  rw [State.child_G,det_tail vp]
  apply (mul_le_mul_of_nonneg_left h.inverse_bound (SVP.pos vp).det_pos.le).trans
  rw [mul_comm,← det_project h.regular.valid]
  exact h.regular.vol

theorem Paired.child (h : Paired s) : Regular s.child := by
  refine ⟨?_,h.child_vol,?_,h.unit,h.child_bound⟩
  · rw [State.child_G]
    apply SVP.valid_of_pos
    exact (SVP.real_pos (DLog.ReductionSpec.project_valid h.regular.valid)).submatrix
      (Fin.succ_injective _)
  · rw [State.child_J]
    ext i j
    exact congrArg (fun M : ZMat (n+2) => M i.succ.succ j.succ.succ) h.regular.skew

end ECDLP.Gauss.Quotient

