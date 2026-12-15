import Review.formal.GaussMinors

/-!
# One Schur projection consumes one column of the invariant

Even when the two sides of a minor are distinct and the minor is
singular, the bordered determinant factors through the pivot. This
explains why the common factors grow by a product of small pivots,
without a power depending on the rank of the minor.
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


/-- Adapted from the nonzero pivot argument in DLog.FastMatrix.det_schur,
copyright 2026 Kaiyi Zhang, MIT (see Review/port/LICENSE). -/
theorem pivot_factor (B : QMat (n+1)) (h : B 0 0 ≠ 0) :
    B.det = B 0 0 * (project B).det := by
  let c := fun i : Fin (n+1) => if i = 0 then 0 else -(B i 0 / B 0 0)
  let T : QMat (n+1) := Matrix.of fun i j => B i j + c i * B 0 j
  have ht : T.det = B.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) (fun _ _ => rfl)
  have hz (i : Fin (n+1)) (hi : i ≠ 0) : T i 0 = 0 := by
    simp [T,c,hi,div_mul_cancel₀ _ h]
  have hs : T.submatrix Fin.succ Fin.succ = project B := by
    ext i j
    simp [T,c,project_entry]
    ring
  rw [← ht,Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
  · rw [Fin.succAbove_zero,hs]
    simp [T,c]
  · intro i _ hi
    rw [hz i hi,mul_zero,zero_mul]
  · simp

def border (X : Columns n k) : Columns (n+2) (k+1) :=
  (Matrix.of (head (head 1 0) (fun j => head 0 (head 0 (X.col j)))))ᵀ

theorem rat_head (a : ℤ) (x : Fin n → ℤ) :
    ratVec (head a x) = head (a:ℚ) (ratVec x) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem border_zero (X : Columns n k) : ratVec ((border X).col 0) = head 1 0 := by
  change ratVec (head 1 (0 : Fin (n+1) → ℤ)) = _
  rw [rat_head,Int.cast_one]
  congr 1

theorem border_succ (X : Columns n k) (j : Fin k) :
    ratVec ((border X).col j.succ) = head 0 (head 0 (ratVec (X.col j))) := by
  change ratVec (head 0 (head 0 (X.col j))) = _
  rw [rat_head,rat_head,Int.cast_zero]

theorem mixed_first (G : QMat (n+2)) (X Y : Columns n k) :
    mixed G (border X) (border Y) 0 0 = G 0 0 := by
  simp [mixed_entry,border_zero,expand]

theorem mixed_project (G : QMat (n+2)) (X Y : Columns n k) :
    project (mixed G (border X) (border Y)) = mixed (tail (project G)) X Y := by
  ext i j
  rw [project_entry,mixed_first,mixed_entry,mixed_entry,mixed_entry,mixed_entry,
      border_zero,border_zero,border_succ,border_succ,← embed (project G),project_mul]
  simp [expand]

theorem Volume.child {s : State (n+2)} (h : Volume s.G D L) (hD : 0 < D) (hL : 0 < L)
    (hp : 0 < s.G 0 0) :
    ∃ T : ℕ, 0 < T ∧ (T:ℚ) = L*D*s.G 0 0 ∧ Volume s.child.G D T := by
  have p := h.clears 0 0
  rw [Nat.cast_mul] at p
  obtain ⟨T,hT,e⟩ := p.positive (by positivity)
  refine ⟨T,hT,e.symm,?_⟩
  intro k X Y
  have b := h (k+1) (border X) (border Y)
  have nz : mixed s.G (border X) (border Y) 0 0 ≠ 0 :=
    (mixed_first _ _ _).trans_ne hp.ne'
  rw [pivot_factor _ nz,mixed_first,mixed_project,pow_succ] at b
  rw [← e,State.child_G]
  convert b using 1
  ring

theorem Volume.nextState {s : State (n+2)} (h : Volume s.G D L) (hD : 0 < D) (hL : 0 < L)
    (hs : Regular s) :
    ∃ T : ℕ, 0 < T ∧ T ≤ L*D*(n+2) ∧ Volume (nextState s).G D T := by
  obtain ⟨hr,hb⟩ := hs.prepare
  have hp : 0 < (s.turn s.prepare).G 0 0 := (SVP.pos hr.regular.valid).diag_pos
  obtain ⟨T,hT,e,vol⟩ := (h.turn s.prepare).child hD hL hp
  refine ⟨T,hT,?_,vol⟩
  rw [← Nat.cast_le (α:=ℚ),e,Nat.cast_mul,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end ECDLP.Gauss.Quotient
