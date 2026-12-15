import Review.formal.GaussPairLimit

/-!
# Common mixed-minor scaling for the ordinary Kannan projection

This version retains every projected column. Unlike the outer recursion,
the intermediate Gram determinant need not be at most one. Bounded
pivots alone suffice for a uniform common denominator.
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


def rim (X : Columns n k) : Columns (n+1) (k+1) :=
  (Matrix.of (head (head 1 0) (fun j => head 0 (X.col j))))ᵀ

theorem rim_zero (X : Columns n k) : ratVec ((rim X).col 0) = head 1 0 := by
  change ratVec (head 1 (0 : Fin n → ℤ)) = _
  rw [rat_head,Int.cast_one]
  congr 1

theorem rim_succ (X : Columns n k) (j : Fin k) :
    ratVec ((rim X).col j.succ) = head 0 (ratVec (X.col j)) := by
  change ratVec (head 0 (X.col j)) = _
  rw [rat_head,Int.cast_zero]

theorem rim_first (G : QMat (n+1)) (X Y : Columns n k) :
    mixed G (rim X) (rim Y) 0 0 = G 0 0 := by
  simp [mixed_entry,rim_zero,expand]

theorem rim_project (G : QMat (n+1)) (X Y : Columns n k) :
    project (mixed G (rim X) (rim Y)) = mixed (project G) X Y := by
  ext i j
  rw [project_entry,rim_first,mixed_entry,mixed_entry,mixed_entry,mixed_entry,
      rim_zero,rim_zero,rim_succ,rim_succ,project_mul]
  simp [expand]

theorem Volume.change (h : Volume G D L) (U : ZMat n) :
    Volume (DLog.GramMatrix.change G U) D L := h.turn (s:=⟨G,0⟩) U

theorem Volume.project {G : QMat (n+1)} (h : Volume G D L) (hD : 0 < D) (hL : 0 < L)
    (hg : Valid G) (hb : G 0 0 ≤ (B:ℚ)) :
    ∃ T : ℕ, 0 < T ∧ T ≤ L*D*B ∧ Volume (DLog.Kannan.project G) D T := by
  have hp : 0 < G 0 0 := (SVP.pos hg).diag_pos
  have p := h.clears 0 0
  rw [Nat.cast_mul] at p
  obtain ⟨T,hT,e⟩ := p.positive (by positivity)
  refine ⟨T,hT,?_,?_⟩
  · rw [← Nat.cast_le (α:=ℚ),←e,Nat.cast_mul,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  intro k X Y
  have b := h (k+1) (rim X) (rim Y)
  have nz : mixed G (rim X) (rim Y) 0 0 ≠ 0 := (rim_first _ _ _).trans_ne hp.ne'
  rw [pivot_factor _ nz,rim_first,rim_project,pow_succ] at b
  rw [← e]
  convert b using 1
  ring

theorem Clears.change (h : Clears D G) (U : ZMat n) :
    Clears D (DLog.GramMatrix.change G U) := by
  simpa only [one_mul] using (h.volume.change U).clears

end ECDLP.Gauss.Quotient
