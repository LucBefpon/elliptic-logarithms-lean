import Review.formal.GaussElimCost

/-!
# Cofactors and inverses, including the singular case

For a nonempty matrix evaluate one determinant and all deletion minors.
The inverse formula is total over the rationals. Counting the sum of all
minor workspaces overestimates the peak. This permits simultaneous storage
of all the results, or a sequential implementation.
-/

namespace ECDLP.Gauss.Quotient.Recursion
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

open DLog.RationalLLL (lll lll_isUnit)
open DLog.ReductionSpec (reduce_correct shorten)
open DLog.Kannan (save_matrix)

open DLog.RationalLLL (denominator potential fuel sweep sizeReduce readTable)
variable {a b e : ℕ}

variable {x y : ℚ} {c f : ℕ}

variable {H : QMat m}
open DLog.FastMatrix (det_eq)


abbrev Records (n : ℕ) := Vector (Vector Elim n) n

@[noinline] def deletions (G : QMat (n+1)) : Records (n+1) :=
  Vector.ofFn fun i : Fin (n+1) => Vector.ofFn fun j : Fin (n+1) =>
    eliminate n (G.submatrix j.succAbove i.succAbove)

def entry (T : Records n) (i j : Fin n) := (T.get i).get j

theorem entry_eq (G : QMat (n+1)) (i j : Fin (n+1)) :
    entry (deletions G) i j = eliminate n (G.submatrix j.succAbove i.succAbove) := by
  simp [entry,deletions]

def cofactorMatrix (T : Records n) : QMat n := tabulate (Matrix.of fun i j =>
  (-1:ℚ)^(j.val+i.val) * (entry T i j).value)

def inverseMatrix (r : Elim) (T : Records n) : QMat n :=
  tabulate (r.value⁻¹ • cofactorMatrix T)

def inverseOps (r : Elim) (T : Records n) :=
  r.operations + 1 + ∑ i, ∑ j, ((entry T i j).operations + (n+n+2))

def inverseCells (r : Elim) (T : Records n) :=
  r.cells + 1 + ∑ i, ∑ j, ((entry T i j).cells + 4)

def inverseOpsCap (N : ℕ) := N * phaseOps N + 1 + N * (N * (N*phaseOps N + (N+N+2)))
def inverseCellsCap (N : ℕ) := N * phaseCells N + 1 + 1 + N * (N * (N*phaseCells N+1 + 4))

section PositiveRank
variable {G : QMat (n+1)}

theorem Range.deletion (h : Range G N a e) (i j : Fin (n+1)) :
    ElimBound (entry (deletions G) i j) (G.submatrix j.succAbove i.succAbove) N a e := by
  rw [entry_eq]
  exact (h.restrict (Nat.le_succ _) _ _).eliminate.1

theorem Range.cofactorMatrix (h : Range G N a e) :
    Recursion.cofactorMatrix (deletions G) = G.adjugate := by
  rw [Recursion.cofactorMatrix,tabulate_eq]
  ext i j
  rw [of_apply,(h.deletion i j).exact_value,Matrix.adjugate_fin_succ_eq_det_submatrix]

theorem Range.inverseMatrix (h : Range G N a e) :
    Recursion.inverseMatrix (Recursion.eliminate (n+1) G) (deletions G) =
    DLog.RationalGeometry.inverse G := by
  rw [Recursion.inverseMatrix,tabulate_eq,h.cofactorMatrix,h.eliminate.1.exact_value,
    DLog.RationalGeometry.inverse_eq,Matrix.inv_def,Ring.inverse_eq_inv]

theorem sum_le {F : Fin n → ℕ} (p : n ≤ N) (h : ∀ i, F i ≤ k) :
    ∑ i, F i ≤ N*k := by
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)).trans
  simpa using Nat.mul_le_mul_right k p

theorem Range.inverse_cost (h : Range G N a e) :
    inverseOps (Recursion.eliminate (n+1) G) (deletions G) ≤ inverseOpsCap N ∧
    inverseCells (Recursion.eliminate (n+1) G) (deletions G) ≤ inverseCellsCap N := by
  have p := h.rank
  have u := h.eliminate.1
  have q := Nat.le_of_succ_le p
  constructor
  · refine Nat.add_le_add (Nat.add_le_add_right (u.work.trans (Nat.mul_le_mul_right _ p)) 1) ?_
    apply sum_le p
    intro i
    apply sum_le p
    intro j
    exact Nat.add_le_add ((h.deletion i j).work.trans (Nat.mul_le_mul_right _ q)) (by omega)
  · refine Nat.add_le_add (Nat.add_le_add_right (u.cells.trans <|
      Nat.add_le_add_right (Nat.mul_le_mul_right _ p) 1) 1) ?_
    apply sum_le p
    intro i
    apply sum_le p
    intro j
    exact Nat.add_le_add_right ((h.deletion i j).cells.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ q) 1)) 4

end PositiveRank

theorem integer_range {M : ZMat n} (h : ZLimit M (2^a)) (p : n ≤ N) :
    Range ((Int.castRingHom ℚ).mapMatrix M) N a 0 := by
  refine ⟨p,h.toQ,1,one_pos,le_rfl,?_⟩
  intro i j
  exact ⟨M i j,by simp [RingHom.mapMatrix_apply]⟩

end ECDLP.Gauss.Quotient.Recursion
