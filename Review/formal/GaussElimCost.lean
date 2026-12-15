import Review.formal.GaussTables

/-!
# Measured Gaussian elimination over the rationals

The elimination rule and sign argument adapt DLog.FastMatrix, copyright
2026 Kaiyi Zhang, MIT (Review/port/LICENSE). This version uses the direct
three-operation Schur entry. It scans at most n rows, counts one rational
test or arithmetic operation per unit, and charges for all retained input
matrices even if the parent matrix could be freed earlier. The cells
counted here are scalar registers, before encoding them in binary.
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


structure Elim where
  value : ℚ
  operations : ℕ
  cells : ℕ
  inputs : Check → Prop

def swapRows (G : QMat (n+1)) (i : Fin (n+1)) := G.submatrix (Equiv.swap 0 i) id

def signed (G : QMat (n+1)) (i : Fin (n+1)) :=
  if i = 0 then swapRows G i 0 0 else -swapRows G i 0 0

def phaseCells (n : ℕ) := n*n + n + 8
def phaseOps (n : ℕ) := n + 3*(n*n) + 2

def eliminate : (n : ℕ) → QMat n → Elim
  | 0,G => ⟨1,0,1,fun P => P 0 G⟩
  | n+1,G =>
    match (List.finRange (n+1)).find? (fun i => decide (G i 0 ≠ 0)) with
    | none => ⟨0,n+1,phaseCells (n+1),fun P => P (n+1) G⟩
    | some i =>
      let A := swapRows G i
      let r := eliminate n (project A)
      ⟨signed G i * r.value, n+1+3*(n*n)+2+r.operations,phaseCells (n+1)+r.cells,
        fun P => P (n+1) G ∧ P (n+1) A ∧ r.inputs P⟩

theorem signed_spec (G : QMat (n+1)) (i : Fin (n+1)) (p : G i 0 ≠ 0) :
    signed G i * (project (swapRows G i)).det = G.det := by
  have h : swapRows G i 0 0 ≠ 0 := by simpa [swapRows] using p
  have e := (pivot_factor _ h).symm.trans (Matrix.det_permute (Equiv.swap 0 i) G)
  rw [signed]
  by_cases a : i = 0
  · rw [ite_eq_left a,e,a]
    simp
  · rw [ite_eq_right a,neg_mul,e,Equiv.Perm.sign_swap (Ne.symm a)]
    simp

structure ElimBound (z : Elim) (G : QMat n) (N a e : ℕ) : Prop where
  exact_value : z.value = G.det
  work : z.operations ≤ n*phaseOps N
  cells : z.cells ≤ n*phaseCells N+1
  inputs : z.inputs (fun _ M => Range M N (minorBits N a e) (blockDenBits N a e))

theorem phase_le (r : n ≤ N) : phaseCells n ≤ phaseCells N := by
  unfold phaseCells
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul r r) r) _

theorem phase_work (r : n+1 ≤ N) : n+1+3*(n*n)+2 ≤ phaseOps N := by
  unfold phaseOps
  have t := Nat.le_of_succ_le r
  exact Nat.add_le_add_right (Nat.add_le_add r (Nat.mul_le_mul_left _ (Nat.mul_le_mul t t))) _

theorem Stage.eliminated (r : Stage H n G) (h : Range H N a e) :
    ElimBound (eliminate n G) G N a e := by
  induction n with
  | zero =>
    rw [eliminate]
    exact ⟨Matrix.det_fin_zero.symm,by simp,by simp,r.bound h⟩
  | succ n ih =>
    have g := r.bound h
    have w := phase_work g.rank
    have s := phase_le g.rank
    rw [eliminate]
    split
    · rename_i q
      have e : G.det = 0 := by
        apply Matrix.det_eq_zero_of_column_eq_zero 0
        intro i
        simpa using List.find?_eq_none.mp q i (List.mem_finRange i)
      refine ⟨e.symm,?_,?_,g⟩
      · change n+1 ≤ _
        rw [Nat.succ_mul]
        omega
      · change phaseCells (n+1) ≤ _
        rw [Nat.succ_mul]
        omega
    · rename_i i q
      have l : G i 0 ≠ 0 := by simpa using List.find?_some q
      have p : swapRows G i 0 0 ≠ 0 := by simpa [swapRows] using l
      have v : Stage H (n+1) (swapRows G i) := r.shuffle le_rfl _ _
      have t := ih (v.pivot p)
      refine ⟨?_,?_,?_,g,v.bound h,t.inputs⟩
      · exact (congrArg (signed G i * ·) t.exact_value).trans (signed_spec G i l)
      · dsimp only
        rw [Nat.succ_mul n (phaseOps N),Nat.add_comm (n*phaseOps N)]
        exact Nat.add_le_add w t.work
      · dsimp only
        rw [Nat.succ_mul]
        have := t.cells
        omega

theorem Range.eliminate (h : Range G N a e) :
    ElimBound (Recursion.eliminate n G) G N a e ∧
    (Recursion.eliminate n G).value = DLog.FastMatrix.det G := by
  have g := Stage.start.eliminated h
  exact ⟨g,g.exact_value.trans (det_eq G).symm⟩

theorem Range.schur_values {G : QMat (n+1)} (h : Range G N a e) (i j : Fin n) :
    Digit (G i.succ 0 * G 0 j.succ / G 0 0) (a+a+(e+a)) (e+e+(e+a)) ∧
    Digit (project G i j) (max a (a+a+(e+a))+1) (e+(e+e+(e+a))) := by
  rw [project_entry,div_eq_mul_inv]
  have g := ((h.digit i.succ 0).mul (h.digit 0 j.succ)).mul (h.digit 0 0).inv
  exact ⟨g,(h.digit i.succ j.succ).sub g⟩

end ECDLP.Gauss.Quotient.Recursion
