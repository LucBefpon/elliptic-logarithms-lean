import Review.formal.GaussMeasured

/-!
# Refinement and accounting of the quasi-HKZ loop and final insertion

The failed-pair branch is charged for a planar Gauss run. The improving
search branch also pays for a fresh LLL run and a final projected call.
The no-improvement branch returns the input directly.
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

open DLog.ReductionSpec (loopWork lastWork cost pair)
open DLog.Kannan (finish)
variable {v w r s d j l : ℕ}

variable {red : QMat (n+2) → Execution (n+2)} {G : QMat (n+3)} {x : Step (n+3)}


set_option maxHeartbeats 900000 in
theorem Running.meter_loop (r : Running G N B x) (h : Call G N B D) (v : Fits B a) (w : Fits D e)
    (s : Solves red N B D a e) (f : ℕ) :
    Refines (meterLoop red G f x) (improve (reduce (n+2)) G f x) N a e
      (loopWork (reduce (n+2)) (cost (n+2)) G f x) (2*f) (depth N (n+2)) ∧
    Held G N B (improve (reduce (n+2)) G f x) := by
  induction f generalizing x with
  | zero =>
    rw [meterLoop,improve,loopWork,Nat.mul_zero]
    exact ⟨⟨rfl,FitsLog.empty _ _ _ _⟩,r.unit,r.gram⟩
  | succ f ih =>
    have p := r.held.meter_tail h v w s
    let y := tailStep (reduce (n+2)) G x
    have q : Running G N B y := (r.tail h).1
    have g := ((q.window h v w).leading (show 2 ≤ n+3 by omega)).widen.run_log (depth N (n+2))
    rw [meterLoop,improve,loopWork]
    simp only [p.eq]
    by_cases ok : 3*change G y.matrix 0 0 ≤ 4*change G y.matrix 1 1
    · rw [ite_eq_left ok,ite_eq_left ok,ite_eq_left ok]
      exact ⟨⟨p.eq,p.good.raise (by omega) le_rfl⟩,q.held⟩
    · rw [ite_eq_right ok,ite_eq_right ok,ite_eq_right ok]
      obtain ⟨z,held⟩ := ih (r.shorten h)
      have m := p.good.seq (g.seq z.good)
      rw [Nat.zero_add] at m
      exact ⟨⟨z.eq,m.raise (by omega) le_rfl⟩,held⟩

theorem Held.restart {U : ZMat (n+3)} (h : Call G N B D) (u : IsUnit U) (flag : Bool) :
    Held G N B (save (U*lll (change G U)) flag) := by
  have r := (h.restart u).held
  refine ⟨?_,?_⟩
  · simpa only [save_matrix] using r.unit
  · simpa only [save_matrix] using r.gram

set_option maxHeartbeats 1000000 in
theorem Held.meter_finish (r : Held G N B x) (h : Call G N B D) (v : Fits B a) (w : Fits D e)
    (s : Solves red N B D a e) :
    Refines (meterFinish red G x) (finish (reduce (n+2)) G x) N a e
      (DLog.QuasiNodes.nodes (change G x.matrix) + lastWork (cost (n+2)) G x) 3 (depth N (n+2)) := by
  let H := change G x.matrix
  have q := (r.changed h).window v w
  have p := q.widen.enum_log (depth N (n+2)) (Nat.le_add_right _ _)
  rw [meterFinish,finish,lastWork]
  simp only [q.traversal.1]
  by_cases ok : search H = first (n+3)
  · rw [ite_eq_left ok,ite_eq_left ok,ite_eq_left ok]
    exact ⟨rfl,p.raise (by decide) le_rfl⟩
  · rw [ite_eq_right ok,ite_eq_right ok,ite_eq_right ok]
    let M := completed G x.matrix
    have u : IsUnit M := by
      rw [show M = tabulate (x.matrix * DLog.PrimitiveColumn.extend (search H)) from rfl,tabulate_eq]
      exact r.unit.mul (DLog.PrimitiveColumn.extend_unit _)
    have l := ((h.window v w).completed q r.unit (by omega)).2.run_log (depth N (n+2))
    have y := (Held.restart h u x.finished).meter_tail h v w s
    have t := p.seq (l.seq y.good)
    rw [Nat.zero_add,save_matrix] at t
    exact ⟨y.eq,t⟩

end ECDLP.Gauss.Quotient.Recursion
