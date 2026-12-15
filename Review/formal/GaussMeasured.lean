import Review.formal.GaussMeter

/-!
# Instrumented Kannan reduction

This is a local instrumentation of the rational reduction from
DLog.Kannan, copyright 2026 Kaiyi Zhang, MIT (Review/port/LICENSE).
A recursive reduction returns its output and its log together. Search
uses the counted depth-first traversal. No child reduction is recomputed
to discover its cost. The count and logic fields can be erased.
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

def Solves (red : QMat n → Execution n) (N B D a e : ℕ) : Prop :=
  ∀ G, Call G N B D → Refines (red G) (reduce n G) N a e (cost n G) 0 (depth N n)


def meterTail (red : QMat n → Execution n) (G : QMat (n+1)) (x : Step (n+1)) :
    Execution (n+1) :=
  let y := red (project (change G x.matrix))
  let M := tabulate (x.matrix * onTail y.answer.matrix)
  let H := change G M
  let z := save (M * sizeReduce H) (x.finished && y.answer.finished)
  ⟨z,y.log.seq (Log.single H)⟩

def topPair (G : QMat (n+3)) :=
  let f := Fin.castLE (show 2 ≤ n+3 by omega)
  G.submatrix f f

def meterLoop (red : QMat (n+2) → Execution (n+2)) (G : QMat (n+3)) :
    ℕ → Step (n+3) → Execution (n+3)
  | 0,x => ⟨{x with finished := false},Log.empty⟩
  | f+1,x =>
    let y := meterTail red G x
    let H := change G y.answer.matrix
    if 3*H 0 0 ≤ 4*H 1 1 then y else
      let w := meterLoop red G f (shorten G y.answer)
      ⟨w.answer,y.log.seq ((Log.run (topPair H)).seq w.log)⟩

def meterFinish (red : QMat (n+2) → Execution (n+2)) (G : QMat (n+3)) (x : Step (n+3)) :
    Execution (n+3) :=
  let H := change G x.matrix
  let r := fullReport H
  let z := DLog.GramShortest.vector (n+3) r.best
  if z = first (n+3) then ⟨x,Log.enum H r⟩ else
    let M := tabulate (x.matrix * DLog.PrimitiveColumn.extend z)
    let J := change G M
    let y := meterTail red G (save (M * lll J) x.finished)
    ⟨y.answer,(Log.enum H r).seq ((Log.run J).seq y.log)⟩

def metered : (n : ℕ) → QMat n → Execution n
  | 0,G => ⟨save 1 true,Log.parent G Log.empty⟩
  | 1,G => ⟨save 1 true,Log.parent G Log.empty⟩
  | 2,G => ⟨save (DLog.RationalLLL.gauss G) true,Log.parent G (Log.run G)⟩
  | n+3,G =>
    let red := metered (n+2)
    let x := save (lll G) true
    let loop := meterLoop red G (4*(n+3)+4) x
    let fin := meterFinish red G loop.answer
    ⟨fin.answer,Log.parent G ((Log.run G).seq (loop.log.seq fin.log))⟩

section Tail
variable {red : QMat n → Execution n} {G : QMat (n+1)} {x : Step (n+1)}

theorem Held.lifted (r : Held G N B x) (h : Call G N B D) (v : Fits B a) (w : Fits D e) :
    Window (change G (Recursion.lifted G x.matrix)) N (localBits N a e) (maxDenBits N a e) := by
  have p := (r.changed h).projected
  exact ((h.window v w).lifted ((r.changed h).window v w) r.unit (p.window v w)
    ((p.turn (SVP.basis_unit p.valid) p.output).window v w)).2

set_option maxHeartbeats 600000 in
theorem Held.meter_tail (r : Held G N B x) (h : Call G N B D) (v : Fits B a) (w : Fits D e)
    (s : Solves red N B D a e) :
    Refines (meterTail red G x) (tailStep (reduce n) G x) N a e
      (cost n (project (change G x.matrix))) 1 (depth N n) := by
  have p := s _ (r.changed h).projected
  have t := (r.lifted h v w).single_log (depth N n)
  rw [meterTail]
  simp only [p.eq]
  exact ⟨rfl,by simpa only [Nat.add_zero,Nat.zero_add,Recursion.lifted,SVP.basis] using p.good.seq t⟩

end Tail
end ECDLP.Gauss.Quotient.Recursion
