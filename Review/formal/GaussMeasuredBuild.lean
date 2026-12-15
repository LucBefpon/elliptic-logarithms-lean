import Review.formal.GaussMetered

/-!
# Measured frame construction at the packet input

Each outer quotient performs exactly one measured reduction, then
continues with its output. This proves a bound on routine invocations
plus all scheduled LLL iterations, separately from bit-operation prices.
Depth here counts simultaneous quotient, reduction and search frames.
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


def Log.outer (x : Log) : Log := ⟨x.count,x.charge,x.peak+1,x.accepts⟩

theorem FitsLog.outer {x : Log} (h : FitsLog x N a e v j d) :
    FitsLog x.outer N a e v j (d+1) :=
  ⟨h.accepts,h.count,h.charge,Nat.succ_le_succ h.peak⟩

def buildLog : (d : ℕ) → State (rank d) → Columns (rank d) d × Log
  | 0,_ => (0,Log.empty)
  | d+1,s =>
    let r := metered (rank d+2) s.G
    let M := r.answer.matrix
    let U := tabulate (M * onTail (s.turn M).adjust)
    let t := s.turn U
    let child := buildLog d t.child
    (store (U * store (complete t.G child.1)),(r.log.seq child.2).outer)

theorem buildLog_next {t : State (rank d+2)}
    (h : (metered (rank d+2) t.G).answer = reduce (rank d+2) t.G) :
    buildLog (d+1) t =
      (store (t.prepare * store (complete (t.turn t.prepare).G (buildLog d (nextState t)).1)),
      ((metered (rank d+2) t.G).log.seq (buildLog d (nextState t)).2).outer) := by
  let r := metered (rank d+2) t.G
  let f (M : ZMat (rank d+2)) := tabulate (M * onTail (t.turn M).adjust)
  change (store (f r.answer.matrix * store (complete (t.turn (f r.answer.matrix)).G
    (buildLog d (t.turn (f r.answer.matrix)).child).1)),
    (r.log.seq (buildLog d (t.turn (f r.answer.matrix)).child).2).outer) = _
  have e : f r.answer.matrix = t.prepare := by
    dsimp only [r]
    rw [h]
    rfl
  rw [e]
  rfl

set_option maxHeartbeats 750000 in
theorem outer_spec {S : State N} {t : State (rank d)} (r : Reached S (rank d) t)
    (hs : Regular S) (hd : 0 < D) (hi : Clears D S.G) (hg : QLimit S.G A)
    (hD : Fits D e) (hA : Fits A a) :
    (buildLog d t).1 = build d t ∧
    FitsLog (buildLog d t).2 N (localBits N (stateBits N e a) (denBits N e))
      (maxDenBits N (stateBits N e a) (denBits N e)) (nodes d t) 0 (depth N N+d) := by
  induction d with
  | zero => exact ⟨rfl,FitsLog.empty _ _ _ _⟩
  | succ d ih =>
    change State (rank d+2) at t
    change Reached S (rank d+2) t at r
    have p := metered_on_outer r hs hd hi hg hD hA
    have n := (r.invariant hs hd hi).1
    obtain ⟨eq,b⟩ := ih r.step
    rw [buildLog_next p.eq]
    simp only [eq]
    have q : depth N (rank d+2) ≤ depth N N+d :=
      (Nat.add_le_add_left n _).trans (Nat.le_add_right _ _)
    exact ⟨rfl,((p.good.raise le_rfl q).seq b).outer⟩

def nodeCap (d : ℕ) := d*(32*(2*d+1))^(2*d)
def routineCap (d a e : ℕ) := nodeCap d + nodeCap d * maxJobs (2*d) * toll (2*d) a e + d

theorem FitsLog.routines {x : Log} (h : FitsLog x (2*d) a e v 0 j) (p : v ≤ nodeCap d) :
    x.count+x.charge+d ≤ routineCap d a e := by
  rw [routineCap,h.count]
  have q := h.charge
  rw [Nat.add_zero] at q
  exact Nat.add_le_add_right (Nat.add_le_add p <|
    q.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ p))) _

def nodeBits (d : ℕ) := d + (5+(2*d+1))*(2*d)

theorem node_fits (d : ℕ) : Fits (nodeCap d) (nodeBits d) :=
  (Fits.self d).mul (((show Fits 32 5 from le_rfl).mul (Fits.self (2*d+1))).pow _)

end ECDLP.Gauss.Quotient.Recursion

namespace ECDLP.Gauss.Quotient.Ambient
open Matrix Recursion
open DLog.RationalGeometry (QMat QV)
open scoped Matrix

variable {d b : ℕ} {w : QV d} {M : QMat d}

def totalCap (d b : ℕ) := routineCap d (workGramBits d b) (kernelDenBits d b)

theorem measured_build (hw : ∀ i, w i ≠ 0) (hm : Mᵀ=M) (h : Input w M (2^b)) :
    let u := buildLog d (start w M)
    u.1 = build d (start w M) ∧
    u.2.accepts (Recursion.limit (2*d) (workGramBits d b) (kernelDenBits d b)) ∧
    u.2.count = nodes d (start w M) ∧
    u.2.count + u.2.charge + d ≤ totalCap d b ∧
    u.2.peak ≤ 5*d + 1 := by
  obtain ⟨f,g⟩ := outer_spec Reached.start (regular hw hm) (gramDen_pos w M) (clears w M)
    (h.bound hw).gram (h.den_fits hw) (input_fits d b)
  generalize hy : (buildLog d (start w M)).2 = y at g
  rw [rank_eq d,← hy] at g
  exact ⟨f,g.accepts,g.count,g.routines (construction d (regular hw hm)).2,
    g.peak.trans (by unfold depth; omega)⟩

end ECDLP.Gauss.Quotient.Ambient
