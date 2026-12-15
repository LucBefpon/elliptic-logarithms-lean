import Review.formal.GaussMeterLoop

/-!
# Verification of the whole measured recursive Kannan reduction

The exact same change of basis and finished flag are returned. Its log
tracks every call, enumeration visit, entry into size reduction, and LLL
or Gauss fuel, including the optional restart. All matrices in the log
satisfy the same polynomial height bounds.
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


theorem cost_order (x y z : ℕ) : 1 + (x + (y + z)) = 1+x+z+y := by omega

set_option maxHeartbeats 1200000 in
theorem metered_spec (v : Fits B a) (w : Fits D e) (n : ℕ) :
    Solves (metered n) N B D a e := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G h
    have q := (h.window v w).widen
    match n with
    | 0 =>
      rw [metered,reduce,cost]
      exact ⟨rfl,(FitsLog.empty _ _ _ N).parent q (by unfold maxJobs; omega)⟩
    | 1 =>
      rw [metered,reduce,cost]
      exact ⟨rfl,(FitsLog.empty _ _ _ (N+1)).parent q (by unfold maxJobs; omega)⟩
    | 2 =>
      rw [metered,reduce,cost]
      exact ⟨rfl,(q.run_log (N+2)).parent q (by unfold maxJobs; omega)⟩
    | n+3 =>
      have s := ih (n+2) (by omega)
      obtain ⟨loop,r⟩ := h.initial.meter_loop h v w s (4*(n+3)+4)
      have fin := r.meter_finish h v w s
      rw [metered,reduce,cost]
      simp only [loop.eq]
      refine ⟨fin.eq,?_⟩
      have t := ((q.run_log (depth N (n+2))).seq (loop.good.seq fin.good)).parent q
        (by unfold maxJobs; have := h.rank; omega)
      rw [Nat.zero_add,cost_order] at t
      exact t

theorem metered_on_outer {S : State N} {t : State n} (r : Reached S n t)
    (hs : Regular S) (hd : 0 < D) (hi : Clears D S.G) (hg : QLimit S.G A)
    (hD : Fits D e) (hA : Fits A a) :
    Refines (metered n t.G) (reduce n t.G) N (stateBits N e a) (denBits N e)
      (cost n t.G) 0 (depth N n) := by
  obtain ⟨dim,ht,_⟩ := r.invariant hs hd hi
  obtain ⟨E,p,b,c,_⟩ := r.common hs hd hi
  have call := Call.start dim p ht.valid (r.limit hs hd hi hg).1 c
  exact metered_spec (hD.state hA _) ((hD.den _).down b) n _ call

end ECDLP.Gauss.Quotient.Recursion

namespace ECDLP.Gauss.Quotient.Ambient
open Matrix Recursion
open DLog.RationalGeometry (QMat QV)
open DLog.ReductionSpec (cost)
open scoped Matrix

variable {d n b : ℕ} {w : QV d} {M : QMat d}

def workGramBits (d b : ℕ) := workBits (2*d) (kernelBits d b) (kernelDenBits d b)

theorem metered_call (hw : ∀ i, w i ≠ 0) (hm : Mᵀ=M) (h : Input w M (2^b))
    {t : State n} (r : Reached (start w M) n t) :
    (metered n t.G).answer = DLog.Kannan.reduce n t.G ∧
    FitsLog (metered n t.G).log (2*d) (workGramBits d b) (kernelDenBits d b)
      (cost n t.G) 0 (depth (2*d) n) := by
  have p := metered_on_outer r (regular hw hm) (gramDen_pos w M) (clears w M)
    (h.bound hw).gram (h.den_fits hw) (input_fits d b)
  have g := p.good
  rw [rank_eq] at g
  exact ⟨p.eq,g⟩

end ECDLP.Gauss.Quotient.Ambient
