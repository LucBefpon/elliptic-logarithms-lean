import Review.formal.GaussProject

/-!
# An invariant for actual Kannan recursive arguments

The uniform cap applies to a whole call tree. It does not depend on
previous sizes except through the *original* short spanning family.
The extra denominator factor is charged once for each rank descent.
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


def axis (N B : ℕ) := 2^N*B
def core (N B : ℕ) := (N+1)*axis N B
def cap (N B : ℕ) := 2*core N B
def factor (N B D : ℕ) := D*(cap N B + 1)
def maxDen (N B D : ℕ) := factor N B D ^ (N+1)

theorem axis_ge (N B : ℕ) : B ≤ axis N B := Nat.le_mul_of_pos_left _ (by positivity)
theorem cap_core (N B : ℕ) : core N B ≤ cap N B := Nat.le_mul_of_pos_left _ (by decide)
theorem cap_ge (N B : ℕ) : B ≤ cap N B :=
  (axis_ge _ _).trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos N)).trans (cap_core _ _))

structure Call (G : QMat n) (N B D : ℕ) : Prop where
  rank : n ≤ N
  positive : 0 < D
  valid : Valid G
  spans : Spans G B
  gram : QLimit G (cap N B)
  volume : ∃ L, 0 < L ∧ L ≤ factor N B D ^ (N-n) ∧ Volume G D L

theorem factor_pos (N B : ℕ) (hd : 0 < D) : 0 < factor N B D := by
  unfold factor
  positivity

theorem Call.start (hn : n ≤ N) (hd : 0 < D) (hv : Valid G) (hg : QLimit G B)
    (hi : Clears D G) : Call G N B D :=
  ⟨hn,hd,hv,hg.spans,hg.mono (cap_ge _ _),1,one_pos,
    Nat.one_le_pow _ _ (factor_pos _ _ hd),hi.volume⟩

theorem Call.turn {U : ZMat n} (h : Call G N B D) (hu : IsUnit U)
    (g : QLimit (DLog.GramMatrix.change G U) (cap N B)) :
    Call (DLog.GramMatrix.change G U) N B D := by
  obtain ⟨L,p,b,v⟩ := h.volume
  exact ⟨h.rank,h.positive,h.valid.change hu,h.spans.change hu,g,L,p,b,v.change U⟩

theorem Call.projected {G : QMat (n+1)} (h : Call G N B D) :
    Call (DLog.Kannan.project G) N B D := by
  obtain ⟨L,p,b,v⟩ := h.volume
  obtain ⟨T,q,g,w⟩ := v.project h.positive p h.valid ((le_abs_self _).trans (h.gram 0 0))
  have e := h.rank
  refine ⟨by omega,h.positive,project_valid h.valid,h.spans.project h.valid,
    h.gram.proj h.valid,T,q,g.trans ?_,w⟩
  rw [Nat.mul_assoc]
  apply (Nat.mul_le_mul b (Nat.mul_le_mul_left D (Nat.le_succ (cap N B)))).trans
  change factor N B D ^ (N-(n+1)) * factor N B D ≤ _
  rw [← pow_succ,show N-(n+1)+1 = N-n by omega]

theorem Call.common (h : Call G N B D) :
    ∃ E, 0 < E ∧ E ≤ maxDen N B D ∧ Clears E G := by
  obtain ⟨L,p,b,v⟩ := h.volume
  refine ⟨L*D,Nat.mul_pos p h.positive,?_,v.clears⟩
  rw [maxDen,pow_succ]
  exact Nat.mul_le_mul (b.trans (Nat.pow_le_pow_right (factor_pos _ _ h.positive) (Nat.sub_le _ _)))
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem Call.output (h : Call G N B D) : QLimit (change G (SVP.basis G)) (cap N B) := by
  have hr := (reduce_correct _ _ h.valid).2.2
  have m := hkz_limit (h.spans.change (SVP.basis_unit h.valid)) hr
  exact m.mono ((Nat.mul_le_mul (h.rank.trans (Nat.le_succ N)) (axis_ge _ _)).trans (cap_core _ _))

structure Running (G : QMat (n+1)) (N B : ℕ) (x : Step (n+1)) : Prop where
  done : x.finished = true
  unit : IsUnit x.matrix
  first : change G x.matrix 0 0 ≤ (axis N B:ℚ)
  gram : QLimit (change G x.matrix) (cap N B)

section Iteration
variable {G : QMat (n+1)} {x : Step (n+1)}

theorem Call.restart (h : Call G N B D) {U : ZMat (n+1)} (hu : IsUnit U) :
    Running G N B (save (U*lll (change G U)) true) := by
  constructor
  · rfl
  · rw [save_matrix]
    exact hu.mul (lll_isUnit _)
  · rw [save_matrix,change_mul]
    exact lll_head (h.spans.change hu) (h.valid.change hu) h.rank
  · rw [save_matrix,change_mul]
    have l := lll_limit (h.spans.change hu) (h.valid.change hu) h.rank
    exact l.mono ((Nat.mul_le_mul_right _ (h.rank.trans (Nat.le_succ N))).trans (cap_core _ _))

theorem Call.initial (h : Call G N B D) : Running G N B (save (lll G) true) := by
  simpa only [DLog.ReductionSpec.change_one,Matrix.one_mul] using
    h.restart (U:=1) isUnit_one

theorem Running.child (xok : Running G N B x) (h : Call G N B D) :
    Call (project (change G x.matrix)) N B D :=
  (h.turn xok.unit xok.gram).projected

theorem Running.tail (xok : Running G N B x) (h : Call G N B D) :
    let y := tailStep (reduce n) G x
    Running G N B y ∧ QLimit (change G y.matrix) (core N B) := by
  obtain ⟨done,unit,tail,first⟩ :=
    DLog.ReductionSpec.tailStep_spec (reduce_correct n) h.valid xok.unit xok.done
  have head := first.trans_le xok.first
  have m := tail_limit (h.spans.change unit) tail head (axis_ge N B)
  have c := m.mono (Nat.mul_le_mul_right _ (h.rank.trans (Nat.le_succ N)))
  exact ⟨⟨done,unit,head,c.mono (cap_core _ _)⟩,c⟩

end Iteration

set_option maxHeartbeats 500000 in
theorem Running.shorten {G : QMat (n+3)} {x : Step (n+3)}
    (xok : Running G N B x) (h : Call G N B D) :
    Running G N B (DLog.ReductionSpec.shorten G (tailStep (reduce (n+2)) G x)) := by
  obtain ⟨yok,b⟩ := xok.tail h
  have e := pair_limit (h.valid.change yok.unit) b
  refine ⟨(DLog.ReductionSpec.shorten_finished _ _).trans yok.done,
    DLog.ReductionSpec.shorten_unit _ yok.unit,?_,?_⟩
  · rw [DLog.ReductionSpec.shorten,save_matrix,change_mul]
    exact e.2.trans yok.first
  · rw [DLog.ReductionSpec.shorten,save_matrix,change_mul]
    exact e.1

end ECDLP.Gauss.Quotient.Recursion
