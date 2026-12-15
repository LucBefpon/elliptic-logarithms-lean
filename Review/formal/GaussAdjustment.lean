import Review.formal.GaussCofactor

/-!
# Height of the partner adjustment and of the next quotient

Projection cannot increase diagonal entries. The entrywise cap then
follows from positivity. In particular no denominator estimate is
spent on the magnitude of a projection.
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


theorem limit_of_diagonal {G : QMat n} (hv : Valid G) (h : ∀ i, G i i ≤ (B:ℚ)) :
    QLimit G B := by
  intro i j
  let e : Fin n → QV n := fun k => Pi.single k 1
  have a := (SVP.pos hv).posSemidef.dotProduct_mulVec_nonneg (e i + e j)
  have b := (SVP.pos hv).posSemidef.dotProduct_mulVec_nonneg (e i - e j)
  have t : G j i = G i j := congrArg (fun A : QMat n => A i j) (SVP.symm hv)
  simp only [e,star_trivial,add_dotProduct,sub_dotProduct,mulVec_add,mulVec_sub,dotProduct_add,
    dotProduct_sub,single_dotProduct,mulVec_single_one,col_apply,one_mul,t] at a b
  exact abs_le.mpr ⟨by linarith [h i,h j],by linarith [h i,h j]⟩

theorem QLimit.proj {G : QMat (n+1)} (h : QLimit G B) (hv : Valid G) :
    QLimit (project G) B := by
  apply limit_of_diagonal (DLog.ReductionSpec.project_valid hv)
  intro i
  have e : G i.succ 0 = G 0 i.succ :=
    congrArg (fun A : QMat (n+1) => A 0 i.succ) (SVP.symm hv)
  rw [project_entry,e]
  exact (sub_le_self _ (div_nonneg (mul_self_nonneg _) (SVP.pos hv).diag_pos.le)).trans
    ((le_abs_self _).trans (h _ _))

theorem QLimit.turn {s : State n} {U : ZMat n} (h : QLimit s.G A) (hu : ZLimit U B)
    (hn : n ≤ N) : QLimit (s.turn U).G (N*(N*(B*A)*B)) := by
  rw [State.turn_G]
  have g := (hu.toQ.transpose.mul h).mul hu.toQ
  exact g.mono (Nat.mul_le_mul hn (Nat.mul_le_mul_right B (Nat.mul_le_mul_right _ hn)))

theorem ZLimit.onTail {U : ZMat n} (h : ZLimit U B) :
    ZLimit (DLog.Kannan.onTail U) (B+1) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [DLog.Kannan.onTail]
  · simp [DLog.Kannan.onTail]
    positivity
  · simp [DLog.Kannan.onTail]
    positivity
  · exact h.mono (Nat.le_succ _) _ _

def partnerCap (N B : ℕ) := cofactorCap N ((2*(B+1))^N)
def arrangedCap (N B : ℕ) := N * (N*((partnerCap N B+1)*B)*(partnerCap N B+1))

theorem adjust_height {s : State (n+1)} (h : ZLimit s.J B) (hn : n+1 ≤ N) :
    ZLimit s.adjust (partnerCap N B) := by
  have row_le (i : Fin n) : |s.row i| ≤ ((B+1:ℕ):ℤ) :=
    h.mono (Nat.le_succ _) 0 i.succ
  have e := Completion.extend_limit row_le (Nat.succ_pos B)
  have u := DLog.PrimitiveColumn.extend_unit s.row
  have hdim : n ≤ N := by omega
  exact ((e.mono (Nat.pow_le_pow_right (by positivity) hdim)).unitInv u hdim).transpose

theorem arranged_height {s : State (n+1)} (hg : QLimit s.G B) (hj : ZLimit s.J B)
    (hn : n+1 ≤ N) : QLimit s.arrange.G (arrangedCap N B) :=
  hg.turn (adjust_height hj hn).onTail hn

theorem prepared_eq (s : State (n+2)) : s.turn s.prepare = s.hkz.arrange := by
  rw [State.prepare,tabulate_eq,← State.turn_mul]
  rfl

theorem Reached.prepared {s : State N} {t : State (n+2)} (r : Reached s (n+2) t)
    (hs : Regular s) (hd : 0 < D) (hi : Clears D s.G) :
    QLimit (t.turn t.prepare).G (arrangedCap N (reducedCap N (Quotient.credit N D))) := by
  have hk := r.hkz hs hd hi
  rw [prepared_eq]
  exact arranged_height hk.1 hk.2 (r.invariant hs hd hi).1

theorem Reached.next_limit {s : State N} {t : State (n+2)} (r : Reached s (n+2) t)
    (hs : Regular s) (hd : 0 < D) (hi : Clears D s.G) :
    QLimit (nextState t).G (arrangedCap N (reducedCap N (Quotient.credit N D))) := by
  have ht := (r.invariant hs hd hi).2.1
  have hp := (r.prepared hs hd hi).proj ht.prepare.1.regular.valid
  rw [nextState,State.child_G]
  exact fun i j => hp i.succ j.succ

def stateCap (N D A : ℕ) := A + arrangedCap N (reducedCap N (credit N D))

theorem Reached.limit {s : State N} {t : State n} (r : Reached s n t)
    (hs : Regular s) (hd : 0 < D) (hi : Clears D s.G) (hg : QLimit s.G A) :
    QLimit t.G (stateCap N D A) ∧ ZLimit t.J (stateCap N D A) := by
  have ht := (r.invariant hs hd hi).2.1
  suffices g : QLimit t.G (stateCap N D A) from ⟨g,ht.pairing g⟩
  cases r with
  | start => exact hg.mono (Nat.le_add_right _ _)
  | step prev => exact (prev.next_limit hs hd hi).mono (Nat.le_add_left _ _)

end ECDLP.Gauss.Quotient
