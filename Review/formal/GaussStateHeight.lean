import Review.formal.GaussAdjustment
import Review.formal.GaussInput

/-!
# Coefficients passed between the stages of the symplectic recursion

For each actual input, reduced output, partner change and completed
frame, a height bound holds in the original rank and rational heights.
The estimates are for the stages surrounding each Kannan reduction.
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

open DLog.GramShortest (normSq)

theorem coordinate {G : QMat n} (hv : Valid G) (z : Fin n → ℤ) (i : Fin n) :
    (z i:ℚ)^2 ≤ G⁻¹ i i * normSq G z := by
  have b := Metric.primal_bound (SVP.real_pos hv) (fun j => (z j:ℝ)) i
  rw [← DLog.RationalGeometry.cast_inv,← SVP.norm_cast,castMatrix,map_apply] at b
  exact_mod_cast b

theorem norm_nonneg {G : QMat n} (hv : Valid G) (z : Fin n → ℤ) : 0 ≤ normSq G z := by
  have e := (SVP.pos hv).posSemidef.dotProduct_mulVec_nonneg (ratVec z)
  rw [star_trivial] at e
  exact e

theorem column_bound {G : QMat n} (hv : Valid G) (hg : QLimit G⁻¹ A)
    {X : Columns n k} (h : ∀ j, normSq G (X.col j) ≤ (B:ℚ)) :
    ZLimit X (A*B+1) := by
  intro i j
  have u := (coordinate hv (X.col j) i).trans
    (mul_le_mul ((le_abs_self _).trans (hg i i)) (h j) (norm_nonneg hv _) (Nat.cast_nonneg _))
  have b : |(X i j:ℚ)| ≤ (A:ℚ)*B+1 := by
    rw [col_apply] at u
    nlinarith [sq_abs (X i j:ℚ),sq_nonneg (|(X i j:ℚ)|-1)]
  exact_mod_cast b

theorem norm_column (G : QMat n) (U : ZMat n) (j : Fin n) :
    normSq G (U.col j) = change G U j j := by
  let t : State n := ⟨G,0⟩
  have e : change G U = mixed G U U := State.turn_G t U
  rw [e,mixed_entry]
  rfl

theorem change_bound {G : QMat n} (hv : Valid G) (hg : QLimit G⁻¹ A)
    {U : ZMat n} (hu : QLimit (change G U) B) :
    ZLimit U (A*B+1) := by
  apply column_bound hv hg
  intro j
  rw [norm_column]
  exact (le_abs_self _).trans (hu j j)

theorem Output.cap {s : State n} {X : Columns n k} (h : Output s X)
    (hs : Regular s) (hg : QLimit s.G⁻¹ A) (hk : k ≤ N) :
    ZLimit X (A*((N+1)^2*2)+1) := by
  apply column_bound hs.valid hg
  intro j
  apply (h.size j).trans
  rw [limit,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (add_le_add_left (Nat.cast_le.mpr hk) _) _) (by positivity)

def inverseCap (N D A : ℕ) := credit N D * cofactorCap N (stateCap N D A)
def basisCap (N D A : ℕ) := inverseCap N D A * reducedCap N (credit N D) + 1
def prepareCap (N D A : ℕ) :=
  N * (basisCap N D A * (partnerCap N (reducedCap N (credit N D))+1))
def outputCap (N D A : ℕ) := inverseCap N D A * ((N+1)^2*2)+1

variable {s : State N}

theorem Reached.inverse {t : State n} (r : Reached s n t)
    (hs : Regular s) (hd : 0 < D) (hi : Clears D s.G) (hg : QLimit s.G A) :
    QLimit t.G⁻¹ (inverseCap N D A) := by
  obtain ⟨hn,ht,L,hl,hp,h⟩ := r.credit hs hd hi
  exact h.inverse hd hl ht.valid hp hn (r.limit hs hd hi hg).1

theorem Reached.basis {t : State n} (r : Reached s n t)
    (hs : Regular s) (hd : 0 < D) (hi : Clears D s.G) (hg : QLimit s.G A) :
    ZLimit (SVP.basis t.G) (basisCap N D A) := by
  have ht := (r.invariant hs hd hi).2.1
  exact change_bound ht.valid (r.inverse hs hd hi hg) (r.hkz hs hd hi).1

theorem Reached.prepare {t : State (n+2)} (r : Reached s (n+2) t)
    (hs : Regular s) (hd : 0 < D) (hi : Clears D s.G) (hg : QLimit s.G A) :
    ZLimit t.prepare (prepareCap N D A) := by
  have hn := (r.invariant hs hd hi).1
  have adj := adjust_height (r.hkz hs hd hi).2 hn
  rw [State.prepare,tabulate_eq]
  exact ((r.basis hs hd hi hg).mul adj.onTail).mono (Nat.mul_le_mul_right _ hn)

theorem Reached.build {t : State (rank k)} (r : Reached s (rank k) t)
    (hs : Regular s) (hd : 0 < D) (hi : Clears D s.G) (hg : QLimit s.G A) :
    ZLimit (Quotient.build k t) (outputCap N D A) := by
  obtain ⟨hn,ht,_⟩ := r.invariant hs hd hi
  rw [rank_eq] at hn
  exact (correct k ht).cap ht (r.inverse hs hd hi hg) (by omega : k ≤ N)

theorem Reached.sizes {t : State n} (r : Reached s n t)
    (hs : Regular s) (hd : 0 < D) (hi : Clears D s.G) (hg : QLimit s.G A) :
    let E := budget N D ^ (N+1)
    (∀ i j, (t.G i j).den ≤ E ∧ |(t.G i j).num| ≤ ((E*stateCap N D A:ℕ):ℤ)) ∧
    ZLimit t.J (stateCap N D A) ∧ ZLimit (SVP.basis t.G) (basisCap N D A) := by
  obtain ⟨E,he,hE,hc,_⟩ := r.common hs hd hi
  obtain ⟨ht,hj⟩ := r.limit hs hd hi hg
  refine ⟨?_,hj,r.basis hs hd hi hg⟩
  intro i j
  obtain ⟨a,b⟩ := hc.sizes he ht i j
  exact ⟨a.trans hE,b.trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hE))⟩

end ECDLP.Gauss.Quotient
