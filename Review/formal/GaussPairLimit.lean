import Review.formal.GaussAxes

/-!
# Heights in the two-column replacement

The fresh planar reduction never increases the first squared length.
For the other column the two old columns detect all linear functionals
in their plane, so the new squared length is at most twice the old
diagonal cap. Every subsequent column is left alone.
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

open DLog.GramMatrix (onPrefix onPrefix_eq)
open DLog.ReductionSpec (pair pair_unit)
open DLog.RationalLLL (gauss gauss_isUnit planar)

theorem reduced_first {G : QMat (n+1)} {U : ZMat (n+1)} (hu : IsUnit U)
    (hr : Reduced (change G U)) : change G U 0 0 ≤ G 0 0 := by
  obtain ⟨z,hz⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hu) (first _)
  have nz : z ≠ 0 := by
    intro e
    exact DLog.GramShortest.first_ne_zero (by omega : 0 < n+1)
      (by rw [←hz,e,mulVec_zero])
  have b := hr.head z nz
  rwa [DLog.ReductionSpec.normSq_change G U z,hz,normSq_first,normSq_first] at b

/-- The leading block identity is also used in DLog.KannanPair (MIT). -/
theorem prefix_change (G : QMat n) (U : ZMat k) (hk : k ≤ n) (i j : Fin k) :
    let f := Fin.castLE hk
    change G (onPrefix n U) (f i) (f j) = change (G.submatrix f f) U i j := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  change change G (onPrefix (k+l) U) (Fin.castAdd l i) (Fin.castAdd l j) =
    change (G.submatrix (Fin.castAdd l) (Fin.castAdd l)) U i j
  rw [onPrefix_eq]
  simp [change,DLog.Realization.extend,DLog.Realization.pack,Matrix.mul_apply,Fin.sum_univ_add]

theorem suffix_fixed (G : QMat (k+m)) (U : ZMat k) (j : Fin m) :
    change G (onPrefix (k+m) U) (Fin.natAdd k j) (Fin.natAdd k j) =
    G (Fin.natAdd k j) (Fin.natAdd k j) := by
  rw [onPrefix_eq]
  simp [change,DLog.Realization.extend,DLog.Realization.pack,Matrix.mul_apply,Fin.sum_univ_add,Matrix.one_apply]

theorem prefix_limit {U : ZMat k} (hu : IsUnit U) (hg : Valid G)
    (hk : k ≤ n) (h : QLimit G A) (ha : A ≤ B)
    (hp : QLimit (change (G.submatrix (Fin.castLE hk) (Fin.castLE hk)) U) B) :
    QLimit (change G (onPrefix n U)) B := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
  apply limit_of_diagonal (hg.change (DLog.Kannan.onPrefix_unit hu hk))
  intro i
  cases i using Fin.addCases with
  | left i =>
    have e := prefix_change G U hk i i
    exact e.trans_le ((le_abs_self _).trans (hp _ _))
  | right j =>
    rw [suffix_fixed]
    exact (le_abs_self _).trans (h.mono ha _ _)

theorem leading_valid (hg : Valid G) (hk : k ≤ n) :
    Valid (G.submatrix (Fin.castLE hk) (Fin.castLE hk)) := by
  apply SVP.valid_of_pos
  exact (SVP.real_pos hg).submatrix (Fin.castLE_injective hk)

theorem pair_limit {G : QMat (n+3)} (hg : Valid G) (h : QLimit G A) :
    QLimit (change G (pair G)) (2*A) ∧ change G (pair G) 0 0 ≤ G 0 0 := by
  have hk : 2 ≤ n+3 := by omega
  let f := Fin.castLE hk
  let H := G.submatrix f f
  have hv : Valid H := leading_valid hg hk
  have cap : QLimit H A := fun i j => h (f i) (f j)
  have hu := gauss_isUnit H
  have hr := planar H hv
  refine ⟨prefix_limit hu hg hk h (Nat.le_mul_of_pos_left _ (by decide))
    (hkz_limit (cap.spans.change hu) hr),?_⟩
  have e := prefix_change G (gauss H) hk 0 0
  exact e.trans_le (reduced_first hu hr)

end ECDLP.Gauss.Quotient
