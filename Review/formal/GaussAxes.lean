import Review.formal.GaussGenerators

/-!
# Norm bounds after a completed LLL or HKZ pass

A fixed family detecting every integral linear functional bounds all
Gram–Schmidt lengths, uniformly through the Kannan call tree. In a
terminal LLL pass the loss is at most 2^n in squared length. This
prevents repeated exponentiation of the incoming bit height.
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


theorem hkz_axes {R : Mat n} (h : Spans G B) (hr : Positive R)
    (he : castMatrix G = Rᵀ*R) (hk : ProjectedShortest R) (hz : SizeReduced R) :
    ∀ i, R i i ^ 2 ≤ (B:ℝ) := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    intro i
    have red : Reduced G := ⟨R,hr,he,hk,hz⟩
    cases i using Fin.cases with
    | zero =>
      rw [← DLog.QuasiNodes.gram_zero hr he]
      exact_mod_cast axis_le h red
    | succ j =>
      exact ih (h.project red.valid) (DLog.HKZ.tailBlock_positive hr)
        (DLog.ExactReduction.project_gram hr he) (DLog.ReductionSpec.projected_tail hk)
        (fun {_ _} hij => hz (Fin.succ_lt_succ_iff.mpr hij)) j

theorem hkz_limit (h : Spans G B) (r : Reduced G) : QLimit G (n*B) := by
  obtain ⟨R,hr,he,hk,hz⟩ := r
  exact triangular_cap hr hz he (hkz_axes h hr he hk hz)

theorem tail_limit {G : QMat (n+1)} (h : Spans G B) (r : Tail G)
    (p : G 0 0 ≤ (A:ℚ)) (ba : B ≤ A) : QLimit G ((n+1)*A) := by
  have hg := r.valid
  obtain ⟨R,hr,he,hk,hz⟩ := r
  apply triangular_cap hr hz he
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [← DLog.QuasiNodes.gram_zero hr he]
    exact_mod_cast p
  | succ j =>
    have a := hkz_axes (h.project hg) (DLog.HKZ.tailBlock_positive hr)
      (DLog.ExactReduction.project_gram hr he) hk
      (fun {_ _} hij => hz (Fin.succ_lt_succ_iff.mpr hij)) j
    exact a.trans (Nat.cast_le.mpr ba)

open DLog.RationalLLL (sweep readTable sizeReduce lll)

theorem no_swap_project {G : QMat (n+1)} (v : (sweep (3/4) G).violation = none) :
    (sweep (3/4) (project G)).violation = none := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [←project_is]
    exact (DLog.RationalLLL.sweep_none_succ v).2

theorem terminal_axes {R : Mat n} (h : Spans G B) (hr : Positive R)
    (he : castMatrix G = Rᵀ*R) (v : (sweep (3/4) G).violation = none)
    (hn : n ≤ N) : ∀ i, R i i ^ 2 ≤ ((2^N*B:ℕ):ℝ) := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    intro i
    have hg : Valid G := ⟨R,hr.det_pos.ne',he⟩
    cases i using Fin.cases with
    | zero =>
      rw [← DLog.QuasiNodes.gram_zero hr he]
      obtain ⟨z,nz,b⟩ := h.vector (by omega)
      have e := DLog.RationalLLL.terminal_first_le hg v z nz
      rw [normSq_first,Nat.succ_sub_one] at e
      have a : G 0 0 ≤ ((2^N*B:ℕ):ℚ) := by
        rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
        exact e.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega : n ≤ N)) b
          (norm_nonneg hg _) (by positivity))
      exact_mod_cast a
    | succ j =>
      exact ih (h.project hg) (DLog.HKZ.tailBlock_positive hr)
        (DLog.ExactReduction.project_gram hr he) (no_swap_project v) (by omega) j

theorem size_limit {R : Mat n} (hr : Positive R) (he : castMatrix G = Rᵀ*R)
    (h : ∀ i, R i i ^ 2 ≤ (B:ℝ)) : QLimit (change G (sizeReduce G)) (n*B) := by
  obtain ⟨p,d,z,_⟩ := DLog.RationalLLL.sizeReduce_spec hr he
  apply triangular_cap p z
  · rw [DLog.GramMatrix.cast_change,he,transpose_mul]
    simp only [Matrix.mul_assoc]
  intro i
  rw [d]
  exact h i

theorem QLimit.sized (h : QLimit G A) (hv : Valid G) :
    QLimit (change G (sizeReduce G)) (n*A) := by
  obtain ⟨R,hr,he⟩ := tri_rep hv
  exact size_limit hr he (gram_axis_le he h)

/-- From the sweep recursion, independent of the Lovász parameter.
The same observation occurs in DLog.Planar.sweep_size (MIT). -/
theorem sweep_change (δ : ℚ) (G : QMat n) :
    readTable (sweep δ G).cols = sizeReduce G := by
  induction n with
  | zero => simp only [sizeReduce,sweep,DLog.RationalLLL.read_store]
  | succ n ih =>
    rw [sweep,DLog.RationalLLL.sizeReduce_succ]
    simp only [DLog.RationalLLL.read_store,ih,tabulate_eq]

theorem lll_limit (h : Spans G B) (hv : Valid G) (hn : n ≤ N) :
    QLimit (change G (lll G)) (n*(2^N*B)) := by
  obtain ⟨U,hu,t,e,_⟩ := DLog.RationalLLL.lll_terminal hv
  obtain ⟨R,hr,he⟩ := tri_rep (hv.change hu)
  rw [e,change_mul,sweep_change]
  exact size_limit hr he (terminal_axes (h.change hu) hr he t hn)

theorem lll_head {G : QMat (n+1)} (h : Spans G B) (hv : Valid G) (hn : n+1 ≤ N) :
    change G (lll G) 0 0 ≤ ((2^N*B:ℕ):ℚ) := by
  obtain ⟨z,nz,b⟩ := h.vector (by omega)
  have e := (DLog.RationalLLL.lll_bounds hv).2 z nz
  rw [normSq_first] at e
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact e.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) hn) b
    (norm_nonneg hv _) (by positivity))

end ECDLP.Gauss.Quotient
