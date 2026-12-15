import Review.formal.GaussRun

/-!
# Uniform height of the reduced Gram matrices

The lower bound on *every* leading minor comes from the same integer
factor L. All projected suffixes of the reduced basis thus have bounded
covolume. Apply the cube theorem at each suffix, then size reduction.
This estimate is uniform in the size of the incoming basis entries.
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

open DLog.Triangular (Mat Positive front back)
open DLog.Segment (lengths lengths_split lengths_prod ProjectedShortest MinLength cube_point)
open DLog.SizeReduction (SizeReduced)
open DLog.GramData (leading leading_eq)
open DLog.RationalGeometry (cast_det)
open DLog.ReductionSpec (Reduced)
variable {N P : ℕ}


def credit (N D : ℕ) := (budget N D)^N

theorem Reached.credit {s : State N} {t : State n} (r : Reached s n t)
    (hs : Regular s) (hd : 0 < D) (hi : Clears D s.G) :
    n ≤ N ∧ Regular t ∧ ∃ L, 0 < L ∧ L*D^n ≤ credit N D ∧ Volume t.G D L := by
  obtain ⟨dim,ht,L,hl,hu,hv⟩ := r.invariant hs hd hi
  refine ⟨dim,ht,L,hl,?_,hv⟩
  have e : D ≤ budget N D := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  apply (Nat.mul_le_mul hu (Nat.pow_le_pow_left e n)).trans
  rw [← pow_add,Nat.sub_add_cancel dim]
  exact le_rfl

theorem Volume.leading {G : QMat n} (h : Volume G D L) (hk : k ≤ n) :
    Whole ((L:ℚ)*D^k*(leading G k).det) := by
  have hu := h k (units (Fin.castLE hk)) (units (Fin.castLE hk))
  rw [unit_mixed] at hu
  rw [DLog.GramData.leading,dite_eq_left hk]
  exact hu

theorem front_lower {G : QMat (k+m)} {R : Mat (k+m)} (h : Volume G D L)
    (hd : 0 < D) (hl : 0 < L) (hr : Positive R) (he : castMatrix G = Rᵀ*R) :
    1 ≤ (L:ℝ)*D^k*(front k m R).det^2 := by
  have vg : Valid G := ⟨R,hr.det_pos.ne',he⟩
  have hk : k ≤ k+m := Nat.le_add_right _ _
  have hp := DLog.RationalLLL.leading_det_pos vg hk
  have e := (h.leading hk).one_le (by positivity)
  rw [← Rat.cast_le (K:=ℝ),Rat.cast_one,Rat.cast_mul,Rat.cast_mul,Rat.cast_pow,
    Rat.cast_natCast,Rat.cast_natCast,cast_det,leading_eq _ hr he,det_mul,det_transpose] at e
  rwa [sq]

theorem back_upper {G : QMat (k+m)} {R : Mat (k+m)} (h : Volume G D L)
    (hd : 0 < D) (hl : 0 < L) (hv : G.det ≤ 1) (hr : Positive R)
    (he : castMatrix G = Rᵀ*R) :
    (back k m R).det^2 ≤ (L:ℝ)*D^k := by
  have front_le := front_lower h hd hl hr he
  have split : R.det = (front k m R).det * (back k m R).det := by
    rw [← lengths_prod hr, lengths_split, List.prod_append,
        lengths_prod hr.front_pos, lengths_prod hr.back_pos]
  rw [← Rat.cast_le (K:=ℝ),cast_det,Rat.cast_one,he,det_mul,det_transpose,← sq] at hv
  calc
    _ ≤ (L:ℝ)*D^k*(front k m R).det^2 * (back k m R).det^2 :=
      le_mul_of_one_le_left (sq_nonneg _) front_le
    _ = (L:ℝ)*D^k*R.det^2 := by rw [split,mul_pow,mul_assoc]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hv

theorem short_in_cube {B : Mat m} {a : ℝ} (h : Positive B) (hm : 0 < m)
    (hv : B.det^2 ≤ (P:ℝ)) (hmin : MinLength B a) :
    a^2 ≤ m*((P:ℝ)+1)^2 := by
  let r : ℝ := (P:ℝ)+1
  have hr : 1 ≤ r := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have e : B.det < r := by unfold r; nlinarith [sq_nonneg (B.det-1)]
  obtain ⟨z,hz,hc⟩ := cube_point h (zero_lt_one.trans_le hr)
    (e.trans_le (le_self_pow₀ hr hm.ne'))
  apply (hmin z hz).trans
  calc
    _ ≤ ∑ _i : Fin m, r^2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hc j).le _
    _ = _ := by simp [r]

theorem suffix_axis {G : QMat (k+m)} {R : Mat (k+m)} (h : Volume G D L)
    (hd : 0 < D) (hl : 0 < L) (hv : G.det ≤ 1) (hr : Positive R)
    (he : castMatrix G = Rᵀ*R) (hk : ProjectedShortest R)
    (hp : L*D^(k+m) ≤ P) (hn : k+m ≤ N)
    (i : Fin m) (hi : i.val=0) :
    (back k m R i i)^2 ≤ N*((P:ℝ)+1)^2 := by
  have hmin : MinLength (back k m R) (back k m R i i) := hk k m rfl i hi
  have hu := back_upper h hd hl hv hr he
  have e : L * D^k ≤ P :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (Nat.le_add_right k m))).trans hp
  have eh : (L:ℝ)*D^k ≤ P := by exact_mod_cast e
  apply (short_in_cube hr.back_pos (Fin.pos i) (hu.trans eh) hmin).trans
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : m ≤ N)) (sq_nonneg _)

theorem reduced_axis {G : QMat n} {R : Mat n} (h : Volume G D L)
    (hd : 0 < D) (hl : 0 < L) (hv : G.det ≤ 1) (hr : Positive R)
    (he : castMatrix G = Rᵀ*R) (hk : ProjectedShortest R)
    (hp : L*D^n ≤ P) (hn : n ≤ N) (i : Fin n) :
    (R i i)^2 ≤ N*((P:ℝ)+1)^2 := by
  obtain ⟨k,ki⟩ := show ∃ k, i.val=k from ⟨_,rfl⟩
  have lt : k < n := ki ▸ i.isLt
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le lt.le
  subst n
  let j : Fin m := ⟨0,by omega⟩
  have e : i = Fin.natAdd k j := Fin.ext (by simpa [j] using ki)
  rw [e]
  exact suffix_axis (k:=k) (m:=m) h hd hl hv hr he hk hp hn j rfl

end ECDLP.Gauss.Quotient
