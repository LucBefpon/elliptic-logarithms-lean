import Review.formal.GaussSuffix

/-!
# A bound independent of the incoming basis

After size-reduced HKZ, both the Gram matrix and the integral alternating
pairing have entries bounded by N²(P+1)², where P also bounds every
leading minor denominator. Only this reduced pairing is used to choose
a partner. The algorithm therefore avoids iterating a height bound in
which the incoming coefficient height is raised to a rank-dependent power.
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

variable {B : ℕ}

def reducedCap (N P : ℕ) := N * (N * (P+1)^2)

theorem reduced_entry {R : Mat n} (hr : Positive R) (hz : SizeReduced R) (i j : Fin n) :
    |R i j| ≤ R i i := by
  rcases lt_trichotomy i j with e|e|e
  · exact (hz e).trans (half_le_self (hr.diag _).le)
  · rw [e,abs_of_pos (hr.diag _)]
  · rw [hr.upper e,abs_zero]
    exact (hr.diag _).le

theorem reduced_gram {G : QMat n} (h : Volume G D L) (hd : 0 < D) (hl : 0 < L)
    (hv : G.det ≤ 1) (hr : Reduced G) (hp : L*D^n ≤ P) (hn : n ≤ N) :
    QLimit G (reducedCap N P) := by
  obtain ⟨R,hR,he,hk,hz⟩ := hr
  intro i j
  have ei : |(G i j:ℝ)| = |(Rᵀ * R) i j| := congrArg (fun A : Mat n => |A i j|) he
  have b : |(G i j:ℝ)| ≤ (reducedCap N P:ℝ) := by
    rw [ei,Matrix.mul_apply]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _l : Fin n, (N:ℝ)*((P:ℝ)+1)^2 := by
        apply Finset.sum_le_sum
        intro l _
        rw [abs_mul,transpose_apply]
        have a := reduced_axis h hd hl hv hR he hk hp hn l
        rw [sq] at a
        exact (mul_le_mul (reduced_entry hR hz l i) (reduced_entry hR hz l j)
          (abs_nonneg _) (hR.diag _).le).trans a
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          reducedCap,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)
  exact_mod_cast b

theorem Regular.pairing {s : State n} (hs : Regular s) (h : QLimit s.G B) :
    ZLimit s.J B := by
  apply QLimit.toZ
  intro i j
  have p := hs.bound (Pi.single i 1) (Pi.single j 1)
  simp only [single_dotProduct,mulVec_single_one,one_mul, col_apply] at p
  have e : |(s.J i j:ℚ)| ≤ (B:ℚ) := by
    apply abs_le.mpr
    apply abs_le_of_sq_le_sq' _ (Nat.cast_nonneg _)
    apply p.trans
    rw [sq]
    exact mul_le_mul ((le_abs_self _).trans (h i i)) ((le_abs_self _).trans (h j j))
      (SVP.pos hs.valid).diag_pos.le (Nat.cast_nonneg _)
  exact e

def State.hkz (s : State n) := s.turn (SVP.basis s.G)

theorem Regular.hkz {s : State n} (hs : Regular s) : Regular s.hkz :=
  hs.turn (SVP.basis_unit hs.valid)

theorem Regular.hkz_cap {s : State n} (hs : Regular s) (h : Volume s.G D L)
    (hd : 0 < D) (hl : 0 < L) (hp : L*D^n ≤ P) (hn : n ≤ N) :
    QLimit s.hkz.G (reducedCap N P) ∧ ZLimit s.hkz.J (reducedCap N P) := by
  have hr : Reduced s.hkz.G := (DLog.ReductionSpec.reduce_correct n s.G hs.valid).2.2
  have hg := reduced_gram (h.turn (SVP.basis s.G)) hd hl hs.hkz.vol hr hp hn
  exact ⟨hg,hs.hkz.pairing hg⟩

theorem Reached.hkz {s : State N} {t : State n} (r : Reached s n t)
    (hs : Regular s) (hd : 0 < D) (hi : Clears D s.G) :
    QLimit t.hkz.G (reducedCap N (ECDLP.Gauss.Quotient.credit N D)) ∧
    ZLimit t.hkz.J (reducedCap N (ECDLP.Gauss.Quotient.credit N D)) := by
  obtain ⟨hn,ht,L,hl,hp,h⟩ := r.credit hs hd hi
  exact ht.hkz_cap h hd hl hp hn

end ECDLP.Gauss.Quotient
