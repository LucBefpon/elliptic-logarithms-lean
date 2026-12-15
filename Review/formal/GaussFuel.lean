import Review.formal.GaussCallBits

/-!
# A polynomial upper bound on the actual LLL and Gauss fuel

The row-wise least common multiple divides any supplied common
denominator. Every projected diagonal is bounded by the input cap.
The integral potential used by the implementation therefore has a
polynomial binary exponent, independent of subsequent swaps.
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


theorem fold_divides {α : Type} (l : List α) {D : ℕ} (f : ℕ → α → ℕ)
    (h : ∀ k, k ∣ D → ∀ i, f k i ∣ D) (p : ℕ) (hp : p ∣ D) : l.foldl f p ∣ D := by
  induction l generalizing p with
  | nil => exact hp
  | cons i l ih => exact ih _ (h _ hp i)

theorem common_multiple (c : Clears D G) (hd : 0 < D) : denominator G ∣ D := by
  unfold denominator
  apply fold_divides _ _ _ 1 (one_dvd _)
  intro k hk i
  exact fold_divides _ _ (fun _ h j => Nat.lcm_dvd h ((c i j).den_dvd hd)) k hk

theorem Window.lcm (h : Window G N a e) : Fits (denominator G) e := by
  obtain ⟨D,p,f,c⟩ := h.common
  exact f.down (Nat.le_of_dvd p (common_multiple c p))

theorem positive_dilate (h : Valid G) (d : ℚ) (hd : 0 < d) : Valid (d • G) := by
  apply SVP.valid_of_pos
  have e : castMatrix (d • G) = (d:ℝ) • castMatrix G := by
    ext i j
    simp [castMatrix]
  rw [e]
  exact (SVP.real_pos h).smul (Rat.cast_pos.mpr hd)

theorem potential_le (hg : Valid G) (h : QLimit G A) (ha : 0 < A) :
    |potential G| ≤ (A:ℚ)^(n*n) := by
  induction n with
  | zero => simp [potential]
  | succ n ih =>
    rw [potential,tabulate_eq,project_is,abs_mul,abs_pow]
    have p := ih (project_valid hg) (h.proj hg)
    apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (h 0 0) _) p
      (abs_nonneg _) (by positivity)).trans
    rw [←pow_add]
    apply pow_le_pow_right₀ (by exact_mod_cast ha)
    nlinarith

def potentialBits (N a e : ℕ) := (e+a)*(N*N)
def passes (N a e : ℕ) := 3*(potentialBits N a e + 1)+3

theorem Window.dilate (h : Window G N a e) :
    QLimit ((denominator G:ℚ) • G) (2^(e+a)) := by
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),pow_add,Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.mpr h.lcm) (h.gram _ _) (abs_nonneg _) (Nat.cast_nonneg _)

theorem Window.potential (h : Window G N a e) :
    Fits (DLog.RationalLLL.potential ((denominator G:ℚ) • G)).num.natAbs
      (potentialBits N a e) := by
  have hp : (0:ℚ) < denominator G := by exact_mod_cast DLog.RationalLLL.denominator_pos G
  have v := positive_dilate h.valid _ hp
  have p := potential_le v h.dilate (by positivity)
  obtain ⟨z,q⟩ := DLog.RationalLLL.potential_integral v (DLog.RationalLLL.denominator_integral G)
  rw [q] at p
  rw [q,Rat.num_intCast]
  have f : z.natAbs ≤ (2^(e+a))^(n*n) := by
    rw [← Int.ofNat_le, Int.natCast_natAbs]
    exact_mod_cast p
  apply le_trans f
  rw [potentialBits,pow_mul 2 (e+a)]
  exact Nat.pow_le_pow_right (Nat.two_pow_pos (e+a)) (Nat.mul_le_mul h.rank h.rank)

theorem Window.fuel (h : Window G N a e) : DLog.RationalLLL.fuel G ≤ passes N a e := by
  rw [DLog.RationalLLL.fuel,tabulate_eq,passes]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ h.potential.log2)) _

end ECDLP.Gauss.Quotient.Recursion
