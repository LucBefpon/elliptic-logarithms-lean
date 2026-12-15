import Review.formal.GaussCenterBudget

/-!
# Exact integer interval endpoints, counters and child budgets

Even an empty interval must be computed. Bounds here include the floor,
integer square root, lower endpoint and counter before any visit to a
child. The endpoint exponent grows additively in the previous coefficient
exponent. The remaining energy uses a separate denominator estimate.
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

variable {x y : ℚ} {c f : ℕ}

open DLog.RationalCenters (blockCenter blockSq minor update)
open DLog.GramShortest (bounds visit consider vector)
open DLog.ExactBall (rationalInterval rationalState rationalChoices nodeCount rationalVisits)
variable {z : List ℤ} {v : QV n} {d : ℕ}

variable {q E : ℚ} {t : List ℚ} {i : ℤ} {j : ℕ}


def scaledBits (a k f : ℕ) := a+(k+k)+f*2
def endpointBits (a k f p : ℕ) := max (scaledBits a k f) (f+p)+1

theorem scaled_budget (h : Digit E a e) (w : Digit q k k) (g : Digit x b f) :
    Digit (E / q * (x.den : ℚ)^2) (scaledBits a k f) (e+(k+k)) := by
  have hd : Digit (x.den:ℚ) f 0 := by
    simpa using Digit.int (z:=(x.den:ℤ)) (a:=f) (by rw [abs_of_nonneg (Int.natCast_nonneg _),Int.ofNat_le]; exact g.den)
  rw [div_eq_mul_inv]
  simpa [scaledBits] using (h.mul w.inv).mul (hd.pow 2)

theorem Digit.floor (h : Digit x a e) : Fits ⌊x⌋₊ a := by
  have u : x ≤ ((2^a:ℕ):ℚ) := by exact_mod_cast (le_abs_self x).trans h.val
  simpa only [Fits,Nat.floor_natCast] using Nat.floor_mono u

structure IntervalCap (r : ℤ × ℕ) (b : ℕ) : Prop where
  lower : |r.1| ≤ ((2^b:ℕ):ℤ)
  length : Fits r.2 (b+2)
  member : ∀ j : ℕ, j < r.2 → |r.1+j| ≤ ((2^b:ℕ):ℤ)

theorem IntervalCap.of_bounds {lo hi : ℤ} (l : |lo| ≤ ((2^b:ℕ):ℤ))
    (u : |hi| ≤ ((2^b:ℕ):ℤ)) :
    IntervalCap (lo,(hi+1-lo).toNat) b := by
  refine ⟨l,?_,?_⟩
  · dsimp only
    rw [abs_le] at l u
    rw [Fits,Int.toNat_le,pow_add]
    have p : 0 < 2^b := Nat.two_pow_pos _
    omega
  · intro j hj
    dsimp only at hj ⊢
    rw [abs_le] at l u ⊢
    omega

theorem div_abs_le (m d : ℤ) : |m / d| ≤ |m| := by
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs,Int.ofNat_le]
  exact Int.natAbs_ediv_le_natAbs _ _

theorem endpoints (h : Digit E a e) (w : Digit q k k) (g : Digit x (c+b) f) :
    IntervalCap (bounds x q E) (endpointBits a k f c+b) := by
  rw [bounds]
  split
  · exact ⟨by simp,by simp [Fits],by simp⟩
  let m := Nat.sqrt ⌊E / q * (x.den:ℚ)^2⌋₊
  let p := max (scaledBits a k f) (f+c)+b
  have hm : Fits m p := ((scaled_budget h w g).floor.down (Nat.sqrt_le_self _)).up (by
    unfold p; omega)
  have hn : Fits x.num.natAbs p := (show Fits x.num.natAbs (f+(c+b)) from g.sizes.2).up (by
    unfold p; omega)
  have u : m + x.num.natAbs ≤ 2^(endpointBits a k f c+b) := by
    rw [show endpointBits a k f c+b = p+1 by unfold endpointBits p; omega,pow_succ,mul_two]
    exact Nat.add_le_add hm hn
  have t : |(m:ℤ)| + |x.num| ≤ ((2^(endpointBits a k f c+b):ℕ):ℤ) := by
    rw [abs_of_nonneg (Int.natCast_nonneg _),← Int.natCast_natAbs,← Int.natCast_add]
    exact Int.ofNat_le.mpr u
  apply IntervalCap.of_bounds
  · rw [abs_neg]
    apply (div_abs_le _ _).trans
    exact (abs_sub _ _).trans t
  · exact (div_abs_le _ _).trans ((abs_add_le _ _).trans t)

theorem bounds_range (x q E : ℚ) :
    rationalInterval x q E = (Finset.range (bounds x q E).2).map
      (Nat.castEmbedding.trans (addLeftEmbedding (bounds x q E).1)) := by
  rw [rationalInterval,bounds]
  split
  · simp
  · rfl

theorem bounds_energy (hq : 0 < q) (l : j < (bounds x q E).2) :
    q * (((((bounds x q E).1+j):ℤ):ℚ) - x)^2 ≤ E := by
  rw [← DLog.ExactBall.mem_rationalInterval x hq E,bounds_range]
  exact Finset.mem_map.mpr ⟨j,Finset.mem_range.mpr l,rfl⟩

theorem child_budget (h : Digit E a e) (w : Digit q k k) (p : 0 < q)
    (g : Digit x b f) (u : q * ((i:ℚ) - x)^2 ≤ E) :
    Digit (E - q * ((i:ℚ) - x)^2) a (e+(k+f*2)) := by
  have r := (Digit.int (z:=i) (a:=i.natAbs) (by
    rw [← Int.natCast_natAbs,Int.ofNat_le]; exact Fits.self _)).sub g
  have v := h.sub (w.mul (r.pow 2))
  refine ⟨?_,by simpa using v.den⟩
  rw [abs_of_nonneg (sub_nonneg.mpr u)]
  exact (sub_le_self _ (mul_nonneg p.le (sq_nonneg _))).trans ((le_abs_self _).trans h.val)

end ECDLP.Gauss.Quotient.Recursion
