import Review.formal.GaussRanges

/-!
# Absolute value and denominator budgets

The estimates keep the magnitude and the denominator separate. In
particular, multiplication by an integer of arbitrary size cannot force
any increase in the denominator budget of a center.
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


structure Digit (x : ℚ) (a e : ℕ) : Prop where
  val : |x| ≤ (2:ℚ)^a
  den : Fits x.den e

theorem Digit.sizes (h : Digit x a e) : Ambient.Size x (2^(e+a)) := by
  have hi : Whole ((x.den:ℚ)*x) := ⟨_,Rat.den_mul_eq_num x⟩
  have s := hi.sizes x.den_pos (show |x| ≤ ((2^a:ℕ):ℚ) by exact_mod_cast h.val)
  refine ⟨h.den.up (Nat.le_add_right _ _),?_⟩
  rw [← Int.ofNat_le,Int.natCast_natAbs]
  exact (h.den.mul (show Fits (2^a) a from le_rfl)).int s.2

theorem Digit.raise (h : Digit x a e) (b₁ : a ≤ b) (b₂ : e ≤ f) :
    Digit x b f :=
  ⟨h.val.trans (pow_le_pow_right₀ (by norm_num) b₁),h.den.up b₂⟩

theorem Digit.zero (a e : ℕ) : Digit 0 a e :=
  ⟨by rw [abs_zero]; positivity,by rw [Rat.den_zero]; exact Nat.two_pow_pos _⟩

theorem Digit.int {z : ℤ} (h : |z| ≤ ((2^a:ℕ):ℤ)) : Digit (z:ℚ) a 0 :=
  ⟨by exact_mod_cast h,by rw [Rat.den_intCast]; exact le_rfl⟩

theorem Digit.of_size (h : Ambient.Size x (2^a)) : Digit x a a :=
  ⟨by exact_mod_cast h.abs,h.1⟩

theorem Digit.inv (h : Digit x a e) : Digit x⁻¹ (e+a) (e+a) := by
  by_cases p : x = 0
  · rw [p,_root_.inv_zero]
    exact .zero _ _
  exact .of_size (h.sizes.inv p)

theorem Digit.neg (h : Digit x a e) : Digit (-x) a e :=
  ⟨by rw [abs_neg]; exact h.val,by simpa using h.den⟩

theorem Digit.mul (h : Digit x a e) (g : Digit y b f) :
    Digit (x*y) (a+b) (e+f) := by
  refine ⟨?_,(h.den.mul g.den).down <| Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos)
    (Rat.mul_den_dvd _ _)⟩
  rw [abs_mul,pow_add]
  exact mul_le_mul h.val g.val (abs_nonneg _) (by positivity)

theorem Digit.add (h : Digit x a e) (g : Digit y b f) :
    Digit (x+y) (max a b + 1) (e+f) := by
  refine ⟨?_,(h.den.mul g.den).down <| Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos)
    (Rat.add_den_dvd _ _)⟩
  apply (abs_add_le x y).trans
  rw [pow_succ,mul_two]
  exact add_le_add (h.raise (le_max_left a b) le_rfl).val
    (g.raise (le_max_right a b) le_rfl).val

theorem Digit.sub (h : Digit x a e) (g : Digit y b f) :
    Digit (x-y) (max a b + 1) (e+f) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem Digit.pow (h : Digit x a e) (k : ℕ) : Digit (x^k) (a*k) (e*k) := by
  induction k with
  | zero =>
    rw [pow_zero,Nat.mul_zero,Nat.mul_zero]
    exact ⟨by simp,by rw [Rat.den_one]; exact le_rfl⟩
  | succ k ih =>
    rw [pow_succ,Nat.mul_succ,Nat.mul_succ]
    exact ih.mul h

theorem Digit.sum {ι : Type} (F : ι → ℚ) (s : Finset ι) (h : ∀ i, Digit (F i) a e) :
    Digit (∑ i ∈ s, F i) (a+s.card) (e*s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero _ _
  | @insert i s hs ih =>
    rw [Finset.sum_insert hs,Finset.card_insert_of_notMem hs,Nat.mul_succ,Nat.add_comm (e*s.card),
      ← Nat.add_assoc]
    exact ((h i).add ih).raise (by omega) le_rfl

theorem Digit.total (F : Fin n → ℚ) (r : n ≤ N) (h : ∀ i, Digit (F i) a e) :
    Digit (∑ i, F i) (a+N) (e*N) := by
  have p := Digit.sum F Finset.univ h
  rw [Finset.card_univ,Fintype.card_fin] at p
  exact p.raise (Nat.add_le_add_left r _) (Nat.mul_le_mul_left _ r)

theorem Range.digit (h : Range G N a e) (i j : Fin n) : Digit (G i j) a e := by
  obtain ⟨D,p,f,c⟩ := h.common
  exact ⟨by exact_mod_cast h.gram i j,f.down (Nat.le_of_dvd p ((c i j).den_dvd p))⟩

theorem Range.restrict (h : Range G N a e) (p : k ≤ n) (f g : Fin k → Fin n) :
    Range (G.submatrix f g) N a e := by
  obtain ⟨D,q,b,c⟩ := h.common
  exact ⟨p.trans h.rank,fun i j => h.gram _ _,D,q,b,fun i j => c _ _⟩

def determinantBits (N a e : ℕ) := minorBits N a e + e*N + minorBits N a e
def inverseEntryBits (N a e : ℕ) := determinantBits N a e * 2 + determinantBits N a e

theorem Range.det (h : Range G N a e) :
    Digit G.det (determinantBits N a e) (determinantBits N a e) := by
  obtain ⟨d,z⟩ := Stage.start.returned h
  apply Digit.of_size
  refine ⟨le_trans d (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)),?_⟩
  rw [← Int.ofNat_le,Int.natCast_natAbs]
  exact z

theorem Range.adj (h : Range G N a e) (i j : Fin n) :
    Digit (G.adjugate i j) (determinantBits N a e) (determinantBits N a e) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    have p := (h.restrict (Nat.le_succ _) j.succAbove i.succAbove).det
    have s : Digit (-1:ℚ) 0 0 := ⟨by norm_num,by norm_num [Fits]⟩
    simpa using (s.pow (j.val+i.val)).mul p

theorem Range.inverse (h : Range G N a e) (i j : Fin n) :
    Digit (DLog.RationalGeometry.inverse G i j) (inverseEntryBits N a e)
      (inverseEntryBits N a e) := by
  rw [DLog.RationalGeometry.inverse_eq,Matrix.inv_def,Ring.inverse_eq_inv,
    Matrix.smul_apply,smul_eq_mul,inverseEntryBits,mul_two]
  exact h.det.inv.mul (h.adj i j)

end ECDLP.Gauss.Quotient.Recursion
