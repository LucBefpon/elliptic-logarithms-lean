import Review.formal.GaussRun

/-!
# Bézout coefficient bounds for the exact Lean extended Euclidean algorithm

For a pair of positive remainders a,b with corresponding coefficients
s,t, the quantity b|s| + a|t| cannot increase. Using both initial unit
vectors gives bounds for the two returned coefficients separately.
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


theorem euclid_potential (a b : ℕ) (s t : ℤ) :
    a*(t - (b/a:ℕ)*s).natAbs + (b%a)*s.natAbs ≤ b*s.natAbs + a*t.natAbs := by
  apply (Nat.add_le_add (Nat.mul_le_mul_left a (Int.natAbs_sub_le t ((b/a:ℕ)*s))) le_rfl).trans
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  calc
    _ = (b%a+a*(b/a))*s.natAbs + a*t.natAbs := by ring
    _ ≤ _ := by rw [Nat.mod_add_div]

theorem euclid_bound (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (s t u v : ℤ) :
    (Nat.xgcdAux a s t b u v).2.1.natAbs ≤ b*s.natAbs + a*u.natAbs ∧
    (Nat.xgcdAux a s t b u v).2.2.natAbs ≤ b*t.natAbs + a*v.natAbs := by
  induction a,b using Nat.gcd.induction generalizing s t u v with
  | H0 b => omega
  | H1 a b hp ih =>
    rw [Nat.xgcdAux_rec hp]
    by_cases e : b % a = 0
    · rw [e,Nat.xgcd_zero_left]
      exact ⟨(Nat.le_mul_of_pos_left _ hb).trans (Nat.le_add_right _ _),
        (Nat.le_mul_of_pos_left _ hb).trans (Nat.le_add_right _ _)⟩
    have hi := ih (Nat.pos_of_ne_zero e) ha (u-(b/a:ℕ)*s) (v-(b/a:ℕ)*t) s t
    exact ⟨hi.1.trans (euclid_potential a b s u), hi.2.trans (euclid_potential a b t v)⟩

theorem gcd_nat_limit (a b : ℕ) {B : ℕ} (ha : a ≤ B) (hb : b ≤ B) (hB : 1 ≤ B) :
    (Nat.gcdA a b).natAbs ≤ B ∧ (Nat.gcdB a b).natAbs ≤ B := by
  by_cases ea : a = 0
  · simp [ea,hB]
  by_cases eb : b = 0
  · simp [eb,Nat.gcdA_zero_right ea,Nat.gcdB_zero_right ea,hB]
  have e := euclid_bound a b (by omega) (by omega) 1 0 0 1
  rw [Nat.xgcdAux_val,Nat.xgcd_val] at e
  simp only [Int.natAbs_zero,Int.natAbs_one,mul_zero,mul_one,add_zero,zero_add] at e
  exact ⟨e.1.trans hb,e.2.trans ha⟩

theorem gcd_limit {a b : ℤ} {B : ℕ} (ha : |a| ≤ (B:ℤ)) (hb : |b| ≤ (B:ℤ)) (hB : 1 ≤ B) :
    |Int.gcdA a b| ≤ (B:ℤ) ∧ |Int.gcdB a b| ≤ (B:ℤ) := by
  rw [← Int.natCast_natAbs,Int.ofNat_le] at ha hb
  have e := gcd_nat_limit _ _ ha hb hB
  have ea : (Int.gcdA a b).natAbs = (Nat.gcdA a.natAbs b.natAbs).natAbs := by
    cases a <;> simp [Int.gcdA]
  have eb : (Int.gcdB a b).natAbs = (Nat.gcdB a.natAbs b.natAbs).natAbs := by
    cases b <;> simp [Int.gcdB]
  rwa [← Int.natCast_natAbs,← Int.natCast_natAbs,Int.ofNat_le,Int.ofNat_le,ea,eb]

theorem div_limit {a : ℤ} {B : ℕ} (ha : |a| ≤ (B:ℤ)) (b : ℤ) : |a/b| ≤ (B:ℤ) := by
  rw [← Int.natCast_natAbs,Int.ofNat_le] at ha ⊢
  exact (Int.natAbs_ediv_le_natAbs _ _).trans ha

theorem gcd_size (a : ℤ) {b : ℤ} (hb : b ≠ 0) : (Int.gcd a b : ℤ) ≤ |b| := by
  rw [Int.gcd_def,← Int.natCast_natAbs,Int.ofNat_le]
  exact Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)

end ECDLP.Gauss.Quotient
