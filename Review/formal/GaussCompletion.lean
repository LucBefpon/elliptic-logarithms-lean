import Review.formal.GaussEuclid

/-!
# Heights in the actual primitive-column completion

The auxiliaries mix, step and finish and the equation for extend
below are from DLog.PrimitiveColumn, copyright 2026 Kaiyi Zhang, MIT
(see Review/port/LICENSE). The equality to the imported implementation
is checked by definitional equality. Each stage increases the entry
bound by a factor of at most twice the input height.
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

variable {A B : ℕ}

theorem ZLimit.mono {X : Columns n k} (h : ZLimit X A) (ab : A ≤ B) : ZLimit X B :=
  fun i j => (h i j).trans (Nat.cast_le.mpr ab)

theorem ZLimit.transpose {X : Columns n k} (h : ZLimit X A) : ZLimit Xᵀ A :=
  fun i j => h j i

theorem ZLimit.mul {X : Columns n m} {Y : Columns m k} (hx : ZLimit X A) (hy : ZLimit Y B) :
    ZLimit (X*Y) (m*(A*B)) := by
  apply QLimit.toZ
  rw [liftQ_mul]
  exact hx.toQ.mul hy.toQ

theorem ZLimit.one (n : ℕ) : ZLimit (1 : ZMat n) 1 := by
  intro i j
  simp [Matrix.one_apply]
  split <;> simp

namespace Completion

def mix (M : ZMat n) (i j : Fin n) (p q u v : ℤ) : ZMat n :=
  (M.updateCol i (p • M.col i + q • M.col j)).updateCol j (u • M.col i + v • M.col j)

def step (z : Fin n → ℤ) (i : Fin n) (s : ℤ × ZMat n) (j : Fin n) :
    ℤ × ZMat n :=
  if j = i ∨ z j = 0 then s
  else
    let a := s.1
    let b := z j
    let g := (Int.gcd a b : ℤ)
    (g, tabulate (mix s.2 i j (a / g) (b / g) (-Int.gcdB a b) (Int.gcdA a b)))

def finish (s : ℤ × ZMat n) (i : Fin n) : ZMat n :=
  if s.1 < 0 then tabulate (s.2.updateCol i ((-1 : ℤ) • s.2.col i)) else s.2

theorem extend_eq (z : Fin n → ℤ) :
    DLog.PrimitiveColumn.extend z =
      if hn : 0 < n then
        let i : Fin n := ⟨0, hn⟩
        finish ((List.finRange n).foldl (step z i) (z i, 1)) i
      else 1 := rfl

private theorem add_limit {p q a b : ℤ}
    (hp : |p| ≤ (B:ℤ)) (hq : |q| ≤ (B:ℤ)) (ha : |a| ≤ (A:ℤ)) (hb : |b| ≤ (A:ℤ)) :
    |p*a+q*b| ≤ ((2*B*A:ℕ):ℤ) := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul hp ha (abs_nonneg _) (Nat.cast_nonneg _))
    (mul_le_mul hq hb (abs_nonneg _) (Nat.cast_nonneg _))).trans_eq
  push_cast
  ring

private theorem mix_limit {M : ZMat n} (hm : ZLimit M A) (hB : 1 ≤ B)
    (i j : Fin n) {p q u v : ℤ} (hp : |p| ≤ (B:ℤ)) (hq : |q| ≤ (B:ℤ))
    (hu : |u| ≤ (B:ℤ)) (hv : |v| ≤ (B:ℤ)) :
    ZLimit (mix M i j p q u v) (2*B*A) := by
  intro k l
  rw [mix]
  by_cases ej : l=j
  · rw [ej,updateCol_self]
    exact add_limit hu hv (hm k i) (hm k j)
  rw [updateCol_ne ej]
  by_cases ei : l=i
  · rw [ei,updateCol_self]
    exact add_limit hp hq (hm k i) (hm k j)
  rw [updateCol_ne ei]
  exact hm.mono (Nat.le_mul_of_pos_left A (by omega)) k l

theorem step_limit {z : Fin n → ℤ} (hz : ∀ j, |z j| ≤ (B:ℤ)) (hB : 1 ≤ B)
    (i j : Fin n) {s : ℤ × ZMat n} (hs : |s.1| ≤ (B:ℤ)) (hm : ZLimit s.2 A) :
    |(step z i s j).1| ≤ (B:ℤ) ∧ ZLimit (step z i s j).2 (2*B*A) := by
  rw [step]
  split
  · exact ⟨hs,hm.mono (Nat.le_mul_of_pos_left A (by omega))⟩
  · rename_i h
    have nj := (not_or.mp h).2
    have e := gcd_limit hs (hz j) hB
    simp only [tabulate_eq,abs_of_nonneg (Int.natCast_nonneg _)]
    exact ⟨(gcd_size _ nj).trans (hz j),
      mix_limit hm hB i j (div_limit hs _) (div_limit (hz j) _) (by rw [abs_neg]; exact e.2) e.1⟩

private theorem pass_limit {z : Fin n → ℤ} (hz : ∀ j, |z j| ≤ (B:ℤ)) (hB : 1 ≤ B)
    (i : Fin n) (l : List (Fin n)) {s : ℤ × ZMat n} (hs : |s.1| ≤ (B:ℤ)) (hm : ZLimit s.2 A) :
    ZLimit (l.foldl (step z i) s).2 ((2*B)^l.length*A) := by
  induction l generalizing s A with
  | nil => simpa only [List.length_nil,pow_zero,one_mul,List.foldl_nil] using hm
  | cons j l ih =>
    obtain ⟨a,b⟩ := step_limit hz hB i j hs hm
    rw [List.length_cons,List.foldl_cons,pow_succ,mul_assoc]
    exact ih a b

private theorem finish_limit {s : ℤ × ZMat n} (h : ZLimit s.2 A) (i : Fin n) :
    ZLimit (finish s i) A := by
  rw [finish]
  split
  · rw [tabulate_eq]
    intro k l
    by_cases e : l=i
    · rw [e,updateCol_self]
      simpa using h k i
    rw [updateCol_ne e]
    exact h k l
  · exact h

theorem extend_limit {z : Fin n → ℤ} (hz : ∀ j, |z j| ≤ (B:ℤ)) (hB : 1 ≤ B) :
    ZLimit (DLog.PrimitiveColumn.extend z) ((2*B)^n) := by
  rw [extend_eq]
  split
  · rename_i hn
    let i : Fin n := ⟨0,hn⟩
    have lim := pass_limit hz hB i (List.finRange n) (s:=(z i,1)) (hz i) (ZLimit.one n)
    rw [List.length_finRange,mul_one] at lim
    exact finish_limit lim i
  · exact (ZLimit.one _).mono (Nat.one_le_pow _ _ (by omega))

end Completion
end ECDLP.Gauss.Quotient
