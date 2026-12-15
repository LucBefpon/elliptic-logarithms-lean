import Review.formal.GaussExtendCharge

/-!
# Pricing the quasi-HKZ diagonal comparison and prefix placement
-/


namespace ECDLP.Gauss.Quotient.Recursion.Binary

variable {x y k a b d : ℕ}

open Matrix
open DLog.RationalGeometry (QMat QV QCols)
open scoped Matrix

variable {n m p N e f : ℕ} {u v : ℚ}

open DLog.RationalLLL (coefficients corrections corrections_apply readTable firstViolation
  sweep read_store sizeReduce)
open DLog.Realization (ZMat)
open DLog.FastMatrix (tabulate tabulate_eq)
variable {G : QMat n} {H : QMat m} {δ : ℚ} {T : ZMat n}

open DLog.GramMatrix (change onPrefix)
open DLog.Kannan (Step reduce save onTail project tailStep improve finish save_matrix)
open DLog.ReductionSpec (cost loopWork lastWork shorten)
open DLog.RationalLLL (lll gauss)
open DLog.GramShortest (first search vector)

variable {A B D E R P L c j l : ℕ}


theorem pad {T : ZMat n} (v : ZLimit T (2^a)) (r : a ≤ b) : ZLimit T (2^b) :=
  v.mono (Nat.pow_le_pow_right (by decide) r)

theorem prefix_limit (h : ZLimit T (2^a)) (r : n ≤ m) : ZLimit (onPrefix m T) (2^a) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le r
  rw [DLog.GramMatrix.onPrefix_eq,DLog.Realization.extend,DLog.Realization.pack]
  intro i j
  rw [Matrix.submatrix_apply]
  cases finSumFinEquiv.symm i with
  | inl i =>
    cases finSumFinEquiv.symm j with
    | inl j => exact h i j
    | inr j => simp
  | inr i =>
    cases finSumFinEquiv.symm j with
    | inl j => simp
    | inr j => exact (ZLimit.one s).mono (Nat.two_pow_pos a) i j

def pairWidth (a e : ℕ) := expand (max 2 (e+a))
def pairCap (k : ℕ) := rationalCap k+rationalCap k+lessCap k

def unacceptable (k : ℕ) (G : QMat (n+3)) : Charge Bool :=
  let x := product k 3 (G 0 0)
  let y := product k 4 (G 1 1)
  let t := less k (value y) (value x)
  ⟨t.out,x.columns+y.columns+t.columns⟩

theorem unacceptable_spec {G : QMat (n+3)} (h : Window G N a e) (p : pairWidth a e ≤ k) :
    (unacceptable k G).out = decide (4*G 1 1 < 3*G 0 0) ∧
    (unacceptable k G).columns ≤ pairCap k := by
  have h₃ : Sized (3:ℚ) 2 := by
    simpa only [Int.cast_ofNat] using Sized.of_int (r:=2) (i:=3) (by decide)
  have h₄ : Sized (4:ℚ) 2 := by
    simpa only [Int.cast_ofNat] using Sized.of_int (r:=2) (i:=4) (by decide)
  have f := (expand_le _).trans p
  have a₀ := h₃.up (le_max_left 2 (e+a))
  have b₀ := h₄.up (le_max_left 2 (e+a))
  have x := (sized (h.range.digit 0 0)).up (le_max_right 2 (e+a))
  have y := (sized (h.range.digit 1 1)).up (le_max_right 2 (e+a))
  obtain ⟨l,t⟩ := product_bound (a₀.up f) (x.up f)
  obtain ⟨m,u⟩ := product_bound (b₀.up f) (y.up f)
  obtain ⟨q,v⟩ := less_bound ((b₀.mul y).up p) ((a₀.mul x).up p)
  simp only [unacceptable,value_eq l,value_eq m,q,true_and]
  exact Nat.add_le_add (Nat.add_le_add t u) v

end ECDLP.Gauss.Quotient.Recursion.Binary
