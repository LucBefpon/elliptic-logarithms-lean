import Review.formal.GaussSweepCharge

/-!
# Complete sequence of LLL passes and swaps

The sparse multiplication paths are refined by fully materialized
dense products, which give identical entries. Each iteration books
a full sweep, cumulative integer update, rational congruence and room
for the swap tables, even when there is no violation.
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


open DLog.RationalLLL (iterate support sparseChange sparseChange_eq sparseMul sparseMul_int)

def zProduct (N k : ℕ) (M T : ZMat n) : Charge (DLog.RationalLLL.Table n) :=
  let x := matrix k (liftQ M) (liftQ T)
  ⟨DLog.RationalLLL.store ((read x).map Rat.num),columns x+bookkeeping N k⟩

theorem z_product_spec {M : ZMat n} (h : ZLimit M (2^a)) (g : ZLimit T (2^b)) (r : n ≤ N)
    (p : dotWidth N a 0 b 0 ≤ k) :
    readTable (zProduct N k M T).out = M*T ∧
    (zProduct N k M T).columns ≤ matrixCap N k+bookkeeping N k := by
  obtain ⟨q,t⟩ := matrix_spec (Fields.integer h) (Fields.integer g) r r r p
  simp only [zProduct,q,read_store,←liftQ_mul]
  refine ⟨?_,Nat.add_le_add_right t _⟩
  ext i j
  simp [liftQ]

def localIterWidth (N a e b f : ℕ) :=
  max (sweepWidth N a e) (max (dotWidth N b 0 f 0) (turnWidth N a e f))

def iterationWidth (N a e : ℕ) :=
  let A := sweepBits N a e
  localIterWidth N A e (runBits N a e) (coefficientBits N A e A)

def iterationCap (N k : ℕ) :=
  sweepCap N k+(matrixCap N k+bookkeeping N k)+(matrixCap N k+matrixCap N k)

def paidIter (N k : ℕ) (δ : ℚ) : ℕ → QMat n → ZMat n → Charge (DLog.RationalLLL.Table n)
  | 0,_,T => ⟨DLog.RationalLLL.store T,0⟩
  | u+1,G,T =>
    let r := sweepPay N k δ n G
    let M := readTable r.out.cols
    match r.out.violation with
    | none =>
      let t := zProduct N k T M
      ⟨t.out,r.columns+t.columns⟩
    | some (i,j) =>
      let S := tabulate (M.submatrix id (Equiv.swap i j))
      let t := zProduct N k T S
      let x := turn k G S
      let y := paidIter N k δ u (read x.1) (readTable t.out)
      ⟨y.out,y.columns+(r.columns+t.columns+x.2)⟩

set_option maxHeartbeats 1000000 in
theorem iteration_spec {G₀ : QMat n} {j : ℕ} (h : Window G₀ N a e)
    (v : Sized δ 2) (p : iterationWidth N a e ≤ k) (r : Pass δ G₀ j G T)
    (u : ℕ) (f : j+u ≤ DLog.RationalLLL.fuel G₀) :
    readTable (paidIter N k δ u G T).out = readTable (iterate δ u G T) ∧
    (paidIter N k δ u G T).columns ≤ u*iterationCap N k := by
  induction u generalizing G T j with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ u ih =>
    have g := r.bounds h ((Nat.le_add_right _ _).trans f)
    have q := (le_max_right _ _).trans p
    have t := (le_max_left _ _).trans q
    obtain ⟨x,l⟩ := sweep_spec g.input v ((le_max_left _ _).trans p)
    rw [paidIter,iterate]
    simp only [x]
    cases bad : (sweep δ G).violation with
    | none =>
      obtain ⟨y,c⟩ := z_product_spec g.cumulative g.sweep g.input.rank t
      simp only [read_store,sparseMul_int,y,true_and]
      rw [Nat.succ_mul u (iterationCap N k)]
      exact (Nat.add_le_add l c).trans ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))
    | some ij =>
      obtain ⟨i,j'⟩ := ij
      let A := sweepBits N a e
      let S := swapped δ G i j'
      have b : ZLimit S (2^(coefficientBits N A e A)) := by
        rw [show S = swapped δ G i j' from rfl,swapped,tabulate_eq]
        exact fun _ _ => g.sweep _ _
      obtain ⟨y,c⟩ := z_product_spec g.cumulative b g.input.rank t
      obtain ⟨z,d⟩ := turn_spec g.input.range b ((le_max_right _ _).trans q)
      obtain ⟨m,p⟩ := ih (r.next bad) (by omega)
      rw [sparseChange_eq,tabulate_eq,sparseMul_int] at m p
      simp only [sparseChange_eq,tabulate_eq,sparseMul_int]
      unfold S swapped at y c z d
      unfold swapped at m p
      simp only [tabulate_eq] at y c z d m p
      simp only [z,y,m,true_and]
      rw [Nat.succ_mul u (iterationCap N k)]
      exact Nat.add_le_add p (Nat.add_le_add (Nat.add_le_add l c) d)

end ECDLP.Gauss.Quotient.Recursion.Binary
