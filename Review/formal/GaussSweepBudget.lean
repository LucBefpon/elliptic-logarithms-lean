import Review.formal.GaussTraversal

/-!
# Projections, correction sums and outputs of the imported LLL procedure

Only successful swaps change the cumulative matrix. The estimates also
bound the possible final size reduction with no swap and the zero-fuel
exit. The correction bound applies to every prefix of the actual fold.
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

open DLog.RationalLLL (coefficients corrections run iterate read_store sparseMul_int)
variable {T : ZMat n} {δ : ℚ} {H : QMat m}


theorem Digit.listSum {ι : Type} (F : ι → ℚ) (l : List ι) (h : ∀ i, Digit (F i) a e) :
    Digit (l.map F).sum (a+l.length) (e*l.length) := by
  induction l with
  | nil => rw [List.map_nil,List.sum_nil]; exact .zero _ _
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.add_comm (e*l.length),
      ← Nat.add_assoc]
    exact ((h i).add ih).raise (by omega) le_rfl

def columnCorrection (u : Vector ℚ n) (M : ZMat n) (j : Fin n)
    (l : List (Fin n)) : ℚ :=
  l.foldl (fun x i =>
    let z := M i j
    if z = 0 then x else if z = 1 then x + u.get i else x + u.get i * (z : ℚ)) 0

theorem columnCorrection_eq (u : Vector ℚ n) (M : ZMat n) (j : Fin n) (l : List (Fin n)) :
    columnCorrection u M j l = (l.map (fun i => u.get i * (M i j:ℚ))).sum := by
  rw [columnCorrection,List.sum_eq_foldl,List.foldl_map]
  congr 1
  funext x i
  by_cases p : M i j = 0
  · simp [p]
  by_cases q : M i j = 1 <;> simp [p,q]

theorem Range.coeff {G : QMat (n+1)} (h : Range G N a e) (i : Fin n) :
    Digit ((coefficients G).get i) (a+(e+a)) (e+(e+a)) := by
  rw [coefficients,DLog.FastMatrix.get_ofFn,div_eq_mul_inv]
  exact (h.digit _ _).mul (h.digit _ _).inv

theorem Range.correction {G : QMat (n+1)} (h : Range G N a e) (u : ZLimit T (2^b))
    (j : Fin n) (k : ℕ) :
    Digit (columnCorrection (coefficients G) T j ((List.finRange n).take k))
      (a+(e+a)+b+N) ((e+(e+a))*N) := by
  rw [columnCorrection_eq]
  have p : ((List.finRange n).take k).length ≤ N := by
    rw [List.length_take,List.length_finRange]
    exact (min_le_right _ _).trans (Nat.le_of_succ_le h.rank)
  have v := Digit.listSum (fun i => (coefficients G).get i * (T i j:ℚ)) ((List.finRange n).take k)
    (fun i => (h.coeff i).mul (Digit.int (u i j)))
  rw [Nat.add_zero] at v
  exact v.raise (Nat.add_le_add_left p _) (Nat.mul_le_mul_left _ p)

def sizeBits (N a e : ℕ) := coefficientBits N a e (a+N)
def runBits (N a e : ℕ) := coefficientBits N a e (sweepBits N a e)

theorem Window.sweep_matrix (h : Window G N a e) (δ : ℚ) :
    ZLimit (readTable (sweep δ G).cols) (2^(sizeBits N a e)) := by
  rw [sweep_change]
  exact h.matrix h.sized.gram

theorem Window.correction {G : QMat (n+1)} (h : Window G N a e) (δ : ℚ)
    (j : Fin n) (k : ℕ) :
    let A := tabulate (DLog.RationalLLL.project G (coefficients G))
    let M := readTable (sweep δ A).cols
    Digit (columnCorrection (coefficients G) M j ((List.finRange n).take k))
      (a+(e+a)+sizeBits N a (blockDenBits N a e)+N) ((e+(e+a))*N) := by
  have t := (Chain.step Chain.start).window h
  exact h.range.correction (t.sweep_matrix δ) j k

theorem Window.rounded {G : QMat (n+1)} (h : Window G N a e) (δ : ℚ) (j : Fin n) :
    let A := tabulate (DLog.RationalLLL.project G (coefficients G))
    let M := readTable (sweep δ A).cols
    |(corrections (coefficients G) M).get j| ≤ ((2^(sizeBits N a e):ℕ):ℤ) := by
  have t := h.sweep_matrix δ 0 j.succ
  rw [sweep,DLog.RationalLLL.read_store] at t
  exact t

theorem Pass.output {G₀ : QMat n} (r : Pass δ G₀ k G T) (h : Window G₀ N a e)
    (steps : ℕ) (u : k+steps ≤ fuel G₀) :
    ZLimit (readTable (iterate δ steps G T)) (2^(runBits N a e)) := by
  induction steps generalizing k G T with
  | zero =>
    rw [iterate,read_store]
    exact (r.bounds h u).cumulative
  | succ steps ih =>
    rw [iterate]
    dsimp only
    split
    · rw [read_store,sparseMul_int]
      exact (r.bounds h ((Nat.le_add_right _ _).trans u)).updated
    · rename_i i j bad
      exact ih (r.next bad) (by omega)

theorem Window.run (h : Window G N a e) (δ : ℚ) :
    ZLimit (readTable (DLog.RationalLLL.run δ G)) (2^(runBits N a e)) := by
  rw [DLog.RationalLLL.run,tabulate_eq]
  exact Pass.start.output h _ (by simp)

end ECDLP.Gauss.Quotient.Recursion
