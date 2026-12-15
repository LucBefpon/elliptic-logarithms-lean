import Review.formal.GaussFuel

/-!
# Every actual swap and matrix passed to a rational LLL pass

A sweep is size reduction by a unit upper triangular matrix. It keeps
the original Gram–Schmidt lengths and bounds each new column norm by
n times the old diagonal cap. A subsequent swap simply permutes the
columns. The number of passes was bounded independently, so even this
coarse multiplicative loss per pass costs only polynomially many bits.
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

open DLog.RationalLLL (sparseChange sparseChange_eq sparseMul sparseMul_int support)
variable {δ : ℚ} {T : ZMat n}

theorem Window.increase (h : Window G N a e) (ab : a ≤ b) : Window G N b e :=
  ⟨h.rank,h.valid,h.gram.mono (Nat.pow_le_pow_right (by decide) ab),h.common⟩

theorem Window.turn (h : Window G N a e) {U : ZMat n} (hu : IsUnit U)
    (g : QLimit (change G U) (2^b)) : Window (change G U) N b e := by
  obtain ⟨D,p,f,c⟩ := h.common
  exact ⟨h.rank,h.valid.change hu,g,D,p,f,c.change U⟩

theorem permute_limit {U : ZMat n} (hu : IsUnit U) (hg : Valid G) (h : QLimit (change G U) B)
    (i j : Fin n) : QLimit (change G (U.submatrix id (Equiv.swap i j))) B := by
  apply limit_of_diagonal (hg.change (DLog.RationalLLL.swap_isUnit hu i j))
  intro k
  rw [←norm_column]
  change normSq G (U.col (Equiv.swap i j k)) ≤ _
  rw [norm_column]
  exact (le_abs_self _).trans (h _ _)

theorem Window.sized (h : Window G N a e) :
    Window (change G (sizeReduce G)) N (a+N) e := by
  have f : n * 2^a ≤ 2^(a+N) := by
    rw [Nat.add_comm,pow_add]
    exact Nat.mul_le_mul_right _ (h.rank.trans (Fits.self _))
  exact h.turn (DLog.RationalLLL.sizeReduce_isUnit _) ((h.gram.sized h.valid).mono f)

def swapped (δ : ℚ) (G : QMat n) (i j : Fin n) :=
  tabulate ((readTable (sweep δ G).cols).submatrix id (Equiv.swap i j))

theorem swap_unit (δ : ℚ) (G : QMat n) (i j : Fin n) : IsUnit (swapped δ G i j) := by
  rw [swapped,tabulate_eq,sweep_change]
  exact DLog.RationalLLL.swap_isUnit (DLog.RationalLLL.sizeReduce_isUnit _) _ _

theorem Window.swapped (h : Window G N a e) (δ : ℚ) (i j : Fin n) :
    Window (change G (Recursion.swapped δ G i j)) N (a+N) e := by
  apply h.turn (swap_unit _ _ _ _)
  rw [Recursion.swapped,tabulate_eq,sweep_change]
  exact permute_limit (DLog.RationalLLL.sizeReduce_isUnit _) h.valid h.sized.gram _ _

/-- Exactly the recursive argument of the implementation after a failed
adjacent test. The initial state is also a stage. -/
inductive Pass (δ : ℚ) (G₀ : QMat n) : ℕ → QMat n → ZMat n → Prop where
  | start : Pass δ G₀ 0 G₀ 1
  | next {k : ℕ} {G : QMat n} {T : ZMat n} (r : Pass δ G₀ k G T) {i j : Fin n}
      (bad : (sweep δ G).violation = some (i,j)) :
      Pass δ G₀ (k+1) (sparseChange G (swapped δ G i j) (support (swapped δ G i j)))
        (tabulate (sparseMul T (swapped δ G i j) (support (swapped δ G i j))))

variable {G₀ : QMat n}

theorem Pass.invariant (r : Pass δ G₀ k G T) (h : Window G₀ N a e) :
    IsUnit T ∧ G = change G₀ T ∧ Window G N (a+N*k) e := by
  induction r with
  | start => exact ⟨isUnit_one,(DLog.ReductionSpec.change_one _).symm,by simpa using h⟩
  | @next k G T r i j bad ih =>
    obtain ⟨u,c,w⟩ := ih
    rw [sparseChange_eq,tabulate_eq,sparseMul_int,Nat.mul_succ,← Nat.add_assoc]
    refine ⟨u.mul (swap_unit _ _ _ _),?_,w.swapped _ _ _⟩
    rw [change_mul,←c]

def sweepBits (N a e : ℕ) := a + N*(passes N a e + 1)

structure PassHeights (G : QMat n) (T : ZMat n) (δ : ℚ) (N a e : ℕ) : Prop where
  input : Window G N (sweepBits N a e) e
  cumulative : ZLimit T (2^(coefficientBits N a e (sweepBits N a e)))
  sweep : ZLimit (readTable (DLog.RationalLLL.sweep δ G).cols)
    (2^(coefficientBits N (sweepBits N a e) e (sweepBits N a e)))
  updated : ZLimit (T * readTable (DLog.RationalLLL.sweep δ G).cols)
    (2^(coefficientBits N a e (sweepBits N a e)))

theorem Pass.bounds (r : Pass δ G₀ k G T) (h : Window G₀ N a e) (hk : k ≤ fuel G₀) :
    PassHeights G T δ N a e := by
  obtain ⟨_,eq,w⟩ := r.invariant h
  have p := hk.trans h.fuel
  have s : a+N*k+N ≤ sweepBits N a e := by
    rw [Nat.add_assoc,← Nat.mul_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left N (Nat.succ_le_succ p)) _
  have g := w.increase ((Nat.le_add_right _ _).trans s)
  have sized := (w.sized.increase s).gram
  refine ⟨g,h.matrix (by rw [←eq]; exact g.gram),?_,?_⟩
  · rw [sweep_change]
    exact g.matrix sized
  · rw [sweep_change]
    apply h.matrix
    rw [change_mul,←eq]
    exact sized

end ECDLP.Gauss.Quotient.Recursion
