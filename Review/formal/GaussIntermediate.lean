import Review.formal.GaussSweepBudget

/-!
# Inputs immediately before each size reduction, LLL run and search

The entry and exit bounds of a recursive call do not, on their own,
bound the intermediates fed to LLL and to the size reducer. The two
nontrivial cases are lifting a lower-rank transformation and completing
the shortest vector after an improving search.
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


def baseBits (N a e : ℕ) := coefficientBits N a e a
def factorMatrixBits (N a e : ℕ) :=
  max (baseBits N a e+1) ((1+baseBits N a e)*N)
def productBits (N a e : ℕ) := N + (baseBits N a e + factorMatrixBits N a e)
def turnBits (N a b : ℕ) := N + (N+(b+a)+b)
def workBits (N a e : ℕ) := max a (turnBits N a (productBits N a e))

theorem Window.widen (h : Window G N a e) : Window G N (workBits N a e) e :=
  h.increase (le_max_left _ _)

theorem Window.leading (h : Window G N a e) (p : k ≤ n) :
    Window (G.submatrix (Fin.castLE p) (Fin.castLE p)) N a e := by
  have g := h.range.restrict p (Fin.castLE p) (Fin.castLE p)
  exact ⟨g.rank,leading_valid h.valid p,g.gram,g.common⟩

theorem Window.magnify (h : Window G N a e) (u : IsUnit T) (v : ZLimit T (2^b)) :
    Window (change G T) N (turnBits N a b) e := by
  have g := QLimit.turn (s:=⟨G,0⟩) h.gram v h.rank
  have l : Fits (2^b) b := le_rfl
  have q : Fits (2^a) a := le_rfl
  have r := Fits.self N
  exact h.turn u (g.mono (r.mul ((r.mul (l.mul q)).mul l)))

theorem Window.product {U : ZMat n} (h : Window G N a e) (v : Window (change G T) N a e)
    (u : IsUnit T) (w : IsUnit U) (g : ZLimit U (2^(factorMatrixBits N a e))) :
    ZLimit (tabulate (T*U)) (2^(productBits N a e)) ∧
      Window (change G (tabulate (T*U))) N (workBits N a e) e := by
  have t := h.matrix v.gram
  have b : Fits (2^(baseBits N a e)) (baseBits N a e) := le_rfl
  have y : Fits (2^(factorMatrixBits N a e)) (factorMatrixBits N a e) := le_rfl
  have m := (((Fits.self n).up h.rank).mul (b.mul y)).matrix (t.mul g)
  rw [tabulate_eq]
  exact ⟨m,(h.magnify (u.mul w) m).increase (le_max_right _ _)⟩

def lifted (G : QMat (n+1)) (T : ZMat (n+1)) :=
  tabulate (T * onTail (SVP.basis (project (change G T))))

def completed (G : QMat n) (T : ZMat n) :=
  tabulate (T * DLog.PrimitiveColumn.extend (search (change G T)))

theorem Window.lifted {G : QMat (n+1)} {T : ZMat (n+1)} (h : Window G N a e)
    (v : Window (change G T) N a e) (u : IsUnit T) (p : Window (project (change G T)) N a e)
    (g : Window (change (project (change G T)) (SVP.basis (project (change G T)))) N a e) :
    ZLimit (Recursion.lifted G T) (2^(productBits N a e)) ∧
    Window (change G (Recursion.lifted G T)) N (workBits N a e) e := by
  have b : Fits (2^(baseBits N a e)) (baseBits N a e) := le_rfl
  exact h.product v u (DLog.Kannan.onTail_unit (SVP.basis_unit p.valid))
    ((b.succ.up (le_max_left _ _)).matrix (p.matrix g.gram).onTail)

theorem Window.completed (h : Window G N a e) (v : Window (change G T) N a e)
    (u : IsUnit T) (p : 0 < n) :
    ZLimit (Recursion.completed G T) (2^(productBits N a e)) ∧
    Window (change G (Recursion.completed G T)) N (workBits N a e) e := by
  have b : Fits (2^(baseBits N a e)) (baseBits N a e) := le_rfl
  have g := Completion.extend_limit (v.shortest p) (Nat.two_pow_pos _)
  exact h.product v u (DLog.PrimitiveColumn.extend_unit _)
    ((((Fits.two.mul b).pow n).up ((Nat.mul_le_mul_left _ h.rank).trans (le_max_right _ _))).matrix g)

theorem Running.window {G : QMat (n+1)} {x : Step (n+1)}
    (r : Running G N B x) (h : Call G N B D) (v : Fits B a) (w : Fits D e) :
    Window (change G x.matrix) N (capBits N a) (maxDenBits N a e) :=
  (h.turn r.unit r.gram).window v w

theorem Running.lifted {G : QMat (n+1)} {x : Step (n+1)}
    (r : Running G N B x) (h : Call G N B D) (v : Fits B a) (w : Fits D e) :
    let A := capBits N a
    let E := maxDenBits N a e
    ZLimit (Recursion.lifted G x.matrix) (2^(productBits N A E)) ∧
    Window (change G (Recursion.lifted G x.matrix)) N (workBits N A E) E := by
  have p := r.child h
  exact (h.window v w).lifted (r.window h v w) r.unit (p.window v w)
    ((p.turn (SVP.basis_unit p.valid) p.output).window v w)

end ECDLP.Gauss.Quotient.Recursion
