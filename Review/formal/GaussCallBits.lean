import Review.formal.GaussCallTree

/-!
# Binary heights throughout all recursive Kannan calls

The tree certificate concerns every reduction input, iteration Gram,
projection and reduction output. It supplies the inverse Gram bound
needed to control integral coefficients of changes of basis and the
incumbent shortest vector. All binary exponents are polynomials.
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

variable {a b e : ℕ}

def axisBits (N b : ℕ) := N+b
def coreBits (N b : ℕ) := N+1+axisBits N b
def capBits (N b : ℕ) := 1+coreBits N b
def factorBits (N b e : ℕ) := e+(capBits N b+1)
def maxDenBits (N b e : ℕ) := factorBits N b e * (N+1)

theorem cap_fits (N : ℕ) (h : Fits B b) : Fits (cap N B) (capBits N b) :=
  Fits.two.mul ((Fits.self (N+1)).mul ((show Fits (2^N) N from le_rfl).mul h))

theorem maxDen_fits (N : ℕ) (h : Fits B b) (g : Fits D e) :
    Fits (maxDen N B D) (maxDenBits N b e) :=
  (g.mul (cap_fits N h).succ).pow _

structure Window (G : QMat n) (N a e : ℕ) : Prop where
  rank : n ≤ N
  valid : Valid G
  gram : QLimit G (2^a)
  common : ∃ D, 0 < D ∧ Fits D e ∧ Clears D G

theorem Call.window (h : Call G N B D) (f : Fits B b) (g : Fits D e) :
    Window G N (capBits N b) (maxDenBits N b e) := by
  obtain ⟨E,p,l,c⟩ := h.common
  exact ⟨h.rank,h.valid,h.gram.mono (cap_fits N f),E,p,(maxDen_fits N f g).down l,c⟩

theorem Call.windows (h : Call G N B D) (f : Fits B b) (g : Fits D e) :
    checkTree (fun _ H => Window H N (capBits N b) (maxDenBits N b e)) n G :=
  h.tree (fun _ c => c.window f g)

def inverseBits (N a e : ℕ) := e*N + cofactorBits N a
def coefficientBits (N a e b : ℕ) := inverseBits N a e + b + 1

theorem Window.sizes (h : Window G N a e) (i j : Fin n) :
    (G i j).den ≤ 2^e ∧ |(G i j).num| ≤ ((2^(e+a):ℕ):ℤ) := by
  obtain ⟨D,p,f,c⟩ := h.common
  have b := c.sizes p h.gram i j
  exact ⟨b.1.trans f,(f.mul (show Fits (2^a) a from le_rfl)).int b.2⟩

theorem Window.inverse (h : Window G N a e) :
    QLimit G⁻¹ (2^(inverseBits N a e)) := by
  obtain ⟨D,p,f,c⟩ := h.common
  have b : 1 * D^n ≤ 2^(e*N) := by
    rw [one_mul]
    exact ((f.pow n).up (Nat.mul_le_mul_left _ h.rank))
  have g := c.volume.inverse p one_pos h.valid b h.rank h.gram
  exact g.mono ((show Fits (2^(e*N)) (e*N) from le_rfl).mul
    ((show Fits (2^a) a from le_rfl).cofactor N))

theorem Window.matrix (h : Window G N a e) {U : ZMat n}
    (g : QLimit (change G U) (2^b)) : ZLimit U (2^(coefficientBits N a e b)) :=
  (change_bound h.valid h.inverse g).mono
    (((show Fits (2^(inverseBits N a e)) _ from le_rfl).mul
      (show Fits (2^b) b from le_rfl)).succ)

theorem Window.vector (h : Window G N a e) {z : Z n}
    (g : normSq G z ≤ ((2^b:ℕ):ℚ)) (i : Fin n) :
    |z i| ≤ ((2^(coefficientBits N a e b):ℕ):ℤ) := by
  let X : Columns n 1 := Matrix.of fun i _ => z i
  have cap := column_bound h.valid h.inverse (X:=X) (B:=2^b) (fun _ => g)
  exact (((show Fits (2^(inverseBits N a e)) _ from le_rfl).mul
    (show Fits (2^b) b from le_rfl)).succ).int (cap i 0)

theorem Window.shortest (h : Window G N a e) (hn : 0 < n) (i : Fin n) :
    |search G i| ≤ ((2^(coefficientBits N a e a):ℕ):ℤ) := by
  have b := (DLog.GramShortest.search_spec h.valid hn).2 _ (DLog.GramShortest.first_ne_zero hn)
  apply h.vector _ i
  cases n with
  | zero => omega
  | succ k =>
    rw [normSq_first] at b
    exact b.trans ((le_abs_self _).trans (h.gram _ _))

theorem outer_windows {s : State N} {t : State n} (r : Reached s n t)
    (hs : Regular s) (hd : 0 < D) (hi : Clears D s.G) (hg : QLimit s.G A)
    (hD : Fits D e) (hA : Fits A a) :
    checkTree (fun _ H => Window H N (capBits N (stateBits N e a))
      (maxDenBits N (stateBits N e a) (denBits N e))) n t.G := by
  obtain ⟨dim,ht,_⟩ := r.invariant hs hd hi
  obtain ⟨E,p,b,c,_⟩ := r.common hs hd hi
  have call := Call.start dim p ht.valid (r.limit hs hd hi hg).1 c
  exact call.windows (hD.state hA _) ((hD.den _).down b)

end ECDLP.Gauss.Quotient.Recursion

namespace ECDLP.Gauss.Quotient.Ambient
open Matrix
open DLog.RationalGeometry (QMat QV QCols castMatrix castVec)
open DLog.GramMatrix (Valid change)
open DLog.Realization (ZMat)
open DLog.Kannan (onTail project)
open DLog.FastMatrix (tabulate tabulate_eq)
open scoped Matrix

variable {n : ℕ}

variable {d : ℕ}


open Recursion (checkTree Window capBits maxDenBits)
variable {b : ℕ} {w : QV d} {M : QMat d}

def outerBits (d b : ℕ) := stateBits (2*d) (denominatorBits d b) (ambientBits d b)
def kernelBits (d b : ℕ) := capBits (2*d) (outerBits d b)
def kernelDenBits (d b : ℕ) :=
  maxDenBits (2*d) (outerBits d b) (denBits (2*d) (denominatorBits d b))

theorem tree_heights (hw : ∀ i, w i ≠ 0) (hm : Mᵀ=M) (h : Input w M (2^b))
    {t : State n} (r : Reached (start w M) n t) :
    checkTree (fun _ G => Window G (2*d) (kernelBits d b) (kernelDenBits d b)) n t.G := by
  have e := Recursion.outer_windows r (regular hw hm) (gramDen_pos w M) (clears w M)
    (h.bound hw).gram (h.den_fits hw) (input_fits d b)
  rw [rank_eq] at e
  exact e

end ECDLP.Gauss.Quotient.Ambient
