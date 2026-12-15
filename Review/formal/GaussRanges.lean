import Review.formal.GaussElimination

/-!
# Sizes in Schur complements, deletion minors and determinant returns

The relation includes every projection of a sweep or potential computation.
It also allows arbitrary submatrices and row permutations. No conditioning
or positivity is needed for the elimination bound.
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

variable {C : ℕ}


structure Range (G : QMat n) (N a e : ℕ) : Prop where
  rank : n ≤ N
  gram : QLimit G (2^a)
  common : ∃ D, 0 < D ∧ Fits D e ∧ Clears D G

theorem Window.range (h : Window G N a e) : Range G N a e := ⟨h.rank,h.gram,h.common⟩

inductive Stage (H : QMat m) : (n : ℕ) → QMat n → Prop where
  | start : Stage H m H
  | shuffle {n k : ℕ} {G : QMat n} (r : Stage H n G) (p : k ≤ n) (f g : Fin k → Fin n) :
    Stage H k (G.submatrix f g)
  | pivot {n : ℕ} {G : QMat (n+1)} (r : Stage H (n+1) G) (p : G 0 0 ≠ 0) :
    Stage H n (project G)

variable {H : QMat m}

theorem Stage.invariant (r : Stage H n G) (h : Minors H D L C) :
    n ≤ m ∧ ∃ u, Minors G D u C := by
  induction r with
  | start => exact ⟨le_rfl,L,h⟩
  | shuffle _ p f g ih =>
    obtain ⟨r,u,h⟩ := ih
    exact ⟨p.trans r,u,h.shuffle p f g⟩
  | pivot _ p ih =>
    obtain ⟨r,u,h⟩ := ih
    exact ⟨Nat.le_of_succ_le r,h.pivot p⟩

def minorBits (N a e : ℕ) := cofactorBits N (e+a)
def blockDenBits (N a e : ℕ) := minorBits N a e + e

theorem Stage.bound (r : Stage H n G) (h : Range H N a e) :
    Range G N (minorBits N a e) (blockDenBits N a e) := by
  obtain ⟨D,p,f,c⟩ := h.common
  obtain ⟨q,L,g⟩ := r.invariant (Minors.start p c h.gram h.rank)
  have b := (f.mul (show Fits (2^a) a from le_rfl)).cofactor N
  exact ⟨q.trans h.rank,g.limit.mono b,L*D,Nat.mul_pos g.pos p,(b.down g.small).mul f,
    fun i j => (g.entry i j).1⟩

theorem Stage.returned (r : Stage H n G) (h : Range H N a e) :
    G.det.den ≤ 2^(minorBits N a e + e*N) ∧
    |G.det.num| ≤ ((2^(minorBits N a e + e*N + minorBits N a e):ℕ):ℤ) := by
  obtain ⟨D,p,f,c⟩ := h.common
  obtain ⟨q,L,g⟩ := r.invariant (Minors.start p c h.gram h.rank)
  have b := (f.mul (show Fits (2^a) a from le_rfl)).cofactor N
  have t := g.all n le_rfl id id
  rw [Matrix.submatrix_id_id,← Nat.cast_pow,← Nat.cast_mul] at t
  have pos := Nat.mul_pos g.pos (Nat.pow_pos p (n:=n))
  have lb : (1:ℚ) ≤ ↑(L*D^n) := by exact_mod_cast pos
  have l := t.2
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at l
  have u := t.1.sizes pos ((le_mul_of_one_le_left (abs_nonneg _) lb).trans l)
  have z := (b.down g.small).mul ((f.pow n).up (Nat.mul_le_mul_left e (q.trans h.rank)))
  exact ⟨u.1.trans z,(z.mul b).int u.2⟩

/-- Positive projections occurring in both the sweep and potential routines. -/
inductive Chain (H : QMat m) : (n : ℕ) → QMat n → Prop where
  | start : Chain H m H
  | step {n : ℕ} {G : QMat (n+1)} (r : Chain H (n+1) G) :
    Chain H n (tabulate (DLog.RationalLLL.project G (DLog.RationalLLL.coefficients G)))

theorem Chain.facts (r : Chain H n G) (h : Window H N a e) :
    Stage H n G ∧ Valid G ∧ QLimit G (2^a) := by
  induction r with
  | start => exact ⟨.start,h.valid,h.gram⟩
  | step _ ih =>
    rw [tabulate_eq,project_is]
    exact ⟨ih.1.pivot ((SVP.pos ih.2.1).diag_pos.ne'),project_valid ih.2.1,ih.2.2.proj ih.2.1⟩

theorem Chain.window (r : Chain H n G) (h : Window H N a e) :
    Window G N a (blockDenBits N a e) := by
  obtain ⟨s,v,q⟩ := r.facts h
  have u := s.bound h.range
  exact ⟨u.rank,v,q,u.common⟩

theorem Window.potential_values (h : Window G N a e) :
    (DLog.RationalLLL.potential G).den ≤ 2^(e*(N*(N+1))) ∧
    |(DLog.RationalLLL.potential G).num| ≤ ((2^(e*(N*(N+1)) + a*(N*N)):ℕ):ℤ) := by
  obtain ⟨D,p,f,c⟩ := h.common
  have p' : (0:ℚ) < D := by exact_mod_cast p
  have t := DLog.RationalLLL.potential_integral (positive_dilate h.valid D p')
    (fun i j => c i j)
  rw [DLog.RationalLLL.potential_scale h.valid p',← Nat.cast_pow] at t
  have l := potential_le h.valid h.gram (by positivity)
  rw [← Nat.cast_pow] at l
  have u := Whole.sizes t (Nat.pow_pos p) l
  have v := (f.pow (n*(n+1)/2)).up (Nat.mul_le_mul_left e <|
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul h.rank (Nat.succ_le_succ h.rank)))
  exact ⟨u.1.trans v,(v.mul (((show Fits (2^a) a from le_rfl).pow _).up
    (Nat.mul_le_mul_left a (Nat.mul_le_mul h.rank h.rank)))).int u.2⟩

end ECDLP.Gauss.Quotient.Recursion
