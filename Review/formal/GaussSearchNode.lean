import Review.formal.GaussIntervalBudget

/-!
# All calls of the shortest-vector visit

Reachability is defined by exactly the loop counter and integer endpoints
used by GramShortest. The prefix magnitude exponent is linear in the
depth. The denominator exponent of the residual grows independently.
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

open DLog.RationalCenters (blockCenter blockSq minor update)
open DLog.GramShortest (bounds visit consider vector)
open DLog.ExactBall (rationalInterval rationalState rationalChoices nodeCount rationalVisits)
variable {z : List ℤ} {v : QV n} {d : ℕ}

variable {q E : ℚ} {t : List ℚ} {i : ℤ} {j : ℕ}


def radius (G : QMat n) := normSq G (first n)
def options (G : QMat n) (z : List ℤ) (q E : ℚ) := bounds (center G z) q E
def candidate (G : QMat n) (z : List ℤ) (q E : ℚ) (j : ℕ) := (options G z q E).1 + (j:ℤ)
def residual (G : QMat n) (z : List ℤ) (q E : ℚ) (j : ℕ) :=
  E - q * ((candidate G z q E j:ℚ) - center G z)^2

inductive Node (G : QMat n) : List ℚ → ℚ → List ℤ → Prop where
  | start : Node G (blockSq G) (radius G) []
  | child {q E : ℚ} {t : List ℚ} {z : List ℤ} (r : Node G (q::t) E z)
      (j : ℕ) (l : j < (options G z q E).2) :
    Node G t (residual G z q E j) (candidate G z q E j :: z)

def stepBits (N a e : ℕ) :=
  endpointBits a (squareBits N a e) (centerDenBits N a e) (centerBits N a e)
def energyStep (N a e : ℕ) := squareBits N a e + centerDenBits N a e * 2
def listBits (N a e : ℕ) := stepBits N a e * N
def remainingBits (N a e : ℕ) := e + energyStep N a e * N

theorem Range.radius (h : Range G N a e) : Digit (Recursion.radius G) a e := by
  cases n with
  | zero =>
    have q : Recursion.radius G = 0 := by simp [Recursion.radius,normSq,dotProduct]
    rw [q]
    exact .zero _ _
  | succ n =>
    rw [Recursion.radius,normSq_first]
    exact h.digit _ _

structure Prefix (G : QMat n) (t : List ℚ) (E : ℚ) (z : List ℤ) (N a e : ℕ) : Prop where
  state : rationalState (center G) (blockSq G) (radius G) z = (t,E)
  length : z.length+t.length=n
  subset : ∀ q ∈ t, q ∈ blockSq G
  budget : Digit E a (e + energyStep N a e * z.length)
  coeff : ListCap z (stepBits N a e * z.length)

theorem Node.prefix (r : Node G t E z) (h : Window G N a e) : Prefix G t E z N a e := by
  induction r with
  | start =>
    refine ⟨rfl,by simp [h.range.squares.1],fun _ m => m,by simpa using h.range.radius,?_⟩
    simp [ListCap]
  | @child q E t z r j l ih =>
    have m := ih.subset q List.mem_cons_self
    have w := h.range.squares.2 _ m
    have p := h.positive_squares _ m
    have c := h.range.center ih.coeff
    have b := endpoints ih.budget w c
    refine ⟨by rw [rationalState,ih.state]; rfl,?_,?_,?_,?_⟩
    · rw [List.length_cons] at *
      have u := ih.length
      rw [List.length_cons] at u
      omega
    · exact fun _ g => ih.subset _ (List.mem_cons_of_mem _ g)
    · rw [List.length_cons,Nat.mul_succ,← Nat.add_assoc]
      exact child_budget ih.budget w p c (bounds_energy p l)
    · rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
      exact (ih.coeff.raise (Nat.le_add_left _ _)).cons (b.member j l)

theorem Node.uniform (r : Node G t E z) (h : Window G N a e) :
    z.length ≤ N ∧ Digit E a (remainingBits N a e) ∧ ListCap z (listBits N a e) := by
  have u := r.prefix h
  have l := (Nat.le_add_right _ t.length).trans (u.length.le.trans h.rank)
  exact ⟨l,u.budget.raise le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _),
    u.coeff.raise (Nat.mul_le_mul_left _ l)⟩

theorem Node.local_bounds (r : Node G (q::t) E z) (h : Window G N a e) :
    Digit (center G z) (centerBits N a e + listBits N a e) (centerDenBits N a e) ∧
    Digit q (squareBits N a e) (squareBits N a e) ∧
    IntervalCap (options G z q E) (listBits N a e) := by
  have u := r.prefix h
  have w := h.range.squares.2 _ (u.subset _ List.mem_cons_self)
  have c := h.range.center u.coeff
  have l := u.length
  rw [List.length_cons] at l
  have p : z.length+1 ≤ N := by have := h.rank; omega
  refine ⟨h.range.center (r.uniform h).2.2,w,?_⟩
  have v := endpoints u.budget w c
  have m : stepBits N a e * (z.length+1) ≤ listBits N a e := Nat.mul_le_mul_left _ p
  rw [Nat.mul_succ,Nat.add_comm] at m
  exact ⟨v.lower.trans (Int.ofNat_le.mpr <| Nat.pow_le_pow_right (by decide) m),
    v.length.up (Nat.add_le_add_right m _),
    fun j g => (v.member j g).trans (Int.ofNat_le.mpr <| Nat.pow_le_pow_right (by decide) m)⟩

end ECDLP.Gauss.Quotient.Recursion
