import Review.formal.GaussDigits

/-!
# Rational centers and Gram–Schmidt weights at any depth

A center depends linearly on the coefficients fixed so far. We estimate
the actual reverse-list and last-coordinate recursion, including the
normal equations. Only the magnitude bound depends on those coefficients.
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


def ListCap (z : List ℤ) (b : ℕ) : Prop := ∀ i ∈ z, |i| ≤ ((2^b:ℕ):ℤ)

theorem ListCap.raise (h : ListCap z a) (ab : a ≤ b) : ListCap z b :=
  fun _ m => (h _ m).trans (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) ab))

theorem ListCap.reverse (h : ListCap z b) : ListCap z.reverse b :=
  fun _ m => h _ (List.mem_reverse.mp m)

theorem ListCap.cons {i : ℤ} (h : ListCap z b) (p : |i| ≤ ((2^b:ℕ):ℤ)) :
    ListCap (i::z) b := by
  intro k m
  rcases List.mem_cons.mp m with rfl | r
  · exact p
  · exact h k r

def center (G : QMat n) := blockCenter G 0 (fun _ => 0)
def centerBits (N a e : ℕ) := inverseEntryBits N a e + a + N + N
def centerDenBits (N a e : ℕ) := (inverseEntryBits N a e + e*N)*N
def squareBits (N a e : ℕ) := inverseEntryBits N a e + inverseEntryBits N a e

theorem Range.minor {G : QMat (n+1)} (h : Range G N a e) :
    Range (DLog.RationalCenters.minor G) N a e :=
  h.restrict (Nat.le_succ _) _ _

theorem Range.squares (h : Range G N a e) :
    (blockSq G).length = n ∧ ∀ q ∈ blockSq G,
      Digit q (squareBits N a e) (squareBits N a e) := by
  induction n with
  | zero => simp [blockSq]
  | succ n ih =>
    obtain ⟨l,s⟩ := ih h.minor
    rw [blockSq]
    refine ⟨by rw [List.length_cons,l],?_⟩
    intro q m
    rcases List.mem_cons.mp m with rfl | r
    · exact (h.inverse _ _).inv
    · exact s _ r

theorem Window.positive_squares (h : Window G N a e) : ∀ q ∈ blockSq G, 0 < q := by
  obtain ⟨R,p,f⟩ := tri_rep h.valid
  exact (DLog.RationalCenters.blockSq_spec p f).1

def Shift (v : QV n) (a e b d : ℕ) := ∀ i, Digit (v i) (a+b+d) (e*d)

theorem Shift.update {G : QMat (n+1)} {v : QV (n+1)} {i : ℤ} (g : Shift v a e b d)
    (h : Range G N a e) (hi : |i| ≤ ((2^b:ℕ):ℤ)) :
    Shift (DLog.RationalCenters.update G v i) a e b (d+1) := by
  intro j
  unfold DLog.RationalCenters.update
  apply (((h.digit _ _).mul (Digit.int hi)).add (g _)).raise
  · omega
  · rw [Nat.mul_succ]
    omega

theorem Range.center_value (h : Range G N a e) (g : Shift v a e b d) (p : d+n ≤ N)
    (l : ListCap z b) :
    Digit (blockCenter G v (fun _ => 0) z) (centerBits N a e+b) (centerDenBits N a e) := by
  induction n generalizing z d with
  | zero => rw [blockCenter]; exact Digit.zero _ _
  | succ n ih =>
    rw [blockCenter]
    have t := l.reverse
    cases f : z.reverse with
    | nil =>
      change Digit (-(∑ j, DLog.RationalGeometry.inverse G (Fin.last n) j * v j)) _ _
      apply (Digit.total _ h.rank (fun j => (h.inverse _ _).mul (g j))).neg.raise
      · unfold centerBits; omega
      · exact Nat.mul_le_mul_right N (Nat.add_le_add_left
          (Nat.mul_le_mul_left e (show d ≤ N by omega)) _)
    | cons i u =>
      rw [f] at t
      have q : ListCap u b := fun _ m => t _ (List.mem_cons_of_mem _ m)
      exact ih h.minor (g.update h (t i List.mem_cons_self)) (by omega) q.reverse

theorem Range.center (h : Range G N a e) (l : ListCap z b) :
    Digit (Recursion.center G z) (centerBits N a e+b) (centerDenBits N a e) :=
  h.center_value (d:=0) (fun _ => Digit.zero _ _) (by simpa using h.rank) l

theorem ListCap.vector (h : ListCap z b) (i : Fin n) :
    |DLog.GramShortest.vector n z i| ≤ ((2^b:ℕ):ℤ) := by
  unfold DLog.GramShortest.vector
  cases q : z[i.val]? with
  | none => simp
  | some j => exact h j (List.mem_of_getElem? q)

theorem Range.norm (h : Range G N a e) (l : ListCap z b) :
    Digit (normSq G (vector n z)) (b+(a+b+N)+N) (e*N*N) := by
  change Digit (∑ i, (vector n z i:ℚ) * (∑ j, G i j * (vector n z j:ℚ))) _ _
  have t := Digit.total (fun i => (vector n z i:ℚ) * (∑ j, G i j * (vector n z j:ℚ))) h.rank
    (fun i => (Digit.int (l.vector i)).mul
      (Digit.total _ h.rank (fun j => (h.digit i j).mul (Digit.int (l.vector j)))))
  simpa using t

end ECDLP.Gauss.Quotient.Recursion
