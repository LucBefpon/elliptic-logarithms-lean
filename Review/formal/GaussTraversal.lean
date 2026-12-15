import Review.formal.GaussSearchNode

/-!
# A measured traversal refining the imported exhaustive search

The instrumented scan is tail recursive across siblings. It stores the
new incumbent, a count and a maximum. The original scan needs only the
incumbent. The exact count includes the current node and is the one in
the Kannan cost proof. The bound on peak counts active visit frames,
with siblings discharged before the next sibling is entered.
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

structure Report where
  best : List ℤ
  count : ℕ
  peak : ℕ

def Report.absorb (r child : Report) : Report :=
  ⟨child.best,r.count+child.count,max r.peak (child.peak+1)⟩

def scan (f : ℕ → List ℤ → Report) : ℕ → Report → Report
  | 0,r => r
  | n+1,r => scan f n (r.absorb (f n r.best))

def measured (G : QMat n) : List ℚ → ℚ → List ℤ → List ℤ → Report
  | [],_,z,b => ⟨consider G z b,1,1⟩
  | q::t,E,z,b =>
    scan (fun j => measured G t (residual G z q E j) (candidate G z q E j::z))
      (options G z q E).2 ⟨b,1,1⟩

structure Incumbent (z : List ℤ) (n b : ℕ) : Prop where
  length : z.length = n
  size : ListCap z b

structure Accounts (r : Report) (best : List ℤ) (count depth n b : ℕ) : Prop where
  result : r.best = best
  nodes : r.count = count
  depth_bound : r.peak ≤ depth
  size : Incumbent r.best n b


theorem scan_accounts {f : ℕ → List ℤ → Report} {lo : ℤ} {g : ℤ → List ℤ → List ℤ}
    {calls : ℤ → ℕ} (p : ℕ) (r : Report)
    (s : Incumbent r.best n b) (u : r.peak ≤ p+1)
    (h : ∀ j < d, ∀ y, Incumbent y n b →
      Accounts (f j y) (g (lo+j) y) (calls (lo+j)) p n b) :
    Accounts (scan f d r) (DLog.GramShortest.sweep lo g d r.best)
      (r.count + ∑ j ∈ Finset.range d, calls (lo+j)) (p+1) n b := by
  induction d generalizing r with
  | zero => exact ⟨rfl,by simp [scan],u,s⟩
  | succ d ih =>
    have y := h d (Nat.lt_succ_self _) _ s
    have q : (r.absorb (f d r.best)).peak ≤ p+1 :=
      max_le u (Nat.succ_le_succ y.depth_bound)
    have z := ih (r.absorb (f d r.best)) y.size q
      (fun j k => h j (Nat.lt_succ_of_lt k))
    rw [scan,DLog.GramShortest.sweep,Finset.sum_range_succ]
    have e : (r.absorb (f d r.best)).best = g (lo+d) r.best := y.result
    have k : (r.absorb (f d r.best)).count = r.count + calls (lo+d) := by
      rw [Report.absorb,y.nodes]
    rw [e,k] at z
    rw [Nat.add_right_comm r.count,Nat.add_assoc] at z
    exact z

def branch (G : QMat n) := rationalChoices (center G) (blockSq G) (radius G)

theorem Node.count_eq (r : Node G (q::t) E z) (h : Window G N a e) :
    nodeCount (branch G) (q::t).length z =
      1 + ∑ j ∈ Finset.range (options G z q E).2,
        nodeCount (branch G) t.length (candidate G z q E j :: z) := by
  have u : branch G z = rationalInterval (center G z) q E := by
    rw [branch,rationalChoices,(r.prefix h).state]
  rw [List.length_cons,nodeCount,u,bounds_range,Finset.sum_map]
  rfl

theorem Node.measured (r : Node G t E z) (h : Window G N a e) (y : List ℤ)
    (s : Incumbent y n (listBits N a e)) :
    Accounts (Recursion.measured G t E z y) (visit G (center G) t E z y)
      (nodeCount (branch G) t.length z) (t.length+1) n (listBits N a e) := by
  induction t generalizing E z y with
  | nil =>
    refine ⟨rfl,rfl,le_rfl,?_⟩
    change Incumbent (consider G z y) _ _
    rw [consider]
    split
    · exact ⟨by simpa using (r.prefix h).length,(r.uniform h).2.2⟩
    · exact s
  | cons q t ih =>
    rw [r.count_eq h]
    let f := fun j => Recursion.measured G t (residual G z q E j) (candidate G z q E j :: z)
    let g := fun i : ℤ => visit G (center G) t (E-q*((i:ℚ)-center G z)^2) (i::z)
    let calls := fun i : ℤ => nodeCount (branch G) t.length (i::z)
    exact scan_accounts (f:=f) (lo:=(options G z q E).1) (g:=g) (calls:=calls)
      (t.length+1) ⟨y,1,1⟩ s (by change 1 ≤ t.length+1+1; omega)
      (fun j l y s => ih (r.child j l) y s)

def fullReport (G : QMat n) := measured G (blockSq G) (radius G) [] (List.ofFn (first n))

theorem incumbent_seed (n b : ℕ) : Incumbent (List.ofFn (first n)) n b := by
  refine ⟨List.length_ofFn,?_⟩
  intro i m
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp m
  rw [first]
  split
  · rw [abs_one]
    exact_mod_cast Nat.two_pow_pos b
  · simp

theorem Window.traversal {G : QMat (n+1)} (h : Window G N a e) :
    DLog.GramShortest.vector (n+1) (fullReport G).best = search G ∧
    (fullReport G).count = DLog.QuasiNodes.nodes G ∧
    (fullReport G).peak ≤ N+1 ∧
    Incumbent (fullReport G).best (n+1) (listBits N a e) := by
  have v := Node.start.measured h _ (incumbent_seed _ _)
  exact ⟨congrArg (DLog.GramShortest.vector _) v.result,v.nodes,
    v.depth_bound.trans (Nat.succ_le_succ (h.range.squares.1.le.trans h.rank)),v.size⟩

end ECDLP.Gauss.Quotient.Recursion
