import Review.formal.GaussNodeCharge

/-!
# Cost semantics for depth-first sibling traversal

At a node we can pessimistically retain all local scalar scratch. The
space charge for successive children is a maximum. The edge update
finishes before its child is entered. Counts, elapsed work and peaks
are logical observations that may be erased.
-/

namespace ECDLP.Gauss.Quotient.Recursion.Binary

variable {x y k a b d : ℕ}

open Matrix
open DLog.RationalGeometry (QMat QV QCols)
open scoped Matrix

variable {n m p N e f : ℕ} {u v : ℚ}

open DLog.RationalCenters (minor blockCenter blockSq)
variable {G : QMat n} {V : QV n} {z : List ℤ}

variable {r : ℕ} {c q E : ℚ} {i : ℤ}

variable {j l m₀ : ℕ} {t : List ℚ} {y : List ℤ}


structure Paid where
  report : Report
  spent : ℕ
  live : ℕ

def Paid.join (base : ℕ) (x y : Paid) : Paid :=
  ⟨x.report.absorb y.report, x.spent+y.spent, max x.live (base+y.live)⟩

def Paid.before (x : Paid) (price : ℕ) : Paid :=
  ⟨x.report,x.spent+price,max x.live price⟩

def paidScan (base : ℕ) (f : ℕ → List ℤ → Paid) : ℕ → Paid → Paid
  | 0,x => x
  | d+1,x => paidScan base f d (x.join base (f d x.report.best))

def seed (y : List ℤ) (b : ℕ) : Paid := ⟨⟨y,1,1⟩,b,b⟩

structure Covered (x : Paid) (z : Report) (n b unit margin : ℕ) : Prop where
  same : x.report = z
  small : Incumbent z.best n b
  work : x.spent + margin ≤ z.count*unit
  cells : x.live ≤ (z.peak+1)*unit

variable {x₁ x₂ : Paid} {z₁ z₂ : Report}

theorem Covered.seed (q : Incumbent y n b) (c : l+m₀ ≤ k) :
    Covered (Binary.seed y l) ⟨y,1,1⟩ n b k m₀ := by
  refine ⟨rfl,q,?_,?_⟩
  · simpa [Binary.seed] using c
  · change l ≤ (1+1)*k
    omega

theorem Covered.before (q : Covered x₁ z₁ n b k m₀) (l : j ≤ m₀) (p : m₀ ≤ k) :
    Covered (x₁.before j) z₁ n b k 0 := by
  refine ⟨q.same,q.small,(Nat.add_le_add_left l _).trans q.work,max_le q.cells ?_⟩
  exact (l.trans p).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem Covered.join (q : Covered x₁ z₁ n b k m₀) (v : Covered x₂ z₂ n b k 0) (u : l ≤ k) :
    Covered (x₁.join l x₂) (z₁.absorb z₂) n b k m₀ := by
  refine ⟨congrArg₂ Report.absorb q.same v.same,v.small,?_,?_⟩
  · change x₁.spent+x₂.spent+m₀ ≤ (z₁.count+z₂.count)*k
    rw [Nat.add_mul,Nat.add_right_comm x₁.spent]
    exact Nat.add_le_add q.work v.work
  · change max x₁.live (l+x₂.live) ≤ (max z₁.peak (z₂.peak+1)+1)*k
    apply max_le (q.cells.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (le_max_left _ _))))
    have t := Nat.add_le_add u v.cells
    rw [Nat.add_comm k,← Nat.succ_mul] at t
    exact t.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (le_max_right _ _)))

theorem scan_spec {f : ℕ → List ℤ → Paid} {g : ℕ → List ℤ → Report}
    (q : Covered x₁ z₁ n b k m₀) (u : l ≤ k)
    (p : ∀ j < d, ∀ y, Incumbent y n b → Covered (f j y) (g j y) n b k 0) :
    Covered (paidScan l f d x₁) (scan g d z₁) n b k m₀ := by
  induction d generalizing x₁ z₁ with
  | zero => exact q
  | succ d ih =>
    rw [paidScan,scan,q.same]
    exact ih (q.join (p _ (Nat.lt_succ_self _) _ q.small) u)
      (fun j h => p j (Nat.lt_succ_of_lt h))

end ECDLP.Gauss.Quotient.Recursion.Binary
