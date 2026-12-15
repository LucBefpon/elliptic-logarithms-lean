import Review.formal.GaussPaidScan

/-!
# A binary implementation of every depth-first shortest-vector visit

The amount spent on an edge is charged to its child. Each subtree keeps
one edge allowance free at its root. A retained local workspace includes
the matrix, weights, partial list, incumbent, interval and loop counters
with room for copying and address scans. The charged report values are
proof instrumentation, not inputs to any algorithmic decision.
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


def bookkeeping (N k : ℕ) := 16*(N+2)^3*frameCap (N+k+2)
def edgeCap (N k : ℕ) := amountCap k + bookkeeping N k
def visitCap (N k : ℕ) :=
  max (leafCap N k) (centerCap N k + intervalCap k) + bookkeeping N k + edgeCap N k

def paidVisit (N k : ℕ) (G : QMat n) :
    List ℚ → ℚ → List ℤ → List ℤ → Paid
  | [],_,z,y =>
    let b := leaf N k G z y
    seed b.out (b.columns+bookkeeping N k)
  | q::t,E,z,y =>
    let v := optionCharge N k G z q E
    let b := v.2.2+bookkeeping N k
    let f := fun j : ℕ => fun best =>
      let i := v.2.1.1+j
      let a := amount k q E v.1 i
      let next := paidVisit N k G t a.out (i::z) best
      next.before (a.columns+bookkeeping N k)
    paidScan b f v.2.1.2 (seed y b)

theorem leaf_incumbent (x : Node G [] E z) (h : Window G N a e)
    (u : Incumbent y n (listBits N a e)) :
    Incumbent (DLog.GramShortest.consider G z y) n (listBits N a e) := by
  rw [DLog.GramShortest.consider]
  split
  · exact ⟨by simpa using (x.prefix h).length,(x.uniform h).2.2⟩
  · exact u

set_option maxHeartbeats 900000 in
theorem visit_spec (x : Node G t E z) (h : Window G N a e)
    (u : Incumbent y n (listBits N a e)) (p : pathWidth N a e ≤ k) :
    Covered (paidVisit N k G t E z y) (measured G t E z y)
      n (listBits N a e) (visitCap N k) (edgeCap N k) := by
  induction t generalizing E z y with
  | nil =>
    have w : leafWidth N a e (listBits N a e) ≤ k :=
      (le_max_right _ _).trans ((le_max_right _ _).trans p)
    obtain ⟨e,v⟩ := leaf_spec h.range (x.uniform h).2.2 u.size w
    rw [paidVisit,measured]
    simp only [e]
    exact Covered.seed (leaf_incumbent x h u)
      (Nat.add_le_add_right (Nat.add_le_add_right (v.trans (le_max_left _ _)) _) _)
  | cons q t ih =>
    obtain ⟨v,m,w⟩ := options_spec x h p
    have j : (optionCharge N k G z q E).2.2 + bookkeeping N k + edgeCap N k ≤ visitCap N k :=
      Nat.add_le_add_right (Nat.add_le_add_right (w.trans (le_max_right _ _)) _) _
    rw [paidVisit,measured]
    simp only [v,m]
    apply scan_spec (Covered.seed u j) ((Nat.le_add_right _ _).trans j)
    intro i l b g
    have t := residual_spec x h p l
    have d : (amount k q E (center G z) ((options G z q E).1+i)).out = residual G z q E i := t.1
    rw [d]
    exact (ih (x.child i l) g).before (Nat.add_le_add_right t.2 _) (Nat.le_add_left _ _)

end ECDLP.Gauss.Quotient.Recursion.Binary
