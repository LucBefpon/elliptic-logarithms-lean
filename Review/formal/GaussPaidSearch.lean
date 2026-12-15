import Review.formal.GaussPaidVisit

/-!
# Full binary-column search, returning the same coefficient vector

The nonempty rank covers every call from Kannan. This combines exact
preprocessing of the weights with the paid depth-first search, even
when every vector ties or a coordinate interval is empty.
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


open DLog.GramShortest (vector first search normSq_first)

def paidSearch (N k : ℕ) (G : QMat (n+1)) : Paid :=
  let sq := weights k (n+1) G
  let r := paidVisit N k G sq.out (G 0 0) [] (List.ofFn (first (n+1)))
  ⟨r.report,sq.columns+r.spent,sq.columns+r.live⟩

def searchLive (N k : ℕ) := weightCap N k + (N+2)*visitCap N k
def searchUnit (N k : ℕ) := weightCap N k + visitCap N k

structure SearchBound (G : QMat (n+1)) (x : Paid) (N k : ℕ) : Prop where
  result : vector (n+1) x.report.best = search G
  count : x.report.count = DLog.QuasiNodes.nodes G
  frames : x.report.peak ≤ N+1
  spent : x.spent ≤ weightCap N k + DLog.QuasiNodes.nodes G * visitCap N k
  live : x.live ≤ searchLive N k

set_option maxHeartbeats 700000 in
theorem paid_search {G : QMat (n+1)} (h : Window G N a e) (p : searchWidth N a e ≤ k) :
    SearchBound G (paidSearch N k G) N k := by
  obtain ⟨e₀,z⟩ := weights_spec h.range ((le_max_left _ _).trans p)
  have q : (weights k (n+1) G).columns ≤ weightCap N k :=
    z.trans (Nat.mul_le_mul_right _ h.rank)
  have g := visit_spec Node.start h (incumbent_seed _ _) ((le_max_right _ _).trans p)
  let r := paidVisit N k G (blockSq G) (radius G) [] (List.ofFn (first (n+1)))
  have e : r.report = fullReport G := g.same
  have w : r.spent ≤ (fullReport G).count*visitCap N k :=
    (Nat.le_add_right _ _).trans g.work
  have s : r.live ≤ ((fullReport G).peak+1)*visitCap N k := g.cells
  obtain ⟨v,t,u,_⟩ := h.traversal
  rw [t] at w
  rw [paidSearch]
  have b : G 0 0 = radius G := (normSq_first G).symm
  simp only [e₀,b]
  refine ⟨?_,?_,?_,Nat.add_le_add q w,Nat.add_le_add q ?_⟩
  · exact (congrArg (fun a : Report => vector (n+1) a.best) e).trans v
  · exact (congrArg Report.count e).trans t
  · exact (congrArg Report.peak e).le.trans u
  · exact s.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ u))

theorem SearchBound.unit {G : QMat (n+1)} {x : Paid} (h : SearchBound G x N k) :
    x.spent ≤ (1+DLog.QuasiNodes.nodes G)*searchUnit N k := by
  apply h.spent.trans
  rw [searchUnit,Nat.add_mul,one_mul]
  exact Nat.add_le_add (Nat.le_add_right _ _) (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

end ECDLP.Gauss.Quotient.Recursion.Binary
