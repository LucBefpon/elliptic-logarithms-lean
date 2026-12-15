import Review.formal.GaussColumns

/-!
# A deterministic rational construction of the frame

Run exactly one rational HKZ algorithm at each rank 2d, 2d-2, ..., 2.
The following bound counts reduction calls and enumeration nodes as in
DLog.KannanCost. It excludes the bit cost of the other arithmetic and
the work per node. The state and returned matrices are evaluated on
integer or rational entries and do not require a real-number oracle.
-/
namespace ECDLP.Gauss.Quotient
open Matrix
open DLog.RationalGeometry (QMat QV QCols castMatrix castVec)
open DLog.GramMatrix (Valid change)
open DLog.Realization (ZMat)
open DLog.Kannan (onTail project)
open DLog.FastMatrix (tabulate tabulate_eq)
open scoped Matrix

variable {n : ℕ}

variable {d : ℕ}

def rank : ℕ → ℕ
  | 0 => 0
  | k+1 => rank k + 2

theorem rank_eq (k : ℕ) : rank k = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rank,ih,Nat.mul_succ]

@[noinline] private def saved (X : Columns n d) : Vector (Vector ℤ d) n :=
  Vector.ofFn (fun i => Vector.ofFn (X i))

@[macro_inline] def store (X : Columns n d) : Columns n d :=
  let W := saved X
  Matrix.of fun i j => (W.get i).get j

theorem store_eq (X : Columns n d) : store X = X := by
  ext i j
  simp [store,saved]

def nextState (s : State (n+2)) : State n := (s.turn s.prepare).child

theorem Regular.nextState {s : State (n+2)} (h : Regular s) : Regular (nextState s) :=
  h.prepare.1.child

/-- A single branch down the symplectic quotients. -/
def build : (d : ℕ) → State (rank d) → Columns (rank d) d
  | 0, _ => 0
  | d+1, s =>
    let U := s.prepare
    let t := s.turn U
    let X := build d t.child
    store (U * store (complete t.G X))

/-- The node count uses precisely the states passed by build. -/
def nodes : (d : ℕ) → State (rank d) → ℕ
  | 0, _ => 0
  | d+1, s =>
    DLog.ReductionSpec.cost (rank d+2) s.G + nodes d (nextState s)

theorem build_succ (s : State (rank d+2)) :
    build (d+1) s = s.prepare * complete (s.turn s.prepare).G (build d (nextState s)) := by
  change store (s.prepare * store (complete (s.turn s.prepare).G (build d (nextState s)))) = _
  rw [store_eq,store_eq]

theorem correct (d : ℕ) {s : State (rank d)} (h : Regular s) :
    Output s (build d s) := by
  induction d with
  | zero =>
    refine ⟨?_,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    exact fun y => ⟨0,Subsingleton.elim ..⟩
  | succ d ih =>
    change State (rank d + 2) at s
    rw [build_succ]
    apply Output.unturn h.prepare_unit
    obtain ⟨hp,small⟩ := h.prepare
    apply hp.complete _ (ih h.nextState)
    apply small.trans
    rw [rank_eq]
    push_cast
    linarith

theorem nodes_cap (d : ℕ) {s : State (rank d)} (h : Regular s) {N : ℕ} (hN : 2*d ≤ N) :
    nodes d s ≤ d * (32*(N+1))^N := by
  induction d with
  | zero => simp [nodes]
  | succ d ih =>
    change State (rank d+2) at s
    have dim : rank d + 2 ≤ N := by rw [rank_eq]; omega
    change DLog.ReductionSpec.cost (rank d+2) s.G + nodes d (nextState s) ≤ _
    rw [Nat.succ_mul, Nat.add_comm (DLog.ReductionSpec.cost _ _)]
    exact Nat.add_le_add (ih h.nextState (by omega)) (SVP.count_le h.valid dim)

theorem construction (d : ℕ) {s : State (rank d)} (h : Regular s) :
    Output s (build d s) ∧ nodes d s ≤ d * (32*(2*d+1))^(2*d) :=
  ⟨correct d h,nodes_cap d h le_rfl⟩

end ECDLP.Gauss.Quotient

