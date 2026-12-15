import Review.formal.GaussIntermediate

/-!
# A compositional meter for the recursive reduction

A log records the exact sum of reduction calls and enumeration visits,
a separate charge for the invocation of a routine and its LLL fuel, and
the maximum number of simultaneous reduction and visit frames. The
higher-order field records *all* rational matrices sent to a routine,
without constructing a list of them. It is used only in propositions.

The charge is not a bit-operation count. A reduction call, search node
or sweep manipulates polynomially many integers of controlled lengths.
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

open DLog.ReductionSpec (loopWork lastWork cost pair)
open DLog.Kannan (finish)
variable {v w r s d j l : ℕ}


structure Log where
  count : ℕ
  charge : ℕ
  peak : ℕ
  accepts : Check → Prop

def Log.empty : Log := ⟨0,0,0,fun _ => True⟩

def Log.seq (x y : Log) : Log :=
  ⟨x.count+y.count,x.charge+y.charge,max x.peak y.peak,fun P => x.accepts P ∧ y.accepts P⟩

def Log.parent (G : QMat n) (x : Log) : Log :=
  ⟨1+x.count,1+x.charge,x.peak+1,fun P => P n G ∧ x.accepts P⟩

def Log.single (G : QMat n) : Log := ⟨0,1,0,fun P => P n G⟩

def Log.run (G : QMat n) : Log := ⟨0,fuel G+1,0,fun P => P n G⟩

def Log.enum (G : QMat n) (t : Report) : Log := ⟨t.count,1,t.peak,fun P => P n G⟩

def maxJobs (N : ℕ) := 2*(4*N+4)+6
def toll (N a e : ℕ) := passes N a e + 1
def limit (N a e : ℕ) : Check := fun _ H => Window H N a e

structure FitsLog (x : Log) (N a e v j d : ℕ) : Prop where
  accepts : x.accepts (limit N a e)
  count : x.count = v
  charge : x.charge ≤ (v * maxJobs N + j) * toll N a e
  peak : x.peak ≤ d

variable {x y : Log}

theorem FitsLog.empty (N a e d : ℕ) : FitsLog Log.empty N a e 0 0 d :=
  ⟨trivial,rfl,Nat.zero_le _,Nat.zero_le _⟩

theorem FitsLog.seq (h : FitsLog x N a e v j d) (g : FitsLog y N a e w l d) :
    FitsLog (x.seq y) N a e (v+w) (j+l) d := by
  refine ⟨⟨h.accepts,g.accepts⟩,congrArg₂ Nat.add h.count g.count,?_,max_le h.peak g.peak⟩
  apply (Nat.add_le_add h.charge g.charge).trans
  rw [← Nat.add_mul,Nat.add_mul v w]
  exact Nat.mul_le_mul_right _ (by omega)

theorem FitsLog.raise (h : FitsLog x N a e v j d) (p : j ≤ l) (g : d ≤ s) :
    FitsLog x N a e v l s :=
  ⟨h.accepts,h.count,h.charge.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left p _)),
    h.peak.trans g⟩

theorem FitsLog.parent (h : FitsLog x N a e v j d) (g : Window G N a e)
    (p : j+1 ≤ maxJobs N) : FitsLog (Log.parent G x) N a e (1+v) 0 (d+1) := by
  refine ⟨⟨g,h.accepts⟩,congrArg (1+·) h.count,?_,Nat.succ_le_succ h.peak⟩
  have q : 1 ≤ 1 * toll N a e := by rw [one_mul]; exact Nat.succ_pos _
  apply (Nat.add_le_add q h.charge).trans
  rw [← Nat.add_mul,Nat.add_mul 1 v,one_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem Window.single_log (h : Window G N a e) (d : ℕ) : FitsLog (Log.single G) N a e 0 1 d :=
  ⟨h,rfl,by change 1 ≤ _; rw [zero_mul,zero_add,one_mul]; exact Nat.succ_pos _,Nat.zero_le _⟩

theorem Window.run_log (h : Window G N a e) (d : ℕ) : FitsLog (Log.run G) N a e 0 1 d :=
  ⟨h,rfl,by rw [zero_mul,zero_add,one_mul]; exact Nat.succ_le_succ h.fuel,Nat.zero_le _⟩

theorem Window.enum_log {G : QMat (n+1)} (h : Window G N a e) (d : ℕ) (p : N+1 ≤ d) :
    FitsLog (Log.enum G (fullReport G)) N a e (DLog.QuasiNodes.nodes G) 1 d :=
  ⟨h,h.traversal.2.1,Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _),h.traversal.2.2.1.trans p⟩

/-- Both the input and the returned matrix are bounded for a fixed
argument and all its children. -/
structure Held (G : QMat n) (N B : ℕ) (x : Step n) : Prop where
  unit : IsUnit x.matrix
  gram : QLimit (change G x.matrix) (cap N B)

theorem Running.held {G : QMat (n+1)} {z : Step (n+1)} (h : Running G N B z) :
    Held G N B z := ⟨h.unit,h.gram⟩

theorem Held.changed {z : Step n} (g : Held G N B z) (h : Call G N B D) :
    Call (change G z.matrix) N B D := h.turn g.unit g.gram

def localBits (N a e : ℕ) := workBits N (capBits N a) (maxDenBits N a e)
def depth (N n : ℕ) := N+1+n

structure Execution (n : ℕ) where
  answer : Step n
  log : Log

structure Refines (u : Execution n) (x : Step n) (N a e v j d : ℕ) : Prop where
  eq : u.answer = x
  good : FitsLog u.log N (localBits N a e) (maxDenBits N a e) v j d

end ECDLP.Gauss.Quotient.Recursion
