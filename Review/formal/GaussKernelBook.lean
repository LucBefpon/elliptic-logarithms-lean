import Review.formal.GaussKernelPrice

/-!
# Composing work and active storage across nested reductions

Separate arithmetic work from live storage. At a sequential boundary
local scratch is released. A reduction reserves one table frame while
its child runs, including in the optional repeated dispatch. All bare
scalar calls conservatively use their full work as local storage.
-/


namespace ECDLP.Gauss.Quotient.Recursion.Binary

variable {x y k a b d : ℕ}

open Matrix
open DLog.RationalGeometry (QMat QV QCols)
open scoped Matrix

variable {n m p N e f : ℕ} {u v : ℚ}

open DLog.RationalLLL (coefficients corrections corrections_apply readTable firstViolation
  sweep read_store sizeReduce)
open DLog.Realization (ZMat)
open DLog.FastMatrix (tabulate tabulate_eq)
variable {G : QMat n} {H : QMat m} {δ : ℚ} {T : ZMat n}

open DLog.GramMatrix (change onPrefix)
open DLog.Kannan (Step reduce save onTail project tailStep improve finish save_matrix)
open DLog.ReductionSpec (cost loopWork lastWork shorten)
open DLog.RationalLLL (lll gauss)
open DLog.GramShortest (first search vector)

variable {A B D E R P L c j l : ℕ}


structure Ledger where
  spent : ℕ
  live : ℕ

def Ledger.zero : Ledger := ⟨0,0⟩
def Ledger.localWork (x : ℕ) : Ledger := ⟨x,x⟩
def Ledger.search (x : Paid) : Ledger := ⟨x.spent,x.live⟩
def Ledger.seq (x y : Ledger) : Ledger := ⟨x.spent+y.spent,max x.live y.live⟩
def Ledger.push (x : Ledger) (t : ℕ) : Ledger := ⟨t+x.spent,t+x.live⟩

structure Grade (x : Ledger) (N P v j d : ℕ) : Prop where
  time : x.spent ≤ (v*maxJobs N+j)*P
  space : x.live ≤ d*P

namespace Grade

variable {x y : Ledger} {v w z : ℕ}

theorem zero (N P d : ℕ) : Grade Ledger.zero N P 0 0 d :=
  ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem localWork (g : c ≤ P) (N d : ℕ) : Grade (Ledger.localWork c) N P 0 1 (d+1) := by
  refine ⟨?_,g.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos d))⟩
  rwa [Nat.zero_mul,Nat.zero_add,Nat.one_mul]

theorem enumeration {G : QMat (n+1)} {r : Paid} (h : SearchBound G r N k)
    (p : Prices N a e k P) (d : ℕ) :
    Grade (Ledger.search r) N P (DLog.QuasiNodes.nodes G) 1 (d+1) := by
  refine ⟨h.unit.trans (Nat.mul_le_mul ?_ p.visit),
    (h.live.trans p.live).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos d))⟩
  rw [Nat.add_comm]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by unfold maxJobs; omega)) _

theorem seq (h : Grade x N P v j d) (g : Grade y N P w l d) :
    Grade (x.seq y) N P (v+w) (j+l) d := by
  refine ⟨(Nat.add_le_add h.time g.time).trans ?_,max_le h.space g.space⟩
  rw [← Nat.add_mul,Nat.add_mul v w]
  exact Nat.mul_le_mul_right _ (by omega)

theorem raise (h : Grade x N P v j d) (g : j ≤ l) :
    Grade x N P v l d :=
  ⟨h.time.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left g _)),h.space⟩

theorem push (h : Grade x N P v j d) (g : z ≤ P) (t : j+1 ≤ maxJobs N) :
    Grade (x.push z) N P (1+v) 0 (d+1) := by
  refine ⟨(Nat.add_le_add g h.time).trans ?_,(Nat.add_le_add g h.space).trans ?_⟩
  · rw [Nat.add_comm P,←Nat.succ_mul,Nat.add_mul 1 v,one_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [Nat.succ_mul,Nat.add_comm]

end Grade

structure Output (n : ℕ) where
  answer : Step n
  bill : Ledger

structure Refined (y : Output n) (x : Step n) (N P v j d : ℕ) : Prop where
  eq : y.answer = x
  grade : Grade y.bill N P v j d

def Handles (red : QMat n → Output n) (N B D P : ℕ) : Prop :=
  ∀ G, Call G N B D → Refined (red G) (reduce n G) N P (cost n G) 0 (n+1)

end ECDLP.Gauss.Quotient.Recursion.Binary
