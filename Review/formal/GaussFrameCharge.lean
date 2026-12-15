import Review.formal.GaussStartCharge

/-!
# Binary construction of the same primitive frame as cachedFrame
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

open ECDLP.Gauss.Quotient.Table (Block)
variable {t : State n}


open ECDLP.Gauss.Quotient.Ambient (Input start regular gramDen gramDen_pos clears ambientBits
  denominatorBits input_fits extract cachedFrame cachedFrame_eq frame)

variable {w : QV d} {M : QMat d}

def frameWidth (d b : ℕ) := max (basisWidth d b)
  (outerWidth (rank d) (ambientBits d b) (denominatorBits d b))

def framePrice (d b k : ℕ) :=
  outerPrice (rank d) (ambientBits d b) (denominatorBits d b) k

def frameTime (d b k : ℕ) :=
  startCap d k + (nodeCap d*maxJobs (rank d) + 3*d)*framePrice d b k

def frameSpace (d b k : ℕ) :=
  startCap d k + (rank d+d+1)*framePrice d b k

structure FrameExecution (d : ℕ) where
  frame : Frame (Fin d)
  bill : Ledger

def paidFrame (k : ℕ) (w : QV d) (M : QMat d) : FrameExecution d :=
  let t := paidStart k w M
  let x := paidBuild (rank d) k d t.out
  ⟨extract (Block.get x.result),x.bill.push t.columns⟩

theorem paid_frame (h : Input w M (2^b)) (hw : ∀ i, w i ≠ 0) (hm : Mᵀ=M) (p : frameWidth d b ≤ k) :
    (paidFrame k w M).frame = cachedFrame w M ∧
    (paidFrame k w M).bill.spent ≤ frameTime d b k ∧
    (paidFrame k w M).bill.live ≤ frameSpace d b k := by
  have s : Source (start w M) (gramDen w M) (2*d*(2^b)^4) (ambientBits d b) (denominatorBits d b) :=
    ⟨regular hw hm,gramDen_pos w M,clears w M,(h.bound hw).gram,h.den_fits hw,input_fits d b⟩
  obtain ⟨x,t⟩ := paid_start h hw ((le_max_left _ _).trans p)
  have r := schedule ((le_max_right _ _).trans p) le_rfl
  obtain ⟨y,g⟩ := paid_build s (d:=d) Reached.start r
  have n : nodes d (start w M) ≤ nodeCap d := (construction d s.regular).2
  simp only [paidFrame,x,y,cachedFrame_eq,frame,true_and]
  exact ⟨Nat.add_le_add t (g.time.trans (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ n) _))),Nat.add_le_add t g.space⟩

end ECDLP.Gauss.Quotient.Recursion.Binary
