import Review.formal.GaussOuterPrice

/-!
# A single binary accounting proof for the entire frame construction

The reduction step is bound to a record once. Every matrix passed
through a recursive boundary is materialized. The two local phases
and one suspended frame are charged separately at each outer depth.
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


variable {S : State N}

structure Ticket (n : ℕ) where
  matrix : DLog.RationalLLL.Table (n+2)
  gram : QMat (n+2)
  child : State n
  bill : Ledger

def depart (N k : ℕ) (s : State (n+2)) : Ticket n :=
  let x := kernel N k (n+2) s.G
  let u := prepare N k s x.answer.matrix
  let y := enter N k s (readTable u.out)
  ⟨u.out,y.out.1,y.out.2,x.bill.seq (.localWork (u.columns+y.columns))⟩

structure Departure (s : State (n+2)) (x : Ticket n) (N P : ℕ) : Prop where
  matrix : readTable x.matrix = s.prepare
  gram : x.gram = (s.turn s.prepare).G
  child : x.child = nextState s
  grade : Grade x.bill N P (cost (n+2) s.G) 1 (n+3)

theorem depart_spec (h : Source S D A a e) {s : State (n+2)} (r : Reached S (n+2) s)
    (p : Schedule N a e k P) : Departure s (depart N k s) N P := by
  have b := h.entry r
  have y := kernel_on_outer r h.regular h.pos h.clears h.size h.den h.val p.kernel
  have f : (kernel N k (n+2) s.G).answer.matrix = SVP.basis s.G :=
    congrArg Step.matrix y.eq
  obtain ⟨x,t⟩ := prepare_spec b.pairing b.basis b.hkz b.gram.rank p.pre
  obtain ⟨z,c⟩ := enter_spec b.gram b.pairing b.prepare b.after p.enter
  have g := y.grade.seq (Grade.localWork ((Nat.add_le_add t c).trans p.left) N (n+2))
  simp only [depart,f,x,z]
  exact ⟨x,rfl,rfl,g⟩

structure FrameOutput (d : ℕ) where
  result : Block (rank d) d
  bill : Ledger

def paidBuild (N k : ℕ) : (d : ℕ) → State (rank d) → FrameOutput d
  | 0,_ => ⟨Block.save 0,.zero⟩
  | d+1,s =>
    let x := depart N k s
    let t := paidBuild N k d x.child
    let z := assemble N k x.gram (readTable x.matrix) (Block.get t.result)
    let g := (x.bill.seq t.bill).seq (.localWork z.columns)
    ⟨z.out,g.push (bookkeeping N k)⟩

set_option maxHeartbeats 1300000 in
theorem paid_build (h : Source S D A a e) {s : State (rank d)} (r : Reached S (rank d) s)
    (p : Schedule N a e k P) :
    Block.get (paidBuild N k d s).result = build d s ∧
    Grade (paidBuild N k d s).bill N P (nodes d s) (3*d) (N+d+1) := by
  induction d with
  | zero =>
    rw [paidBuild,build,nodes]
    exact ⟨Block.get_save _,Grade.zero _ _ _⟩
  | succ d ih =>
    change State (rank d+2) at s
    change Reached S (rank d+2) s at r
    have v := h.entry r
    have x := depart_spec h r p
    obtain ⟨t,g⟩ := ih r.step
    have rank₀ := v.gram.rank
    have r₀ : d+1 ≤ N := by rw [rank_eq] at rank₀; omega
    obtain ⟨z,c⟩ := assemble_spec v.after (h.child r) v.prepare r₀ p.exit
    have a₀ : rank d+3 ≤ N+d+1 := by omega
    have y := (x.grade.widen a₀).seq g
    have q := (y.seq (Grade.localWork (c.trans p.right) N (N+d))).reserve p.kernel.storage
    let m := depart N k s
    let l := paidBuild N k d m.child
    let A := assemble N k m.gram (readTable m.matrix) (Block.get l.result)
    change Block.get A.out = build (d+1) s ∧
      Grade (((m.bill.seq l.bill).seq (.localWork A.columns)).push (bookkeeping N k)) N P
        (cost (rank d+2) s.G + nodes d (nextState s)) (3*(d+1)) (N+(d+1)+1)
    rw [build_succ]
    dsimp only [A,l,m]
    simp only [x.matrix,x.gram,x.child,t,z]
    exact ⟨trivial,q.raise (by omega)⟩

end ECDLP.Gauss.Quotient.Recursion.Binary
