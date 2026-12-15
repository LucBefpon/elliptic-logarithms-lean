import Review.formal.GaussOuterStep

/-!
# Uniform bounds for dispatch to every outer quotient stage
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


def outerA (N a e : ℕ) := capBits N (stateBits N e a)
def outerE (N a e : ℕ) := maxDenBits N (stateBits N e a) (denBits N e)
def hkzBits (N e : ℕ) := reducedBits N (creditBits N e)

def outerWidth (N a e : ℕ) :=
  let g := stateBits N e a
  let b := prepareBits N e a
  let c := denBits N e
  max (kernelWidth N (outerA N a e) (outerE N a e))
    (max (prepWidth N g (basisBits N e a) (hkzBits N e))
      (max (enterWidth N g c b) (returnWidth N g c (outputBits N e a) b)))

def outerPrice (N a e k : ℕ) :=
  max (kernelPrice N (outerA N a e) (outerE N a e) k)
    (max (prepCap N k+enterCap N k) (returnCap N k))

structure Schedule (N a e k P : ℕ) : Prop where
  kernel : Budget N (outerA N a e) (outerE N a e) k P
  pre : prepWidth N (stateBits N e a) (basisBits N e a) (hkzBits N e) ≤ k
  enter : enterWidth N (stateBits N e a) (denBits N e) (prepareBits N e a) ≤ k
  exit : returnWidth N (stateBits N e a) (denBits N e) (outputBits N e a) (prepareBits N e a) ≤ k
  left : prepCap N k+enterCap N k ≤ P
  right : returnCap N k ≤ P

theorem schedule (x : outerWidth N a e ≤ k) (y : outerPrice N a e k ≤ P) :
    Schedule N a e k P := by
  simp only [outerWidth,max_le_iff] at x
  simp only [outerPrice,max_le_iff] at y
  exact ⟨budgeted x.1 y.1,x.2.1,x.2.2.1,x.2.2.2,y.2.1,y.2.2⟩

structure Source (S : State N) (D A a e : ℕ) : Prop where
  regular : Regular S
  pos : 0 < D
  clears : Clears D S.G
  size : QLimit S.G A
  den : Fits D e
  val : Fits A a

structure Entry (s : State (n+2)) (N a e : ℕ) : Prop where
  gram : Range s.G N (stateBits N e a) (denBits N e)
  pairing : ZLimit s.J (2^(stateBits N e a))
  basis : ZLimit (SVP.basis s.G) (2^(basisBits N e a))
  hkz : ZLimit s.hkz.J (2^(hkzBits N e))
  prepare : ZLimit s.prepare (2^(prepareBits N e a))
  after : Range (s.turn s.prepare).G N (stateBits N e a) (denBits N e)

variable {S : State N}

theorem Source.entry (h : Source S D A a e) {s : State (n+2)} (r : Reached S (n+2) s) :
    Entry s N a e := by
  have l := (r.invariant h.regular h.pos h.clears).1
  have g := r.limit h.regular h.pos h.clears h.size
  have b := h.den.state h.val N
  obtain ⟨i,q,f,c,t⟩ := r.common h.regular h.pos h.clears
  have w := (h.den.den N).down f
  have z := r.prepared h.regular h.pos h.clears
  have y := (h.den.credit N).reduced N
  exact ⟨⟨l,g.1.mono b,i,q,w,c⟩,b.matrix g.2,
    (h.den.basis h.val N).matrix (r.basis h.regular h.pos h.clears h.size),
    y.matrix (r.hkz h.regular h.pos h.clears).2,
    (h.den.prepare h.val N).matrix (r.prepare h.regular h.pos h.clears h.size),
    ⟨l,z.mono ((Nat.le_add_left _ _).trans b),i,q,w,t _⟩⟩

theorem Source.child (h : Source S D A a e) {s : State (rank d+2)}
    (r : Reached S (rank d+2) s) :
    ZLimit (build d (nextState s)) (2^(outputBits N e a)) :=
  (h.den.output h.val N).matrix (r.step.build h.regular h.pos h.clears h.size)

theorem Grade.widen {x : Ledger} {v j : ℕ} (h : Grade x N P v j d) (r : d ≤ m) :
    Grade x N P v j m :=
  ⟨h.time,h.space.trans (Nat.mul_le_mul_right _ r)⟩

theorem Grade.reserve {x : Ledger} {v j z : ℕ} (h : Grade x N P v j d) (g : z ≤ P) :
    Grade (x.push z) N P v (j+1) (d+1) := by
  refine ⟨(Nat.add_le_add g h.time).trans ?_,(Nat.add_le_add g h.space).trans ?_⟩
  · rw [← Nat.add_assoc,Nat.succ_mul,Nat.add_comm P]
  · rw [Nat.succ_mul,Nat.add_comm]

end ECDLP.Gauss.Quotient.Recursion.Binary
