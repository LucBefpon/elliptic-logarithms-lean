import Review.formal.GaussDecisionCharge

/-!
# A shared arithmetic word size and phase price for recursive reduction

The control matrices use the stronger base call bound whenever
available. A larger auxiliary bound handles the unshortened lifts and
the possible primitive-vector insertion before a fresh LLL.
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


def controlBits (N a e : ℕ) :=
  let w := workBits N a e
  max (baseBits N a e)
    (max (productBits N a e)
      (max (factorMatrixBits N a e) (max (runBits N w e) (sizeBits N w e))))

def kernelWidth (N a e : ℕ) :=
  let w := workBits N a e
  let z := controlBits N a e
  max (searchWidth N a e)
    (max (runWidth N w e)
      (max (sweepWidth N w e)
        (max (schurWidth a e)
          (max (pairWidth a e)
            (max (extendWidth N (baseBits N a e))
              (max (dotWidth N z 0 z 0) (turnWidth N a e z)))))))

structure Room (N a e k : ℕ) : Prop where
  enumeration : searchWidth N a e ≤ k
  reduction : runWidth N (workBits N a e) e ≤ k
  sweep : sweepWidth N (workBits N a e) e ≤ k
  projection : schurWidth a e ≤ k
  compare : pairWidth a e ≤ k
  completion : extendWidth N (baseBits N a e) ≤ k
  product : dotWidth N (controlBits N a e) 0 (controlBits N a e) 0 ≤ k
  turn : turnWidth N a e (controlBits N a e) ≤ k

theorem room (h : kernelWidth N a e ≤ k) : Room N a e k := by
  simp only [kernelWidth,max_le_iff] at h
  obtain ⟨x,y,z,l,t,v,u,w⟩ := h
  exact ⟨x,y,z,l,t,v,u,w⟩

theorem base_control (N a e : ℕ) : baseBits N a e ≤ controlBits N a e := le_max_left _ _
theorem product_control (N a e : ℕ) : productBits N a e ≤ controlBits N a e :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem factor_control (N a e : ℕ) : factorMatrixBits N a e ≤ controlBits N a e :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
theorem run_control (N a e : ℕ) : runBits N (workBits N a e) e ≤ controlBits N a e :=
  (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
theorem size_control (N a e : ℕ) : sizeBits N (workBits N a e) e ≤ controlBits N a e :=
  (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

def zCap (N k : ℕ) := matrixCap N k+bookkeeping N k
def turnCap (N k : ℕ) := matrixCap N k+matrixCap N k
def fullRun (N a e k : ℕ) := runCap N (workBits N a e) e k

def tailCap (N k : ℕ) :=
  turnCap N k+N*(N*schurCap k)+zCap N k+turnCap N k+sweepCap N k+zCap N k+bookkeeping N k

def testCap₀ (N k : ℕ) := turnCap N k+pairCap k+bookkeeping N k
def improveCap (N a e k : ℕ) := testCap₀ N k+(fullRun N a e k+zCap N k)
def insertionCap (N a e k : ℕ) :=
  extendCap N k+zCap N k+turnCap N k+fullRun N a e k+zCap N k
def finishCap (N a e k : ℕ) := turnCap N k+bookkeeping N k+insertionCap N a e k

def kernelPrice (N a e k : ℕ) :=
  max (bookkeeping N k)
    (max (searchUnit N k)
      (max (searchLive N k)
        (max (fullRun N a e k)
          (max (tailCap N k) (max (improveCap N a e k) (finishCap N a e k))))))

structure Prices (N a e k P : ℕ) : Prop where
  storage : bookkeeping N k ≤ P
  visit : searchUnit N k ≤ P
  live : searchLive N k ≤ P
  run : fullRun N a e k ≤ P
  tail : tailCap N k ≤ P
  improve : improveCap N a e k ≤ P
  finish : finishCap N a e k ≤ P

theorem prices (h : kernelPrice N a e k ≤ P) : Prices N a e k P := by
  simp only [kernelPrice,max_le_iff] at h
  obtain ⟨t,u,v,w,x,y,z⟩ := h
  exact ⟨t,u,v,w,x,y,z⟩

structure Budget (N a e k P : ℕ) : Prop extends Room N a e k, Prices N a e k P

theorem budgeted (h : kernelWidth N a e ≤ k) (v : kernelPrice N a e k ≤ P) :
    Budget N a e k P := ⟨room h,prices v⟩

theorem control_matrix (h : Window G N a e) (g : Window (change G T) N a e) :
    ZLimit T (2^(controlBits N a e)) := pad (h.matrix g.gram) (base_control N a e)

theorem control_size (h : Window G N (workBits N a e) e) :
    ZLimit (sizeReduce G) (2^(controlBits N a e)) :=
  pad (h.matrix h.sized.gram) (size_control N a e)

theorem control_run (h : Window G N (workBits N a e) e) (δ : ℚ) :
    ZLimit (readTable (DLog.RationalLLL.run δ G)) (2^(controlBits N a e)) :=
  pad (h.run δ) (run_control N a e)

theorem control_tail (h : Window G N a e) (g : Window (change G T) N a e) :
    ZLimit (onTail T) (2^(controlBits N a e)) := by
  have b : Fits (2^(baseBits N a e)) (baseBits N a e) := le_rfl
  exact (b.succ.up ((le_max_left _ _).trans (factor_control N a e))).matrix (h.matrix g.gram).onTail

theorem control_extend (h : Window G N a e) (p : 0 < n) :
    ZLimit (DLog.PrimitiveColumn.extend (search G)) (2^(controlBits N a e)) := by
  have b : Fits (2^(baseBits N a e)) (baseBits N a e) := le_rfl
  have g := Completion.extend_limit (h.shortest p) (Nat.two_pow_pos _)
  exact (((Fits.two.mul b).pow n).up ((Nat.mul_le_mul_left _ h.rank).trans
    ((le_max_right _ _).trans (factor_control N a e)))).matrix g

end ECDLP.Gauss.Quotient.Recursion.Binary
