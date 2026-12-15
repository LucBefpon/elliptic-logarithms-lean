import Review.formal.GaussPotentialCharge

/-!
# Binary cost of the full rational LLL routine

Includes computing its budget by denominator clearing and recursively
forming the integral potential. The explicit bound uses the same fuel
as the reference implementation. The residual bookkeeping allowance
includes reading the leading bit and forming the loop counter.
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

open DLog.RationalLLL (potential fuel)

theorem scaled_window (h : Window G N a e) :
    Window ((DLog.RationalLLL.denominator G:ℚ) • G) N (e+a) 0 := by
  have hp : (0:ℚ) < DLog.RationalLLL.denominator G := by
    exact_mod_cast DLog.RationalLLL.denominator_pos G
  refine ⟨h.rank,positive_dilate h.valid _ hp,h.dilate,1,Nat.one_pos,by unfold Fits; decide,?_⟩
  intro i j
  rw [Nat.cast_one,one_mul]
  exact DLog.RationalLLL.denominator_integral G i j

def scaleTable (k d : ℕ) (G : QMat n) : Table n n :=
  tab fun i j =>
    let x := product k (d:ℚ) (G i j)
    ⟨value x,x.columns⟩

theorem scale_table_spec (h : Range G N a e) (q : Fits d e) (p : e+a ≤ k) :
    read (scaleTable k d G) = (d:ℚ) • G ∧
    columns (scaleTable k d G) ≤ N*(N*rationalCap k) := by
  have t : Sized (d:ℚ) k := by
    simpa only [Int.cast_natCast] using
      (Sized.of_int (q.int (z:=(d:ℤ)) (by simp))).up ((Nat.le_add_right _ _).trans p)
  have s := fun i j => product_bound t ((sized (h.digit i j)).up p)
  constructor
  · ext i j
    rw [scaleTable,tab_value]
    exact value_eq (s i j).1
  · exact tab_price _ h.rank h.rank (fun i j => (s i j).2)

def fuelWidth (N a e : ℕ) := max (e+a) (max (potentialWidth N (e+a) 0) (potentialBits N a e))
def fuelCap (N k : ℕ) := denCap N k+N*(N*rationalCap k)+potentialCap N k+bookkeeping N k

def fuelPay (N k : ℕ) (G : QMat n) : Charge ℕ :=
  let d := denominator k G
  let x := scaleTable k d.out G
  let t := computePotential k n (read x)
  ⟨3*(t.out.num.natAbs.log2+1)+3,d.columns+columns x+t.columns+bookkeeping N k⟩

theorem fuel_spec (h : Window G N a e) (p : fuelWidth N a e ≤ k) :
    (fuelPay N k G).out = fuel G ∧ (fuelPay N k G).columns ≤ fuelCap N k := by
  have q := (le_max_left _ _).trans p
  obtain ⟨d,c⟩ := denominator_spec h.range ((Nat.le_add_right _ _).trans q)
  obtain ⟨x,r⟩ := scale_table_spec h.range h.lcm q
  obtain ⟨y,t⟩ := potential_spec (scaled_window h)
    ((le_max_left _ _).trans ((le_max_right _ _).trans p))
  simp only [fuelPay,d,x,y,fuel,tabulate_eq,true_and]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add c r) t) _

def runWidth (N a e : ℕ) := max (fuelWidth N a e) (iterationWidth N a e)
def runCap (N a e k : ℕ) := passes N a e*iterationCap N k+fuelCap N k

def paidRun (N k : ℕ) (δ : ℚ) (G : QMat n) : Charge (DLog.RationalLLL.Table n) :=
  let f := fuelPay N k G
  let r := paidIter N k δ f.out G 1
  ⟨r.out,r.columns+f.columns⟩

theorem run_spec (h : Window G N a e) (v : Sized δ 2) (p : runWidth N a e ≤ k) :
    readTable (paidRun N k δ G).out = readTable (DLog.RationalLLL.run δ G) ∧
    (paidRun N k δ G).columns ≤ runCap N a e k := by
  obtain ⟨f,c⟩ := fuel_spec h ((le_max_left _ _).trans p)
  obtain ⟨q,t⟩ := iteration_spec h v ((le_max_right _ _).trans p) Pass.start (fuel G) (by simp)
  simp only [paidRun,f,DLog.RationalLLL.run,tabulate_eq,q,true_and]
  exact Nat.add_le_add (t.trans (Nat.mul_le_mul_right _ h.fuel)) c

end ECDLP.Gauss.Quotient.Recursion.Binary
