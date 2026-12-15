import Review.formal.GaussCompareCharge

/-!
# A full LLL sweep in priced rational arithmetic

This includes all projected rows, exact correction words, the strict
adjacent test and materialization of the triangular integer table.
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


def levelWidth (N a e : ℕ) :=
  max (e+a) (max (schurWidth a e)
    (max (corrWidth N a e (sizeBits N a e)) (comparisonWidth a e (sizeBits N a e))))

def sweepWidth (N a e : ℕ) := levelWidth N a (blockDenBits N a e)

def levelCap (N k : ℕ) :=
  coeffCap N k+N*(N*schurCap k)+N*makeCap N k+testCap k+bookkeeping N k

def sweepCap (N k : ℕ) := N*levelCap N k

def sweepPay (N k : ℕ) (δ : ℚ) : (n : ℕ) → QMat n → Charge (DLog.RationalLLL.Pass n)
  | 0,_ => ⟨⟨DLog.RationalLLL.store 1,none⟩,0⟩
  | n+1,G =>
    let u := coeffs k G
    let x := tab (schurEntry k G)
    let r := sweepPay N k δ n (read x)
    let M := readTable r.out.cols
    let c := corrected k u.out M
    let v := violation k δ G c.out r.out.violation
    let out := DLog.RationalLLL.store (DLog.RationalLLL.extend c.out M)
    ⟨⟨out,v.out⟩,r.columns+(u.columns+columns x+c.columns+v.columns+bookkeeping N k)⟩

set_option maxHeartbeats 750000 in
theorem sweep_chain (h : Window H N a e) (r : Chain H n G) (v : Sized δ 2)
    (p : sweepWidth N a e ≤ k) :
    (sweepPay N k δ n G).out = sweep δ G ∧ (sweepPay N k δ n G).columns ≤ n*levelCap N k := by
  induction n with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ n ih =>
    have h₀ := r.window h
    have h₁ := r.step.window h
    have u := h₁.sweep_matrix δ
    obtain ⟨l,c⟩ := ih r.step
    have w := (le_max_right _ _).trans p
    have y := (le_max_right _ _).trans w
    obtain ⟨q₀,t₀⟩ := coeff_spec h₀.range ((le_max_left _ _).trans p)
    obtain ⟨q₁,t₁⟩ := schur_table h₀.range ((le_max_left _ _).trans w)
    obtain ⟨q₂,t₂⟩ := corrected_spec h₀.range u ((le_max_left _ _).trans y)
    obtain ⟨q₃,t₃⟩ := violation_spec h₀.range (h₀.rounded δ) v ((le_max_right _ _).trans y)
      (sweep δ (tabulate (DLog.RationalLLL.project G (coefficients G)))).violation
    rw [tabulate_eq,project_is] at l c q₂ t₂ q₃ t₃
    simp only [sweepPay,q₀,q₁,l,q₂,q₃]
    constructor
    · conv => rhs; rw [sweep,tabulate_eq,project_is]
    · rw [Nat.succ_mul n (levelCap N k)]
      exact Nat.add_le_add c (Nat.add_le_add_right (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add t₀ t₁) t₂) t₃) _)

theorem sweep_spec (h : Window G N a e) (v : Sized δ 2) (p : sweepWidth N a e ≤ k) :
    (sweepPay N k δ n G).out = sweep δ G ∧ (sweepPay N k δ n G).columns ≤ sweepCap N k := by
  obtain ⟨l,c⟩ := sweep_chain h Chain.start v p
  exact ⟨l,c.trans (Nat.mul_le_mul_right _ h.rank)⟩

theorem delta_lll : Sized (3/4) 2 := by
  rw [show (3/4:ℚ) = Rat.divInt 3 4 by rw [Rat.divInt_eq_div]; norm_num,
    Sized,Fits,Fits,Rat.num_divInt,Rat.den_divInt]
  decide
theorem delta_gauss : Sized 1 2 := Sized.one _

theorem size_pay (h : Window G N a e) (p : sweepWidth N a e ≤ k) :
    readTable (sweepPay N k (3/4) n G).out.cols = sizeReduce G ∧
    (sweepPay N k (3/4) n G).columns ≤ sweepCap N k := by
  obtain ⟨q,c⟩ := sweep_spec h delta_lll p
  rw [q,sizeReduce,tabulate_eq]
  exact ⟨rfl,c⟩

end ECDLP.Gauss.Quotient.Recursion.Binary
