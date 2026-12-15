import Review.formal.GaussProbeCharge

/-!
# Binary computation of the selector's initial determinant budget

Accumulate d! B^d in d rounds of two multiplications and take the
leading binary index. No arithmetic with a factorial-size input
is treated as a constant-time operation.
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

variable {F : Frame (Fin d)} {l r : List (Move (Fin d))} {S : ℕ} {u₀ : ℕ}

open DLog.FastMatrix (integerDet integerDet_eq)


def budgetWidth (d b : ℕ) := max b (detBits d b+d)

def detBudget (k B : ℕ) : ℕ → Charge ℕ
  | 0 => ⟨1,0⟩
  | d+1 =>
    let y := detBudget k B d
    let x := times (k+1) y.out (d+1)
    let z := times (k+1) x.out B
    ⟨z.out,y.columns+(x.columns+z.columns)⟩

theorem det_budget (h : Fits B b) (p : budgetWidth N b ≤ k) (r : d ≤ N) :
    (detBudget k B d).out = Frame.maxDet d B ∧
    (detBudget k B d).columns ≤ d*(scanCap k+scanCap k) := by
  induction d with
  | zero =>
    simp [detBudget,Frame.maxDet]
  | succ d ih =>
    obtain ⟨u,t⟩ := ih (Nat.le_of_succ_le r)
    have e := (le_max_right _ _).trans p
    have i := Nat.le_of_succ_le r
    have a : detBits d b ≤ detBits N b := Nat.add_le_add (Nat.mul_le_mul i i) (Nat.mul_le_mul_left _ i)
    have v := (h.det d).up a
    have g := (Fits.self (d+1)).up r
    obtain ⟨x,c⟩ := times_bound (v.up ((Nat.le_add_right _ _).trans e))
      (g.up ((Nat.le_add_left _ _).trans e))
    obtain ⟨y,z⟩ := times_bound ((v.mul g).up e) (h.up ((le_max_left _ _).trans p))
    simp only [detBudget,u,x,y]
    rw [Nat.succ_mul d (scanCap k+scanCap k)]
    refine ⟨?_,Nat.add_le_add t (Nat.add_le_add c z)⟩
    rw [Frame.maxDet,Frame.maxDet,Nat.factorial_succ,pow_succ]
    ring

def computeFuel (k d B : ℕ) : Charge ℕ :=
  let x := detBudget k B d
  ⟨x.out.log2+1,x.columns+frameCap k⟩

def computeCap (d k : ℕ) := d*(scanCap k+scanCap k)+frameCap k

theorem compute_fuel (h : Fits B b) (p : budgetWidth d b ≤ k) :
    (computeFuel k d B).out = Frame.fuel d B ∧ (computeFuel k d B).columns ≤ computeCap d k := by
  obtain ⟨x,c⟩ := det_budget h p le_rfl
  exact ⟨congrArg (fun n => n.log2+1) x,Nat.add_le_add_right c _⟩

end ECDLP.Gauss.Quotient.Recursion.Binary
