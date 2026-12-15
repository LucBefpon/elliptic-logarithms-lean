import Review.formal.GaussMixCharge

/-!
# Binary cost for completing a primitive column

The return value is the reference extension even for nonprimitive
inputs, zeros and the empty vector. All tested and returned columns
are stored between updates.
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


variable {z : Fin n → ℤ} {t : ℤ × ZMat n}

def extendStep (N k : ℕ) (z : Fin n → ℤ) (i : Fin n) (t : ℤ × ZMat n) (j : Fin n) :
    Charge (ℤ × ZMat n) :=
  if j = i ∨ z j = 0 then ⟨t,bookkeeping N k⟩ else
    let g := integrate k t.2 i j t.1 (z j)
    ⟨g.out,g.columns+bookkeeping N k⟩

def extendStepCap (N k : ℕ) := integrateCap N k+bookkeeping N k

theorem extend_step (r : n ≤ N) (h : ∀ j, |z j| ≤ ((2^k:ℕ):ℤ))
    (p : |t.1| ≤ ((2^k:ℕ):ℤ)) (m : ZLimit t.2 (2^k)) (i j : Fin n) :
    (extendStep N k z i t j).out = Completion.step z i t j ∧
    (extendStep N k z i t j).columns ≤ extendStepCap N k := by
  rw [extendStep,Completion.step]
  split
  · exact ⟨rfl,Nat.le_add_left _ _⟩
  · rename_i g
    obtain ⟨x,c⟩ := integrate_spec m r i j p (h j) (not_or.mp g).2
    exact ⟨x,Nat.add_le_add_right c _⟩

def extendPass (N k : ℕ) (z : Fin n → ℤ) (i : Fin n) :
    List (Fin n) → ℤ × ZMat n → Charge (ℤ × ZMat n)
  | [],t => ⟨t,0⟩
  | j::l,t =>
    let g := extendStep N k z i t j
    let y := extendPass N k z i l g.out
    ⟨y.out,y.columns+g.columns⟩

theorem extend_pass {A c : ℕ} (r : n ≤ N) (h : ∀ j, |z j| ≤ ((2^b:ℕ):ℤ))
    (p : |t.1| ≤ ((2^b:ℕ):ℤ)) (m : ZLimit t.2 A) (f : Fits A c)
    (i : Fin n) (l : List (Fin n)) (w : b ≤ k) (v : c+(1+b)*l.length ≤ k) :
    (extendPass N k z i l t).out = l.foldl (Completion.step z i) t ∧
    (extendPass N k z i l t).columns ≤ l.length*extendStepCap N k := by
  induction l generalizing t A c with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons j l ih =>
    rw [List.length_cons,Nat.mul_succ] at v
    have a : Fits (2^b) b := le_rfl
    have d := a.up w
    obtain ⟨y,u⟩ := extend_step r (fun i => d.int (h i)) (d.int p) ((f.up (by omega)).matrix m) i j
    obtain ⟨s,b₁⟩ := Completion.step_limit h (Nat.two_pow_pos b) i j p m
    obtain ⟨x,c⟩ := ih s b₁ ((Fits.two.mul a).mul f) (by omega)
    simp only [extendPass,y,List.foldl_cons,x,List.length_cons,true_and]
    rw [Nat.succ_mul l.length (extendStepCap N k)]
    exact Nat.add_le_add c u

def extendWidth (N b : ℕ) := max b ((1+b)*N)
def extendCap (N k : ℕ) := N*extendStepCap N k+bookkeeping N k

def extend (N k : ℕ) (z : Fin n → ℤ) : Charge (DLog.RationalLLL.Table n) :=
  if hn : 0 < n then
    let i : Fin n := ⟨0,hn⟩
    let y := extendPass N k z i (List.finRange n) (z i,1)
    ⟨DLog.RationalLLL.store (Completion.finish y.out i),y.columns+bookkeeping N k⟩
  else ⟨DLog.RationalLLL.store 1,bookkeeping N k⟩

theorem extend_spec (r : n ≤ N) (h : ∀ j, |z j| ≤ ((2^b:ℕ):ℤ)) (v : extendWidth N b ≤ k) :
    readTable (extend N k z).out = DLog.PrimitiveColumn.extend z ∧
    (extend N k z).columns ≤ extendCap N k := by
  rw [extend,Completion.extend_eq]
  split
  · rename_i hn
    let i : Fin n := ⟨0,hn⟩
    have e : 0+(1+b)*(List.finRange n).length ≤ k := by
      rw [zero_add,List.length_finRange]
      exact (Nat.mul_le_mul_left _ r).trans ((le_max_right _ _).trans v)
    obtain ⟨y,c⟩ := extend_pass (t:=(z i,1)) r h (h i) (ZLimit.one n) Fits.one i
      (List.finRange n) ((le_max_left _ _).trans v) e
    rw [List.length_finRange] at c
    exact ⟨(read_store _).trans (congrArg (fun t => Completion.finish t i) y),
      Nat.add_le_add_right (c.trans (Nat.mul_le_mul_right _ r)) _⟩
  · exact ⟨read_store _,Nat.le_add_left _ _⟩

end ECDLP.Gauss.Quotient.Recursion.Binary
