import Review.formal.GaussColumnProduct

/-!
# Exact cost of the integer lift of each projected vector

The minimizer is the negative scalar product divided by the first
diagonal coefficient. Integer Euclidean division computes its floor,
including for a negative minimizer.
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


def offsetBase (N a e b : ℕ) := max (dotWidth N a e b 0) (e+a)
def offsetWidth (N a e b : ℕ) := expand (offsetBase N a e b)
def offsetCap (N k : ℕ) := dotCap N k+(rationalCap k+frameCap k)+(scanCap k+frameCap k)+frameCap k

def shift (k : ℕ) (G : QMat (n+2)) (x : Fin n → ℤ) : Charge ℤ :=
  let t := inner k (row G) (head 0 (ratVec x)) (List.finRange (n+1))
  let q := quotient k (-t.out) (G 0 0)
  let w := value q
  let r := ediv k w.num w.den
  ⟨r.out,t.columns+q.columns+r.columns+frameCap k⟩

section
variable {G : QMat (n+2)} {x : Fin n → ℤ} {X : Columns n d}

theorem cross_bound (h : Range G N a e) (g : ∀ i, |x i| ≤ ((2^b:ℕ):ℤ))
    (p : offsetBase N a e b ≤ k) :
    let z := inner k (row G) (head 0 (ratVec x)) (List.finRange (n+1))
    z.out = (row G) ⬝ᵥ (head 0 (ratVec x)) ∧ z.columns ≤ dotCap N k ∧
    Sized ((row G) ⬝ᵥ (head 0 (ratVec x))) (offsetBase N a e b) := by
  have r := Nat.le_of_succ_le h.rank
  have q : ∀ i, Digit (row G i) a e := fun _ => h.digit _ _
  have w : ∀ i, Digit (head 0 (ratVec x) i) b 0 := by
    intro i
    cases i using Fin.cases with
    | zero => exact Digit.zero _ _
    | succ i => exact Digit.int (g i)
  obtain ⟨z,c⟩ := filled q w r ((le_max_left _ _).trans p)
  refine ⟨z,c,?_⟩
  have l := Digit.total _ r (fun i => (q i).mul (w i))
  exact (sized l).up ((Nat.add_le_add_right (dot_dom N (N:=N) le_rfl) _).trans (le_max_left _ _))

theorem shift_spec (h : Range G N a e) (g : ∀ i, |x i| ≤ ((2^b:ℕ):ℤ))
    (p : offsetWidth N a e b ≤ k) :
    (shift k G x).out = offset G x ∧ (shift k G x).columns ≤ offsetCap N k ∧
    |offset G x| ≤ ((2^(offsetWidth N a e b):ℕ):ℤ) := by
  have r := (expand_le _).trans p
  obtain ⟨t,c,j⟩ := cross_bound h g r
  have y := (sized (h.digit 0 0)).up (le_max_right (dotWidth N a e b 0) (e+a))
  obtain ⟨q,l⟩ := quotient_bound (j.neg.up r) (y.up r)
  have m := j.neg.div y
  have w := m.up p
  obtain ⟨d,z⟩ := ediv_bound w.1 w.2 (Rat.den_pos _)
  simp only [shift,offset,minimizer,t,value_eq q,d,Rat.floor_def',true_and]
  refine ⟨Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add c l) z) _,?_⟩
  rw [← Int.natCast_natAbs,Int.ofNat_le]
  exact (Int.natAbs_ediv_le_natAbs _ _).trans m.1

def offsets (N k : ℕ) (G : QMat (n+2)) (X : Columns n d) : Charge (Block (n+2) (d+1)) :=
  let y := Vector.ofFn fun j => shift k G (X.col j)
  let v := fun j => head (y.get j).out (head 0 (X.col j))
  let z := (Matrix.of (head (Pi.single 0 (1:ℤ)) v))ᵀ
  ⟨Block.save z,(∑ j, (y.get j).columns)+bookkeeping N k⟩

def offsetsCap (N k : ℕ) := N*offsetCap N k+bookkeeping N k

theorem offsets_spec (h : Range G N a e) (g : ZLimit X (2^b)) (r : d ≤ N)
    (p : offsetWidth N a e b ≤ k) :
    Block.get (offsets N k G X).out = complete G X ∧
    (offsets N k G X).columns ≤ offsetsCap N k := by
  have t := fun j => shift_spec h (x:=X.col j) (fun i => g i j) p
  simp only [offsets,Block.get_save,DLog.FastMatrix.get_ofFn,fun j => (t j).1]
  exact ⟨rfl,Nat.add_le_add_right (sum_le r (fun j => (t j).2.1)) _⟩

def liftBits (N a e b : ℕ) := max b (offsetWidth N a e b)

theorem lifted_limit (h : Range G N a e) (g : ZLimit X (2^b)) :
    ZLimit (complete G X) (2^(liftBits N a e b)) := by
  have r : Fits (2^b) (liftBits N a e b) :=
    (show Fits (2^b) b from le_rfl).up (le_max_left _ _)
  have p : Fits (2^(offsetWidth N a e b)) (liftBits N a e b) :=
    (show Fits (2^(offsetWidth N a e b)) _ from le_rfl).up (le_max_right _ _)
  intro i j
  cases j using Fin.cases with
  | zero =>
    change |(Pi.single 0 (1:ℤ) : Fin (n+2) → ℤ) i| ≤ _
    rw [Pi.single_apply]
    split
    · rw [abs_one]
      exact_mod_cast Nat.two_pow_pos (liftBits N a e b)
    · simp
  | succ j =>
    cases i using Fin.cases with
    | zero =>
      exact p.int (shift_spec h (x:=X.col j) (fun i => g i j) le_rfl).2.2
    | succ i =>
      cases i using Fin.cases with
      | zero => exact (abs_zero (α:=ℤ)).le.trans (Int.natCast_nonneg _)
      | succ i => exact r.int (g i j)

end

end ECDLP.Gauss.Quotient.Recursion.Binary
