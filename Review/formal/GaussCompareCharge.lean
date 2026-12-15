import Review.formal.GaussCorrectionCharge

/-!
# Exact Lovász or planar comparison on the projected leading pair

The sign of the strict comparison matches the imported first-violation
routine. Equality therefore never forces an exchange.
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


variable {r : ℕ} {x y z t : ℚ}

theorem Sized.add (h : Sized u r) (g : Sized v r) : Sized (u+v) (expand r) :=
  (sized (h.digit.add g.digit)).up (by unfold expand; omega)

def testWidth (r : ℕ) := expand (expressionWidth r)

def test (k : ℕ) (x y t z δ : ℚ) : Charge Bool :=
  let a := product k z x
  let b := product k 2 y
  let c := plus k (value b) (value a)
  let d := product k z (value c)
  let h := plus k t (value d)
  let v := product k δ x
  let q := less k (value h) (value v)
  ⟨q.out,a.columns+b.columns+c.columns+d.columns+h.columns+v.columns+q.columns⟩

def testCap (k : ℕ) := 6*rationalCap k+lessCap k

theorem test_spec (hx : Sized x r) (hy : Sized y r) (ht : Sized t r) (hz : Sized z r)
    (hd : Sized δ r) (h2 : 2 ≤ r) (p : testWidth r ≤ k) :
    (test k x y t z δ).out = decide (t+z*(2*y+z*x) < δ*x) ∧
    (test k x y t z δ).columns ≤ testCap k := by
  have e := (expand_le _).trans p
  obtain ⟨w,u,q,_⟩ := expression_le e
  have two := (show Sized 2 2 by unfold Sized Fits; decide).up h2
  have f := (two.mul hy).add (hz.mul hx)
  have s := ((hz.up ((expand_le r).trans (expand_le _))).mul f)
  have g := (ht.up ((expand_le r).trans ((expand_le _).trans (expand_le _)))).add s
  obtain ⟨a₁,c₁⟩ := product_bound (hz.up w) (hx.up w)
  obtain ⟨a₂,c₂⟩ := product_bound (two.up w) (hy.up w)
  obtain ⟨a₃,c₃⟩ := plus_bound ((two.mul hy).up u) ((hz.mul hx).up u)
  obtain ⟨a₄,c₄⟩ := product_bound (hz.up w) (f.up q)
  obtain ⟨a₅,c₅⟩ := plus_bound (ht.up w) (s.up e)
  obtain ⟨a₆,c₆⟩ := product_bound (hd.up w) (hx.up w)
  obtain ⟨a₇,c₇⟩ := less_bound (g.up p) ((hd.mul hx).up u)
  simp only [test,value_eq a₁,value_eq a₂,value_eq a₃,value_eq a₄,value_eq a₅,value_eq a₆,a₇,true_and]
  unfold testCap
  omega

def violation (k : ℕ) (δ : ℚ) : {n : ℕ} → QMat (n+1) → Vector ℤ n →
    Option (DLog.RationalLLL.Pair n) → Charge (Option (DLog.RationalLLL.Pair (n+1)))
  | 0,_,_,_ => ⟨none,0⟩
  | _+1,G,c,next =>
    let t := test k (G 0 0) (G 0 1) (G 1 1) (c.get 0) δ
    ⟨if t.out then some (0,1) else next.map fun p => (p.1.succ,p.2.succ),t.columns⟩

def comparisonWidth (a e b : ℕ) := testWidth (max (e+a) (max b 2))

theorem violation_spec {G : QMat (n+1)} {c : Vector ℤ n} (h : Range G N a e)
    (v : ∀ j, |c.get j| ≤ ((2^b:ℕ):ℤ)) (g : Sized δ 2)
    (p : comparisonWidth a e b ≤ k) (l : Option (DLog.RationalLLL.Pair n)) :
    (violation k δ G c l).out = firstViolation δ G c l ∧
    (violation k δ G c l).columns ≤ testCap k := by
  cases n with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ n =>
    let r := max (e+a) (max b 2)
    have t := fun i j => (sized (h.digit i j)).up (show e+a ≤ r from le_max_left _ _)
    have u := (Sized.of_int (v 0)).up (show b ≤ r by unfold r; omega)
    have q : 2 ≤ r := by unfold r; omega
    obtain ⟨w,c⟩ := test_spec (t 0 0) (t 0 1) (t 1 1) u (g.up q) q p
    simp only [violation,firstViolation,w,decide_eq_true_eq,true_and]
    exact c

end ECDLP.Gauss.Quotient.Recursion.Binary
