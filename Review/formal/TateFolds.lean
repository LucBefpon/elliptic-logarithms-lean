import Review.formal.TateSchedule

/-!
# Arithmetic bounds for loops and coefficient extraction
The running time charges a body evaluation at each index. The peak
reserves a counter and the running partial sum/product across the body.
-/
namespace ECDLP.Tate.Schedule.Scalar
set_option autoImplicit false
open Finset
variable {K A : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype A]
    {n m j : Nat} {f : A → K}

theorem loop_budget (h : Fintype.card A≤Fintype.card K) (a : ∀ i, Scalar K n (f i)) :
    1+∑ i, ((a i).code.time+2)≤radix K^(n+1) := by
  have p : 1≤radix K^n := Nat.pow_pos positive
  have e := sum_le_card_nsmul univ (fun i => (a i).code.time+2) (radix K^n*3)
    (fun i _ => by have := (a i).time; omega)
  rw [card_univ,smul_eq_mul] at e
  have u : 1+3*Fintype.card A≤radix K := by unfold radix; omega
  rw [pow_succ]
  calc
    _ ≤ radix K^n + Fintype.card A*(radix K^n*3) := Nat.add_le_add p e
    _ = radix K^n*(1+3*Fintype.card A) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ u

theorem loop_space (a : ∀ i, Scalar K n (f i)) :
    univ.sup (fun i => (a i).code.maxSpace)+4≤4*(n+1)+1 :=
  (Nat.add_le_add_right (Finset.sup_le (fun i _ => (a i).space)) _).trans (by omega)

def sum {f : Nat → K} (h : m≤Fintype.card K) (a : ∀ i, i<m → Scalar K n (f i)) :
    Scalar K (n+1) (∑ i ∈ range m, f i) where
  code := .loop false m fun i => (a i i.isLt).code
  correct := by simp only [Code.run,Bool.false_eq_true,ite_false,Scalar.correct,Fin.sum_univ_eq_sum_range]
  time := loop_budget (A:=Fin m) (by simpa using h) (fun i => a i i.isLt)
  space := loop_space (A:=Fin m) (fun i => a i i.isLt)

def prod {f : Nat → K} (h : m≤Fintype.card K) (a : ∀ i, i<m → Scalar K n (f i)) :
    Scalar K (n+1) (∏ i ∈ range m, f i) where
  code := .loop true m fun i => (a i i.isLt).code
  correct := by simp only [Code.run,ite_true,Scalar.correct,Fin.prod_univ_eq_prod_range]
  time := loop_budget (A:=Fin m) (by simpa using h) (fun i => a i i.isLt)
  space := loop_space (A:=Fin m) (fun i => a i i.isLt)

def scan {f : Kˣ → K} (a : ∀ x, Scalar K n (f x)) :
    Scalar K (n+1) (∑ x, f x) where
  code := .scan fun x => (a x).code
  correct := by simp only [Code.run,Scalar.correct]
  time := loop_budget (by rw [Fintype.card_units]; omega) a
  space := loop_space a

def extract {f : K → K} (a : ∀ x, Scalar K n (f x)) (j : Nat) :
    Scalar K (n+4) (Interpolation.recover j f) := by
  unfold Interpolation.recover
  exact (scan (fun x => ((((read (x:K)).pow (j:=Fintype.card K-1-j) (by omega)).mul
    (a x)).up (m:=n+2) (by omega)))).neg

def label {a : Nat → K} (h : m+1≤Fintype.card K)
    (c : ∀ i, Scalar K n (a i)) (x : K) :
    Scalar K (n+3) (Inversion.atLabel m a x) := by
  unfold Inversion.atLabel
  exact sum h (fun i hi => ((c i).mul ((read x).pow (j:=i) (by omega))).up (by omega))

def geometric {x : K} (h : m+1≤Fintype.card K) (a : Scalar K n x) :
    Scalar K (n+2) (Inversion.geometric m x) :=
  sum h (fun i hi => a.pow (j:=i) (by omega))

end ECDLP.Tate.Schedule.Scalar
