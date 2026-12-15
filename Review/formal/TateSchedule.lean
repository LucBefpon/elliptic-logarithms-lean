import Review.formal.TateStreamCoeff

/-!
# Sequential arithmetic schedules

Programs are instruction trees with indexed bodies for bounded folds.
The run, time, and high-water workspace describe depth-first evaluation.
The body of a fold is invoked at the current index only, and its working
storage is reused at the next index. The input stream, control code and
the field/label enumeration are read-only. A leaf is a scalar read.
The counters price field-word instructions, not bit operations.
-/
namespace ECDLP.Tate.Schedule
set_option autoImplicit false
open Finset

inductive Unary where
  | neg | inv | pow (exponent : Nat)

inductive Binary where
  | add | sub | mul

inductive Code (K : Type) [Field K] where
  | read (x : K)
  | unary (op : Unary) (a : Code K)
  | binary (op : Binary) (a b : Code K)
  | loop (product : Bool) (len : Nat) (body : Fin len → Code K)
  | scan (body : Kˣ → Code K)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def Unary.eval : Unary → K → K
  | .neg, x => -x
  | .inv, x => x⁻¹
  | .pow j, x => x^j

def Unary.cost (q : Nat) : Unary → Nat
  | .neg => 1
  | .inv => q+1
  | .pow j => j+1

def Binary.eval : Binary → K → K → K
  | .add, x, y => x+y
  | .sub, x, y => x-y
  | .mul, x, y => x*y

namespace Code
def run : Code K → K
  | .read x => x
  | .unary op a => op.eval a.run
  | .binary op a b => op.eval a.run b.run
  | .loop prod _ f => if prod then ∏ i, (f i).run else ∑ i, (f i).run
  | .scan f => ∑ x, (f x).run

def time : Code K → Nat
  | .read _ => 1
  | .unary op a => a.time+op.cost (Fintype.card K)
  | .binary _ a b => a.time+b.time+2
  | .loop _ _ f => 1+∑ i, ((f i).time+2)
  | .scan f => 1+∑ x, ((f x).time+2)

def maxSpace : Code K → Nat
  | .read _ => 1
  | .unary _ a => a.maxSpace+3
  | .binary _ a b => max a.maxSpace b.maxSpace+3
  | .loop _ _ f => univ.sup (fun i => (f i).maxSpace)+4
  | .scan f => univ.sup (fun x => (f x).maxSpace)+4
end Code

/-- An upper bound for the branching factor including control overhead. -/
def radix (K : Type) [Fintype K] := 8*(Fintype.card K+2)

/-- The target value occurs only in the correctness proof. -/
structure Scalar (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : Nat) (x : K) where
  code : Code K
  correct : code.run=x
  time : code.time≤radix K^n
  space : code.maxSpace≤4*n+1

namespace Scalar
variable {n m j : Nat} {x y : K}

omit [Field K] [DecidableEq K] in
theorem positive : 0<radix K := by unfold radix; omega

def cast (h : x=y) (a : Scalar K n x) : Scalar K n y :=
  { a with correct := a.correct.trans h }

def up (a : Scalar K n x) (h : n≤m) : Scalar K m x :=
  { a with
    time := a.time.trans (Nat.pow_le_pow_right positive h)
    space := a.space.trans (by omega) }

def read (x : K) : Scalar K 0 x := ⟨.read x,rfl,by simp [Code.time],by simp [Code.maxSpace]⟩

omit [Field K] [DecidableEq K] in
theorem binary_budget (t u : Nat) (ht : t≤radix K^n) (hu : u≤radix K^n) :
    t+u+2≤radix K^(n+1) := by
  have p : 1≤radix K^n := Nat.pow_pos positive
  have w : 4≤radix K := by unfold radix; omega
  rw [pow_succ]
  exact (show t+u+2≤radix K^n*4 by omega).trans (Nat.mul_le_mul_left _ w)

omit [Field K] [DecidableEq K] in
theorem unary_budget (t u : Nat) (ht : t≤radix K^n) (hu : u≤Fintype.card K+1) :
    t+u≤radix K^(n+1) := by
  have p : 1≤radix K^n := Nat.pow_pos positive
  have v : 2*u≤radix K := by unfold radix; omega
  have w : 2≤radix K := by unfold radix; omega
  have h := Nat.mul_le_mul_left (radix K^n) w
  have r := Nat.le_mul_of_pos_left (radix K) p
  rw [pow_succ]
  omega

def binary (op : Binary) (a : Scalar K n x) (b : Scalar K m y) :
    Scalar K (max n m+1) (op.eval x y) where
  code := .binary op a.code b.code
  correct := by rw [Code.run,a.correct,b.correct]
  time := binary_budget _ _ (a.up (le_max_left n m)).time (b.up (le_max_right n m)).time
  space := by rw [Code.maxSpace]; have := a.space; have := b.space; omega

def unary (op : Unary) (a : Scalar K n x) (h : op.cost (Fintype.card K)≤Fintype.card K+1) :
    Scalar K (n+1) (op.eval x) where
  code := .unary op a.code
  correct := by rw [Code.run,a.correct]
  time := unary_budget _ _ a.time h
  space := by rw [Code.maxSpace]; have := a.space; omega

def add (a : Scalar K n x) (b : Scalar K m y) : Scalar K (max n m+1) (x+y) := binary .add a b

def sub (a : Scalar K n x) (b : Scalar K m y) : Scalar K (max n m+1) (x-y) := binary .sub a b

def mul (a : Scalar K n x) (b : Scalar K m y) : Scalar K (max n m+1) (x*y) := binary .mul a b

def neg (a : Scalar K n x) : Scalar K (n+1) (-x) :=
  unary .neg a (by simp [Unary.cost])

def inv (a : Scalar K n x) : Scalar K (n+1) x⁻¹ := unary .inv a le_rfl

def pow (a : Scalar K n x) (h : j≤Fintype.card K) : Scalar K (n+1) (x^j) :=
  unary (.pow j) a (Nat.succ_le_succ h)

end Scalar
end ECDLP.Tate.Schedule
