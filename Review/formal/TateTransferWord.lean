import Review.formal.TateAccess

/-!
# Two resource grades and the cost of read-only scalar oracles
A narrow grade is for a binary operation. A wide grade also permits a
whole field-label scan or a range of at most q indices. Only the number
of narrow grades will depend on the lattice rank. Input costs may later
be replaced by a uniform bound for an external scalar reader.
-/
namespace ECDLP.Tate.Schedule
set_option autoImplicit false
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

namespace Code

def elapsed (cost : Nat) : Code K → Nat
  | .read _ => cost
  | .unary op a => elapsed cost a+op.cost (Fintype.card K)
  | .binary _ a b => elapsed cost a+elapsed cost b+2
  | .loop _ _ f => 1+∑ i, (elapsed cost (f i)+2)
  | .scan f => 1+∑ x, (elapsed cost (f x)+2)

def peak (words : Nat) : Code K → Nat
  | .read _ => words
  | .unary _ a => peak words a+3
  | .binary _ a b => max (peak words a) (peak words b)+3
  | .loop _ _ f => univ.sup (fun i => peak words (f i))+4
  | .scan f => univ.sup (fun x => peak words (f x))+4

theorem elapsed_le (a : Code K) (t : Nat) (h : 1≤t) : a.elapsed t≤a.time*t := by
  induction a with
  | read => simp [elapsed,time]
  | unary op a ih =>
    rw [elapsed,time,add_mul]
    exact Nat.add_le_add ih (Nat.le_mul_of_pos_right _ h)
  | binary op a b ha hb =>
    rw [elapsed,time,add_mul,add_mul]
    exact Nat.add_le_add (Nat.add_le_add ha hb) (Nat.le_mul_of_pos_right _ h)
  | loop _ _ _ ih | scan _ ih =>
    rw [elapsed,time,add_mul,Finset.sum_mul]
    refine Nat.add_le_add (Nat.le_mul_of_pos_right _ h) (sum_le_sum fun i _ => ?_)
    rw [add_mul]
    exact Nat.add_le_add (ih i) (Nat.le_mul_of_pos_right _ h)

theorem peak_le (a : Code K) (s : Nat) : a.peak s≤a.maxSpace+s := by
  induction a with
  | read => simp [peak,maxSpace]
  | unary op a ih => rw [peak,maxSpace]; omega
  | binary op a b ha hb => rw [peak,maxSpace]; omega
  | loop _ _ f ih | scan f ih =>
    rw [peak,maxSpace,add_right_comm _ 4]
    apply Nat.add_le_add_right
    apply Finset.sup_le
    intro i hi
    exact (ih i).trans (Nat.add_le_add_right
      (Finset.le_sup (f:=fun j => (f j).maxSpace) hi) _)
end Code

structure Word (K : Type) [Field K] [Fintype K] [DecidableEq K] (n d : Nat) where
  code : Code K
  time : code.time≤4^d*radix K^n
  space : code.maxSpace≤4*(n+d)+1

namespace Word
variable {n m d l : Nat}

def run (a : Word K n d) := a.code.run

def up (a : Word K n d) (hn : n≤m) (hd : d≤l) : Word K m l where
  code := a.code
  time := a.time.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd)
    (Nat.pow_le_pow_right Scalar.positive hn))
  space := a.space.trans (by omega)

@[simp] theorem run_up (a : Word K n d) (hn : n≤m) (hd : d≤l) :
    (a.up hn hd).run=a.run := rfl

def scalar {x : K} (a : Scalar K n x) : Word K n d where
  code := a.code
  time := a.time.trans (Nat.le_mul_of_pos_left _ (by positivity))
  space := a.space.trans (by omega)

@[simp] theorem run_scalar {x : K} (a : Scalar K n x) : (scalar (d:=d) a).run=x := a.correct

def read (x : K) : Word K n d := scalar ((Scalar.read x).up (Nat.zero_le _))

@[simp] theorem run_read (x : K) : (read (n:=n) (d:=d) x).run=x := rfl

omit [Field K] [DecidableEq K] in
theorem nonzero : 1≤4^d*radix K^n :=
  Nat.mul_pos (by positivity) (Nat.pow_pos Scalar.positive)

def binary (op : Binary) (a b : Word K n d) : Word K n (d+1) where
  code := .binary op a.code b.code
  time := by
    rw [Code.time,pow_succ,mul_right_comm]
    have := a.time
    have := b.time
    have := nonzero (K:=K) (n:=n) (d:=d)
    omega
  space := by rw [Code.maxSpace]; have := a.space; have := b.space; omega

def add (a b : Word K n d) := binary .add a b
def sub (a b : Word K n d) := binary .sub a b
def mul (a b : Word K n d) := binary .mul a b

@[simp] theorem run_add (a b : Word K n d) : (a.add b).run=a.run+b.run := rfl
@[simp] theorem run_sub (a b : Word K n d) : (a.sub b).run=a.run-b.run := rfl
@[simp] theorem run_mul (a b : Word K n d) : (a.mul b).run=a.run*b.run := rfl

def wide (a : Word K n (d+1)) : Word K (n+1) d where
  code := a.code
  time := by
    apply a.time.trans
    rw [pow_succ,pow_succ,mul_right_comm,←mul_assoc]
    exact Nat.mul_le_mul_left _ (by unfold radix; omega)
  space := a.space.trans (by omega)

@[simp] theorem run_wide (a : Word K n (d+1)) : a.wide.run=a.run := rfl

end Word
end ECDLP.Tate.Schedule
