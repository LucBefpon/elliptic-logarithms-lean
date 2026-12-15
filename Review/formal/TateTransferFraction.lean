import Review.formal.TateTransferFold
import Review.formal.ClearStream

/-!
# A bounded-depth evaluator for clearing numerators
Represent a signed quantity by the difference of two field registers.
Negation is a swap. With two such differences for a fraction, each
budgeted arithmetic operation uses at most three binary grades.
-/
namespace ECDLP.Tate.Schedule
set_option autoImplicit false
open ECDLP.Clear
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n d l : Nat}

structure Diff (K : Type) [Field K] [Fintype K] [DecidableEq K] (n d : Nat) where
  pos : Word K n d
  neg : Word K n d

namespace Diff
def run (a : Diff K n d) := a.pos.run-a.neg.run

def read (x : K) : Diff K n d := ⟨.read x,.read 0⟩

def input (a : Word K n d) : Diff K n d := ⟨a,.read 0⟩

def up (a : Diff K n d) (h : d≤l) : Diff K n l := ⟨a.pos.up le_rfl h,a.neg.up le_rfl h⟩

def swap (a : Diff K n d) : Diff K n d := ⟨a.neg,a.pos⟩

def add (a b : Diff K n d) : Diff K n (d+1) := ⟨a.pos.add b.pos,a.neg.add b.neg⟩

def mul (a b : Diff K n d) : Diff K n (d+2) :=
  ⟨(a.pos.mul b.pos).add (a.neg.mul b.neg),(a.pos.mul b.neg).add (a.neg.mul b.pos)⟩

def finish (a : Diff K n d) : Word K n (d+1) := a.pos.sub a.neg

@[simp] theorem run_read (x : K) : (read (n:=n) (d:=d) x).run=x := sub_zero _

@[simp] theorem run_input (a : Word K n d) : (input a).run=a.run := sub_zero _

@[simp] theorem run_up (a : Diff K n d) (h : d≤l) : (a.up h).run=a.run := rfl

@[simp] theorem run_swap (a : Diff K n d) : a.swap.run= -a.run := (neg_sub ..).symm

@[simp] theorem run_add (a b : Diff K n d) : (a.add b).run=a.run+b.run := by
  simp only [run,add,Word.run_add]
  ring

@[simp] theorem run_mul (a b : Diff K n d) : (a.mul b).run=a.run*b.run := by
  simp only [run,mul,Word.run_add,Word.run_mul]
  ring

@[simp] theorem run_finish (a : Diff K n d) : a.finish.run=a.run := rfl

end Diff

namespace Fraction

def budget (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : Nat) : Budget PUnit where
  C k _ := Diff K n (3*k) × Diff K n (3*k)
  cast _ a := a
  up a h := (a.1.up (Nat.mul_le_mul_left _ h),a.2.up (Nat.mul_le_mul_left _ h))
  lit j := (.read (j.val:K),.read 1)
  neg a := (a.1.swap,a.2)
  add a b := (((a.1.mul b.2).add (b.1.mul a.2)).up (by omega),(a.2.mul b.2).up (by omega))
  mul a b := ((a.1.mul b.1).up (by omega),(a.2.mul b.2).up (by omega))

def interp (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : Nat) :
    (budget K n).Hom (Stream.budget K) where
  map a := (a.1.run,a.2.run)
  cast _ _ := rfl
  up _ _ := rfl
  lit _ := by simp [budget,Stream.budget]
  neg _ := by simp [budget,Stream.budget]
  add _ _ := by simp [budget,Stream.budget]
  mul _ _ := by simp [budget,Stream.budget]

end Fraction
end ECDLP.Tate.Schedule
