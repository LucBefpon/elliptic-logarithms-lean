import Review.formal.TateCRTStates

/-!
# A graded register certificate for integer programs
Wide grades multiply time by at most 8(N+2) and reserve six words.
Magnitude grades bound each integer in absolute value by (64+N+p)^k,
where N is the prime scan length and p the target characteristic.
-/
namespace ECDLP.Tate.Schedule.Integer
set_option autoImplicit false
open Finset
def fan (N : Nat) := 8*(N+2)
def size (N p : Nat) := 64+N+p

structure Register (N p d k : Nat) (x : Int) where
  code : Program
  exact : code.run=x
  time : ∀ t, 1≤t → code.elapsed t≤fan N^d*t
  live : ∀ s, 1≤s → code.peak s≤s+6*d
  mag : code.magnitude≤size N p^k

namespace Register
variable {N p d k e l : Nat} {x y : Int}

theorem fan_pos : 0<fan N := by unfold fan; omega

theorem size_pos : 0<size N p := by unfold size; omega

def cast (h : x=y) (a : Register N p d k x) : Register N p d k y :=
  { a with exact := a.exact.trans h }

def up (a : Register N p d k x) (hd : d≤e) (hk : k≤l) : Register N p e l x where
  code := a.code
  exact := a.exact
  time t h := (a.time t h).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right fan_pos hd))
  live s h := (a.live s h).trans (by omega)
  mag := a.mag.trans (Nat.pow_le_pow_right size_pos hk)

def lit (x : Int) (h : x.natAbs≤size N p) : Register N p 0 1 x where
  code := .lit x
  exact := rfl
  time t ht := by simpa [Program.elapsed] using ht
  live s hs := by simpa [Program.peak] using hs
  mag := by rw [Program.magnitude,pow_one]; exact max_le size_pos h

def read (x : Int) (h : x.natAbs≤size N p) : Register N p 0 1 x where
  code := .read x
  exact := rfl
  time t _ := by simp [Program.elapsed]
  live s _ := by simp [Program.peak]
  mag := by rw [Program.magnitude,pow_one]; exact max_le size_pos h

def nat (i : Nat) (h : i≤N) : Register N p 0 1 i :=
  lit _ (by unfold size; omega)

def one : Register N p 0 1 1 := lit _ (by unfold size; omega)

def target : Register N p 0 1 p := lit _ (by unfold size; omega)

def binary (op : Op) (a : Register N p d k x) (b : Register N p e l y) :
    Register N p (max d e+1) (k+l+1) (op.eval x y) where
  code := .binary op a.code b.code
  exact := by rw [Program.run,a.exact,b.exact]
  time t ht := by
    have u := (a.up (le_max_left d e) le_rfl).time t ht
    have v := (b.up (le_max_right d e) le_rfl).time t ht
    change a.code.elapsed t≤_ at u
    change b.code.elapsed t≤_ at v
    have w : 1≤fan N^(max d e)*t := Nat.mul_pos (Nat.pow_pos fan_pos) ht
    have r : 4≤fan N := by unfold fan; omega
    rw [Program.elapsed,pow_succ,mul_right_comm]
    exact (show _≤fan N^(max d e)*t*4 by omega).trans (Nat.mul_le_mul_left _ r)
  live s hs := by
    rw [Program.peak]
    have := a.live s hs
    have := b.live s hs
    omega
  mag := by
    rw [Program.magnitude,pow_succ,pow_add,mul_comm _ (size N p),←mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by unfold size; omega) a.mag) b.mag

def add (a : Register N p d k x) (b : Register N p e l y) :
    Register N p (max d e+1) (k+l+1) (x+y) := binary .add a b

def sub (a : Register N p d k x) (b : Register N p e l y) :
    Register N p (max d e+1) (k+l+1) (x-y) := binary .sub a b

def mul (a : Register N p d k x) (b : Register N p e l y) :
    Register N p (max d e+1) (k+l+1) (x*y) := binary .mul a b

def mod (a : Register N p d k x) (b : Register N p e l y) :
    Register N p (max d e+1) (k+l+1) (x%y) := binary .mod a b

def div (a : Register N p d k x) (b : Register N p e l y) :
    Register N p (max d e+1) (k+l+1) (x/y) := binary .div a b

def less (a : Register N p d k x) (b : Register N p e l y) :
    Register N p (max d e+1) (k+l+1) (if x<y then (1:Int) else 0) := binary .less a b

def mark (a : Register N p d k x) (b : Register N p e l y) :
    Register N p (max d e+1) (k+l+1) (if x=0 then y else 0) := binary .mark a b

end Register
end ECDLP.Tate.Schedule.Integer
