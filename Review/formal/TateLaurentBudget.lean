import Review.formal.TateLaurentTableCost
import Review.formal.TateTransfer

/-!
# Layered costs for a tabulated numerical oracle
One charge covers a call on the prepared table, a public input read,
or an elementary target-field operation. A separate bound is recorded
for the magnitudes of auxiliary integer instructions. The external
numerical algorithm and public data have their own size bounds.
-/
namespace ECDLP.Tate.Schedule.LaurentReader
set_option autoImplicit false
open Integer
variable {N q d H : Nat}

theorem work_mono (h : q≤N) : work q≤work N :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 2
    (Nat.add_le_add (Nat.mul_le_mul h h) (Nat.mul_le_mul h
      (Nat.mul_le_mul h (Nat.mul_le_mul_left 2 h))))) h) _

theorem five : 5*q≤work q := by
  unfold work
  nlinarith [Nat.zero_le (q*(q*(2*q)))]

theorem span_mono {e : Nat} (hd : d≤e) (hH : H≤N) : span d H≤span e N := by
  unfold span
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
    ((Nat.pow_le_pow_left (by omega : 2*H+3≤2*N+3) _).trans
      (Nat.pow_le_pow_right (by omega) hd)) _)

structure Budget where
  scans : Nat
  dim : Nat
  char : Nat
  time : Nat
  space : Nat
  ht : 1≤time
  hs : 1≤space

namespace Budget
variable (w : Budget)

def width := 13*w.dim
def reserve := Probe.store w.width
def big := w.char+span w.width w.scans
def height := size (work w.scans) w.big^7200
def cost (n : Nat) := fan (work w.scans)^n*w.time

theorem time_le (n : Nat) : w.time≤w.cost n :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos Register.fan_pos)

theorem positive (n : Nat) : 1≤w.cost n := w.ht.trans (w.time_le n)

theorem stack {N n m : Nat} (h : N≤work w.scans) :
    fan N^n*w.cost m≤w.cost (n+m) := by
  unfold cost
  rw [pow_add,mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by unfold fan;omega) _)

set_option exponentiation.threshold 8192 in
theorem mass {N p k : Nat} (h : N≤work w.scans) (hp : p≤w.big) (hk : k≤7200) :
    size N p^k≤w.height := by
  apply (Nat.pow_le_pow_right Register.size_pos hk).trans
  exact Nat.pow_le_pow_left (by unfold size;omega) _

theorem word (h : q≤w.scans) : q≤w.height := by
  have e := w.mass (h.trans small) (Nat.zero_le _) (by decide : 1≤7200)
  rw [pow_one] at e
  unfold size at e
  omega

end Budget

structure Run (w : Budget) (grade spare : Nat) {A : Type} (x : A) where
  val : A
  ok : val=x
  time : Nat
  space : Nat
  mag : Nat
  time_le : time≤w.cost grade
  space_le : space≤w.space+spare
  mag_le : mag≤w.height

namespace Run
variable {w : Budget} {grade spare k l p : Nat} {A : Type} {x y : A}

def cast (e : x=y) (r : Run w grade spare x) : Run w grade spare y :=
  { r with ok := r.ok.trans e }

def up (r : Run w grade spare x) (g : grade≤k) (s : spare≤l) : Run w k l x where
  val := r.val
  ok := r.ok
  time := r.time
  space := r.space
  mag := r.mag
  time_le := r.time_le.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Register.fan_pos g))
  space_le := r.space_le.trans (Nat.add_le_add_left s _)
  mag_le := r.mag_le

def integer (w : Budget) (grade spare : Nat) {x : Int} (r : Register N p k l x)
    (h : N≤work w.scans) (hp : p≤w.big) (hk : l≤7200) :
    Run w (k+grade) (spare+6*k) x where
  val := r.code.run
  ok := r.exact
  time := r.code.elapsed (w.cost grade)
  space := r.code.peak (w.space+spare)
  mag := r.code.magnitude
  time_le := (r.time _ (w.positive _)).trans (w.stack h)
  space_le := (r.live _ (w.hs.trans (Nat.le_add_right _ _))).trans_eq (Nat.add_assoc ..)
  mag_le := r.mag.trans (w.mass h hp hk)

variable [Fact q.Prime]

def scalar (w : Budget) (grade spare : Nat) {x : ZMod q} (r : Scalar (ZMod q) k x)
    (h : q≤w.scans) : Run w (k+grade) (spare+(4*k+1)) x where
  val := r.code.run
  ok := r.correct
  time := r.code.elapsed (w.cost grade)
  space := r.code.peak (w.space+spare)
  mag := q
  time_le := by
    apply (r.code.elapsed_le _ (w.positive _)).trans
    have o := r.time
    unfold radix at o
    rw [ZMod.card] at o
    exact (Nat.mul_le_mul_right _ o).trans (w.stack (h.trans small))
  space_le := (r.code.peak_le _).trans (by have := r.space; omega)
  mag_le := w.word h

end Run
end ECDLP.Tate.Schedule.LaurentReader
