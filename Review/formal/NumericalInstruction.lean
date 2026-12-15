import Review.formal.NumericalLedger
import Review.formal.GaussDotCharge

/-!
# Primitive numerical operations and their binary-column realization
The universal machine below handles arithmetic, comparisons, Euclidean
floor and integer square root. The rational output of a scan is the
mathematical interpretation of a normalized numerator/denominator pair.
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.Exponentials DLog.Constants
variable {a b k m n t : ℕ} {u v : ℚ} {z w : Pair}

open Binary

inductive Instr where
  | add | sub | mul | div | lt | floor | sqrt

def Instr.eval : Instr → ℚ → ℚ → ℚ
  | .add,x,y => x+y
  | .sub,x,y => x-y
  | .mul,x,y => x*y
  | .div,x,y => x/y
  | .lt,x,y => if x < y then 1 else 0
  | .floor,x,_ => ⌊x⌋
  | .sqrt,x,_ => Nat.sqrt ⌊x⌋₊

def decode (p : Charge (ℤ × ℕ)) : Charge ℚ := ⟨value p,p.columns⟩

def Instr.execute (k : ℕ) : Instr → ℚ → ℚ → Charge ℚ
  | .add,x,y => decode (plus k x y)
  | .sub,x,y => decode (minus k x y)
  | .mul,x,y => decode (Binary.product k x y)
  | .div,x,y => decode (quotient k x y)
  | .lt,x,y =>
    let a := less k x y
    ⟨if a.out then 1 else 0,a.columns⟩
  | .floor,x,_ =>
    let a := ediv k x.num x.den
    ⟨a.out,a.columns⟩
  | .sqrt,x,_ =>
    let a := floorRoot k x
    ⟨a.out,a.columns⟩

def opCap (k : ℕ) := rationalCap k+lessCap k+2*scanCap k+3*frameCap k

theorem Instr.binary (o : Instr) (h : Sized u k) (g : Sized v k) :
    (o.execute k u v).out = o.eval u v ∧ (o.execute k u v).columns ≤ opCap k := by
  cases o with
  | add =>
    obtain ⟨p,q⟩ := plus_bound h g
    exact ⟨value_eq p,q.trans (by unfold opCap;omega)⟩
  | sub =>
    obtain ⟨p,q⟩ := minus_bound h g
    exact ⟨value_eq p,q.trans (by unfold opCap;omega)⟩
  | mul =>
    obtain ⟨p,q⟩ := product_bound h g
    exact ⟨value_eq p,q.trans (by unfold opCap;omega)⟩
  | div =>
    obtain ⟨p,q⟩ := quotient_bound h g
    exact ⟨value_eq p,q.trans (by unfold opCap;omega)⟩
  | lt =>
    obtain ⟨p,q⟩ := less_bound h g
    exact ⟨by simp [execute,eval,p],q.trans (by unfold opCap;omega)⟩
  | floor =>
    obtain ⟨p,q⟩ := ediv_bound h.1 h.2 u.den_pos
    exact ⟨by simp [execute,eval,p,Rat.floor_def'],q.trans (by unfold opCap;omega)⟩
  | sqrt =>
    obtain ⟨p,q⟩ := floorRoot_bound h
    exact ⟨by simp [execute,eval,p],q.trans (by unfold opCap;omega)⟩

theorem sized_of_word (e : sizeQ u ≤ k) : Sized u k := by
  have bound (x : ℕ) (h : Parameters.bits x ≤ k) : Fits x k :=
    (show Fits x (Parameters.bits x) from
      (Nat.le_succ _).trans (Parameters.floor x)).up h
  exact ⟨bound _ (le_trans (le_max_left ..) e),bound _ (le_trans (le_max_right ..) e)⟩

end ECDLP.Numerics.Cost
