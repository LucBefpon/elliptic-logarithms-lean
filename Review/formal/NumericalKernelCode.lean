import Review.formal.NumericalBoundarySize
import Review.formal.NumericalRadicalCode

/-!
# Explicit rational evaluation of one boundary coefficient
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.Exponentials DLog.Constants
variable {a b k m n t : ℕ} {u v : ℚ} {z w : Pair}
open Binary
variable {α β : Type} {y : α} {r : β} {s j h : ℕ}
open Prog
namespace Scalar

open ECDLP.Poisson Boundary
variable {X Y : ℤ}

def varRun (n : ℕ) : Prog ℚ := do
  let s ← read .mul (width n) (width n)
  let p ← read .mul 3 s
  read .div p 4

theorem var_ok (n : ℕ) : Check (varRun n) (variance n) 3 (varBits n) := by
  have x := Short.nat (Fits.self (width n))
  have y : Short 3 2 := ⟨by norm_num,by norm_num [Fits]⟩
  have z : Short 4 2 := ⟨by norm_num,by norm_num [Fits]⟩
  unfold varRun varBits
  refine first (x.up (by omega)) (x.up (by omega)) ?_ (by decide)
  refine first (y.up (by omega)) ((x.times x).up (by omega)) ?_ (by decide)
  refine (command .div ((y.times (x.times x)).up (by omega)) (z.up (by omega))).output ?_
  simp [Instr.eval,variance,sq]

def distanceRun (_n : ℕ) (X Y : ℤ) (v : ℚ) : Prog ℚ := do
  let s ← read .div Y 2
  let r ← read .sub X s
  let k ← read .mul r r
  read .div k v

theorem distance_ok (h : Fits X.natAbs (atomBits n)) (e : Fits Y.natAbs (atomBits n)) :
    Check (distanceRun n X Y (variance n)) (distance n X Y) 4 (distanceBits n) := by
  have x := Short.integer h
  have y := Short.integer e
  have k := x.minus (y.divide Short.two)
  unfold distanceRun distanceBits
  refine first (y.up (by omega)) (Short.two.up (by omega)) ?_ (by decide)
  refine first (x.up (by omega)) ((y.divide Short.two).up (by omega)) ?_ (by decide)
  refine first (k.up (by omega)) (k.up (by omega)) ?_ (by decide)
  refine (command .div ((k.times k).up (by omega)) ((variance_size n).up (by omega))).output ?_
  simp [Instr.eval,distance,sq]

def kernelRun (n : ℕ) (X Y : ℤ) (t : ℕ) : Prog ℚ := do
  let v ← varRun n
  let a ← distanceRun n X Y v
  let g ← gaussRun a (t+2)
  let q ← invSqrtRun v (t+2)
  read .mul g q

def kernelTime (t : ℕ) := 3+4+expTime (t+2)+(t+2+6)+1
def kernelWord (n t : ℕ) := distanceBits n + expWord (distanceBits n) (t+2) + kernelBits n t

theorem kernel_ok (h : Fits X.natAbs (atomBits n)) (e : Fits Y.natAbs (atomBits n)) (t : ℕ) :
    Check (kernelRun n X Y t) (kernel n X Y t) (kernelTime t) (kernelWord n t) := by
  have u := distance_size h e
  have v := variance_size n
  unfold kernelRun kernelTime kernelWord kernelBits
  refine Check.seq ((var_ok n).up le_rfl (by omega)) (s:=4+expTime (t+2)+(t+2+6)+1) ?_ (by omega)
  refine Check.seq ((distance_ok h e).up le_rfl (by omega)) (s:=expTime (t+2)+(t+2+6)+1) ?_
    (by omega)
  refine Check.seq ((gauss_ok u (t+2)).up le_rfl (by omega)) (s:=(t+2+6)+1) ?_ (by omega)
  refine Check.seq ((invSqrt_ok v (t+2)).up le_rfl (by omega)) (s:=1) ?_ le_rfl
  exact command .mul ((gauss_size u (t+2)).up (by omega)) ((inverse_size v (t+2)).up (by omega))

end Scalar
end ECDLP.Numerics.Cost
