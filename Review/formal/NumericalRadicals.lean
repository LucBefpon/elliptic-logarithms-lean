import Review.formal.NumericalDigits

/-!
# Rounded integer square roots
The input of each integer square root, the rounding and the
denominator used to undo the scaling all have small binary size.
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.Exponentials DLog.Constants
variable {a b k m n t : ℕ} {u v : ℚ} {z w : Pair}

theorem power_two (t : ℕ) : Short ((2:ℚ)^t) t := by
  simpa only [one_mul] using Short.two.power t

theorem sqrt_input (h : Short u a) (t : ℕ) :
    Short (u*((2:ℚ)^t)^2) (a+2*t) :=
  (h.times ((power_two t).power 2)).up (by omega)

theorem sqrt_index (h : Short u a) (t : ℕ) : Fits (sqrtIndex u t) (a+2*t) :=
  (sqrt_input h t).natFloor.down (Nat.sqrt_le_self _)

theorem radical_size (h : Short u a) (n : ℕ) :
    Short (radical u n) (a+4*n) :=
  ((Short.nat (sqrt_index h n)).divide (power_two n)).up (by omega)

theorem sqrt_size (h : Short u a) (n : ℕ) :
    Short (sqrtApprox u n) (a+4*n+1) :=
  (((Short.nat (sqrt_index h n)).plus Short.unit).divide (power_two n)).up (by omega)

theorem inverse_size (h : Short u a) (n : ℕ) :
    Short (invSqrtApprox u n) (2*a+4*n+1) :=
  (sqrt_size h.inverse n).up (by omega)

theorem nested_size (h : Short u a) (g : Short v b) (n : ℕ) :
    Short (nested u v n) (a+b+12*n+3) :=
  (radical_size (((radical_size h (2*n)).plus g).divide Short.two) n).up (by omega)

def rootBits (a t : ℕ) := 4*(5*a+12*(t+2)+4)

theorem squareRoot_size (h : Joint z a) (t : ℕ) :
    Joint (squareRoot z t) (rootBits a t) := by
  have q := (h.fst.power 2).plus (h.snd.power 2)
  have r := nested_size q h.fst (t+2)
  have y := nested_size q h.fst.neg (t+2)
  unfold squareRoot
  dsimp only
  split
  · exact (r.join y.neg).up (by unfold rootBits;omega)
  · exact (r.join y).up (by unfold rootBits;omega)

theorem approxRoot_size {W : Radical} (h : Joint W.2 a) (t : ℕ) :
    Joint (approxRoot W t) (rootBits a t) := by
  unfold approxRoot
  split
  · exact (squareRoot_size h t).neg
  · exact squareRoot_size h t


end ECDLP.Numerics.Cost
