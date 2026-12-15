import Review.formal.FourierBox

/-!
# Table-only numerical oracle
The numerical routine receives just the box, a common denominator, and
a rational quadratic phase. The integer-valued function need not be
available after its polarization table has been assembled.
-/
namespace ECDLP.FourierBox
set_option autoImplicit false
open Laurent

abbrev TableOracle := ∀ {d : Nat}, Vec (Fin d) → Vec (Fin d) → Nat →
  Quadratic (Fin d) → Int

def asOracle (g : TableOracle) : Oracle :=
  fun lo B T F j a => g lo B T (Polar.phase F T j a)

@[simp] theorem asOracle_apply (g : TableOracle) {d : Nat}
    (lo B : Vec (Fin d)) (T : Nat) (F : Vec (Fin d) → Int) (j a : Nat) :
    asOracle g lo B T F j a=g lo B T (Polar.phase F T j a) := rfl

end ECDLP.FourierBox
