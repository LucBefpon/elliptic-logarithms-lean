import Review.formal.TateEndpoints
import Review.formal.TateAux

/-!
# The arithmetic clearing model of one sign branch
All model fields are derived from the path and generator hypotheses.
-/
namespace ECDLP.Tate.Path.Stage
set_option autoImplicit false
open ECDLP.Clear
noncomputable section
variable {I K : Type} [Field K] [Fintype I] [DecidableEq I] {H : Nat}
    (p : Stage K H) (a : I → Node K) (d : Curve.Data I K) (sign : I → Bool)
    (ha : Independent a) (sym : ∀ i j, d.cp i j=d.cp j i)
    (rank : I → Nat) (inj : Function.Injective rank)

def model : Model I (Jet K H) :=
  let h := p.alignment a d sign ha sym
  { W := p.target
    data := p.data a d sign
    safe := h.safe
    k := h.net inv inv_eq rank
    inv := inv
    valid := inv_eq
    family := h.family inv inv_eq rank
    admiss := h.admissible inv inv_eq rank
    agree := h.matching inv inv_eq rank inj }

theorem env : (p.model a d sign ha sym rank inj).env = Key.branch (p.signs a d) sign :=
  (p.branch a d sign).symm

theorem circuit (T : ∀ v : I → Int, Lattice.Recipe I v) :
    Curve.Alignment.circuit p.target (p.data a d sign) inv T =
    (p.model a d sign ha sym rank inj).k :=
  (p.alignment a d sign ha sym).circuit_eq inv inv_eq rank inj T

end
end ECDLP.Tate.Path.Stage
