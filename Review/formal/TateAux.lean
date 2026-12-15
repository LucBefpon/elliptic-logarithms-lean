import Review.formal.TateAlignment

/-!
# Laurent reads after the auxiliary specialization
These formulas evaluate the same recipe gates as on the finite field.
In particular the odd read is the regular finite Laurent polynomial at
every argument, with no nonzero condition on the large indices.
-/
namespace ECDLP.Tate.Curve.Alignment
set_option autoImplicit false
open WeierstrassCurve ECDLP.Tate.Lattice
variable {I R : Type} [CommRing R] [Fintype I] [DecidableEq I]
  {t : Trunc R} {A : t.Anchors} {W : Affine R} {d : Data I R}
  {U : I → Char R} {s r z k : R} (h : Alignment A W d U s r z k)
  (inv : R → R) (u : ∀ a, IsUnit a → a*inv a=1)
  (rank : I → Nat) (inj : Function.Injective rank)

def circuit (W : Affine R) (d : Data I R) (inv : R → R) (T : ∀ v : I → Int, Recipe I v)
    (v : I → Int) := (T v).eval (cubic W) (d.seeds W inv) inv

variable (T : ∀ v : I → Int, Recipe I v)
include h u inj

theorem circuit_eq : circuit W d inv T=h.net inv u rank :=
  funext (fun v => h.evaluate inv u rank inj (T v))

theorem doubled (v : I → Int) :
    Reads.E (circuit W d inv T) v =
      diagonal (h.matrix inv u rank) v ^ 4 * (r*t.half ((monomial U v).scale 2)^2) := by
  rw [h.circuit_eq inv u rank inj]
  exact A.model_E (monomial_laws U) (diagonal_laws _) z v

theorem product (g v : I → Int) :
    Reads.B (circuit W d inv T) g v =
      diagonal (h.matrix inv u rank) v^2 * diagonal (h.matrix inv u rank) g^2 * r *
      (t.half ((monomial U v).scale 2) * t.half ((monomial U g).scale 2)) := by
  rw [h.circuit_eq inv u rank inj]
  exact A.model_B (monomial_laws U) (diagonal_laws _) z g v

theorem quotient (v : I → Int) (m : Nat) :
    Reads.O (circuit W d inv T) (cubic W) v m =
      diagonal (h.matrix inv u rank) v ^ (4*Cubic.g m) *
      (monomial U v (2*(1-((2*m+1:Nat):Int))) *
        t.regular ((monomial U v).scale 4) (2*m+1)) := by
  rw [h.circuit_eq inv u rank inj,h.curve]
  exact A.model_O (monomial_laws U) (diagonal_laws _) h.inv z v m (bilinear_unit _ _ _)
end ECDLP.Tate.Curve.Alignment
