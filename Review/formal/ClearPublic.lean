import Review.formal.ClearSyntax
import Review.formal.ClearCommon

/-!
# Public clearing polynomial
A model in the one-element ring produces the syntax with no actual point
data. Its universal property was proved above for each individual factor.
No inverses are evaluated in the polynomial ring.
-/
namespace ECDLP.Clear
set_option autoImplicit false
open ECDLP.Tate ECDLP.Tate.Lattice
variable {I J R : Type} [DecidableEq I] [CommRing R]

def trivialModel (I : Type) [DecidableEq I] : Model I PUnit where
  W := ⟨0,0,0,0,0⟩
  data := ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ _ => 0⟩
  safe := ⟨fun _ => isUnit_of_subsingleton _,fun _ _ _ => isUnit_of_subsingleton _,
    fun _ _ _ => isUnit_of_subsingleton _⟩
  k := fun _ => .zero
  inv := id
  valid := fun _ _ => Subsingleton.elim ..
  family := {
    zero := rfl
    even := fun _ => rfl
    double := fun _ => Coordinate.ext (Subsingleton.elim ..) (Subsingleton.elim ..)
    addition := fun _ _ => ⟨Subsingleton.elim ..,Subsingleton.elim ..⟩
    triple := fun _ _ _ => ⟨Subsingleton.elim ..,Subsingleton.elim ..⟩ }
  admiss := fun _ _ => isUnit_of_subsingleton _
  agree := {
    single := fun _ => Coordinate.ext (Subsingleton.elim ..) (Subsingleton.elim ..)
    pair := fun _ _ _ => Coordinate.ext (Subsingleton.elim ..) (Subsingleton.elim ..) }

variable [Fintype I] (pick : Picker I)

def factor (j : Places I) := ((trivialModel I).value_frac pick j).num

def common (E : Key I → R) := ∏ j, (factor pick j).eval E

theorem factor_size (j : Places I) :
    (factor pick j).mass ≤ 2^(2*Model.base I) :=
  ((trivialModel I).value_frac pick j).small.1

theorem common_map {S : Type} [CommRing S] (f : R →+* S) (E : Key I → R) :
    f (common pick E) = common pick (f ∘ E) := by
  simp only [common,map_prod,Form.map]

theorem common_eq (M : Model I R) : common pick M.env = (M.scale pick).w := by
  unfold common
  refine Finset.prod_congr rfl ?_
  intro j _
  rw [factor,(trivialModel I).pool_shape M pick j]
  rfl

theorem common_unit (M : Model I R) : IsUnit (common pick M.env) := by
  rw [common_eq]
  exact (M.scale pick).unit

open MathProofs.EllipticThreshold.ThetaMarker
variable {S : J → Type} [∀ j, CommRing (S j)] (M : (j : J) → Model I (S j))
    {Y : Type}

theorem joint (T : Tree) (g : I → ℤ) (x : Y → ℕ → I → ℤ)
    {D k l d : ℕ} (ok : T.Bounded D) (hd : D < 2^l)
    (dep : T.depthOK d) (short : T.leaves ≤ 2*d)
    (h : ∀ y, ∀ u ∈ Marker.code T, ∀ z ∈ u, Fits k g (x y) z) :
    ∃ p : Y → Form (Key I), (∀ y, (p y).mass ≤ Model.budget I k l d) ∧
      ∀ j y, (p y).eval (M j).env =
        (common pick (M j).env)^(2^Model.bill I k l d) * total ((M j).gate g (x y)) T := by
  let A := Model.pack M
  have eh (y : Y) := Model.witness M (A.cleared pick ok hd dep short (h y))
  choose p hp ep using eh
  refine ⟨p,hp,?_⟩
  intro j y
  have e : (A.scale pick).w j = common pick (M j).env := by
    rw [←common_eq]
    exact (common_map pick (Pi.evalRingHom S j) A.env).trans (by rw [Model.env_pack])
  rw [ep y j,Pi.mul_apply,Pi.pow_apply,e,Model.total_pack]

end ECDLP.Clear
