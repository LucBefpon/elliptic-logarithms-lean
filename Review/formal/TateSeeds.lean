import Review.formal.TateOdd

/-!
# The common arithmetic data of the two realizations

Each singleton uses an ordinary affine abscissa and ordinate. A positive
pair uses the ordinary secant numerator with a squared abscissa-difference
denominator. No division by two is needed for this gate.
-/
namespace ECDLP.Tate.Curve
set_option autoImplicit false
open WeierstrassCurve WeierstrassCurve.Affine ECDLP.Tate.Lattice
variable {I R K : Type} [CommRing R] [Field K]

structure Data (I R : Type) where
  X : I → R
  Y : I → R
  c : I → R
  cp : I → I → R

namespace Data
variable (d : Data I R)

def seeds (W : Affine R) (inv : R → R) : Seeds I R where
  single i := ⟨d.c i,d.c i*d.X i⟩
  pair i j := ⟨d.cp i j,d.cp i j*sec W (d.X i) (d.Y i) (d.X j) (d.Y j) *
      inv ((d.X i-d.X j)^2)⟩

structure Safe : Prop where
  single : ∀ i, IsUnit (d.c i)
  pair : ∀ i j, i≠j → IsUnit (d.cp i j)
  gap : ∀ i j, i≠j → IsUnit (d.X i-d.X j)

def On (W : Affine R) := ∀ i, W.Equation (d.X i) (d.Y i)

end Data

variable [DecidableEq I] [DecidableEq K] {W : Affine K}

def x (P : W.Point) := (coords P).h

def y : W.Point → K
  | .zero => 0
  | .some _ v _ => v

omit [DecidableEq K] in
theorem affine_on {P : W.Point} (h : P≠0) : W.Equation (x P) (y P) := by
  cases P with
  | zero => exact False.elim (h rfl)
  | some _ _ a => exact a.left

theorem secant_x {P Q : W.Point} (a : P≠0) (b : Q≠0) (h : x P≠x Q) :
    x (P+Q)=sec W (x P) (y P) (x Q) (y Q) / (x P-x Q)^2 := by
  match P,Q with
  | 0,_ => exact False.elim (a rfl)
  | _,0 => exact False.elim (b rfl)
  | .some _ _ p,.some _ _ q => exact congrArg Coordinate.h (secant_add p q h)

def grid (p : (I → Int) →+ W.Point) (z : (I → Int) → Coordinate K) : Data I K where
  X i := x (p (basis i))
  Y i := y (p (basis i))
  c i := (z (basis i)).e
  cp i j := (z (basis i+basis j)).e

omit [DecidableEq K] in
theorem small_basis (i : I) : Lattice.Small (basis i) := by
  constructor
  · intro z
    have a := congrFun z i
    simp [basis_apply] at a
  · intro j
    simp only [basis_apply]
    split <;> decide

theorem small_plus (i j : I) (ne : i ≠ j) : Lattice.Small (basis i+basis j) := by
  constructor
  · intro z
    have a := congrFun z i
    simp [basis_apply,ne] at a
  · intro k
    simp only [Pi.add_apply,basis_apply]
    split <;> split <;> first | decide | grind

theorem small_minus (i j : I) (ne : i ≠ j) : Lattice.Small (basis i-basis j) := by
  constructor
  · intro z
    have a := congrFun z i
    simp [basis_apply,ne] at a
  · intro k
    simp only [Pi.sub_apply,basis_apply]
    split <;> split <;> decide

section Grid
variable {p : (I → Int) →+ W.Point} (z : (I → Int) → Coordinate K)
    (n : ∀ v, Lattice.Small v → p v≠0)
include n

theorem grid_on : (grid p z).On W := fun i => affine_on (n _ (small_basis i))

theorem grid_gap (i j : I) (ne : i ≠ j) : x (p (basis i)) ≠ x (p (basis j)) := by
  have a := n _ (small_basis i)
  have b := n _ (small_basis j)
  have m := n _ (small_minus i j ne)
  have t := n _ (small_plus i j ne)
  rw [map_add] at t
  rw [map_sub] at m
  intro h
  have zero : (coords (p (basis i))).det (coords (p (basis j)))=0 := by
    rw [Coordinate.det,coords_e a,coords_e b,mul_one,one_mul]
    exact sub_eq_zero.mpr h.symm
  rcases (kernel _ _).mp zero with e|e
  · exact m (sub_eq_zero.mpr e)
  · exact t (by rw [e,neg_add_cancel])

theorem grid_safe (ad : Admissible z) : (grid p z).Safe where
  single i := ad _ (small_basis i)
  pair i j ne := ad _ (small_plus i j ne)
  gap i j ne := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (grid_gap n i j ne))

theorem grid_matches {w : (I → Int) → K}
    (s : z = Secants.scaled coords p w) :
    Matches ((grid p z).seeds W (·⁻¹)) z := by
  have u (v) (hv : Lattice.Small v) : (z v).h=(z v).e*x (p v) := by
    rw [s]
    simp only [Secants.scaled,Coordinate.scale,coords_e (n _ hv),mul_one,x]
  constructor
  · intro i
    apply Coordinate.ext
    · rfl
    · exact (u _ (small_basis i)).symm
  · intro i j ne
    apply Coordinate.ext
    · rfl
    · rw [u _ (small_plus i j ne),map_add,
        secant_x (n _ (small_basis i)) (n _ (small_basis j)) (grid_gap n i j ne)]
      simp only [grid,Data.seeds,div_eq_mul_inv,mul_assoc]

end Grid

end ECDLP.Tate.Curve
