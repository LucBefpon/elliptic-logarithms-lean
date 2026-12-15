import Review.formal.TateKernel
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# Actual Weierstrass points and the signed Kummer polynomials

The input model is Mathlib's full five-coefficient Weierstrass equation.
All identities in this file are valid in characteristics two and three.
-/
namespace ECDLP.Tate.Curve
set_option autoImplicit false
open WeierstrassCurve WeierstrassCurve.Affine
variable {R : Type} [CommRing R] {K : Type} [Field K] {W : Affine K}

def cubic (A : Affine R) : Cubic R := ⟨-A.b₂,-A.b₄,-A.b₆,-A.b₈⟩

def affine (x : R) : Coordinate R := ⟨1,x⟩

def coords : W.Point → Coordinate K
  | .zero => .zero
  | .some x _ _ => affine x

def ordinate : W.Point → K
  | .zero => 0
  | .some x y _ => 2*y+W.a₁*x+W.a₃

theorem coords_rep (P : W.Point) : coords P=⟨P.xRep 1,P.xRep 0⟩ := by cases P <;> rfl

theorem coords_zero : coords (0 : W.Point)=.zero := rfl

theorem coords_some {x y : K} (h : W.Nonsingular x y) :
    coords (.some x y h)=affine x := rfl

theorem coords_e {P : W.Point} (h : P≠0) : (coords P).e=1 := by
  cases P
  · exact False.elim (h rfl)
  · rfl

theorem coords_neg (P : W.Point) : coords (-P)=coords P := by cases P <;> rfl

theorem ordinate_neg (P : W.Point) : ordinate (-P)= -ordinate P := by
  cases P with
  | zero => exact neg_zero.symm
  | some x y h =>
    rw [Point.neg_some]
    simp only [ordinate,negY]
    ring

theorem kernel (P Q : W.Point) : (coords P).det (coords Q)=0 ↔ P=Q ∨ P= -Q := by
  match P, Q with
  | 0, 0 => simp [coords_zero,Coordinate.zero,Coordinate.det]
  | .some x y h, 0 =>
    simp [coords_zero,coords_some,Coordinate.zero,affine,Coordinate.det,Point.some_ne_zero]
  | 0, .some x y h =>
    simp [coords_zero,coords_some,Coordinate.zero,affine,Coordinate.det,Ne.symm (Point.some_ne_zero h),
      Point.neg_some,Ne.symm (Point.some_ne_zero _)]
  | .some x y h, .some u v j =>
    rw [←Point.X_eq_iff]
    simp [coords_some,affine,Coordinate.det,sub_eq_zero,eq_comm]

variable [DecidableEq K]

theorem ordinate_ne {P : W.Point} (h : P+P≠0) : ordinate P≠0 := by
  match P with
  | 0 => exact False.elim (h (add_zero _))
  | .some x y e =>
    intro z
    apply h
    apply Point.add_self_of_Y_eq
    apply (den_duplication_eq_zero_iff e.left).mp
    rw [den_duplication_eq e.left,show 2*y+W.a₁*x+W.a₃=0 from z]
    ring

section Polynomials
variable (A : Affine R)

/-- Numerator of x(P+Q), with denominator (x−u)². -/
def sec (x y u v : R) :=
  (y-v)^2+A.a₁*(y-v)*(x-u)-(A.a₂+x+u)*(x-u)^2

/-- Numerator of x(P−Q), with the same denominator. -/
def subsec (x y u v : R) :=
  (y+v+A.a₁*u+A.a₃)^2+A.a₁*(y+v+A.a₁*u+A.a₃)*(x-u)-(A.a₂+x+u)*(x-u)^2

theorem signed_gap (x y u v : R) :
    subsec A x y u v - sec A x y u v =
      (2*y+A.a₁*x+A.a₃)*(2*v+A.a₁*u+A.a₃) := by
  unfold sec subsec
  ring

variable {A}
theorem sum_sec {x y u v : R} (a : A.Equation x y) (b : A.Equation u v) :
    sec A x y u v + subsec A x y u v = (cubic A).mixed (affine x) (affine u) := by
  have p := (A.equation_iff x y).mp a
  have q := (A.equation_iff u v).mp b
  simp only [sec,subsec,cubic,affine,Cubic.mixed,b₂,b₄,b₆]
  linear_combination 2*p+2*q

theorem prod_sec {x y u v : R} (a : A.Equation x y) (b : A.Equation u v) :
    sec A x y u v * subsec A x y u v = (x-u)^2 * (cubic A).prod (affine x) (affine u) := by
  have p := (A.equation_iff x y).mp a
  have q := (A.equation_iff u v).mp b
  simp only [sec,subsec,cubic,affine,Cubic.prod,b₄,b₆,b₈]
  grobner

end Polynomials
end ECDLP.Tate.Curve
