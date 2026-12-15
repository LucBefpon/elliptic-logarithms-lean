import Review.formal.TateInterpolate

/-!
# The division-free homogeneous odd quotient
This binary recurrence computes two homogeneous polynomials at once. If
e_j denotes a Kummer denominator, the first output absorbs a factor of
e_1 in advance, so no quotient by the possibly vanishing e_1 is formed.
-/
namespace ECDLP.Tate
open Lean.Grind
set_option autoImplicit false
attribute [local instance] Semiring.natCast
variable {R : Type} [CommRing R]

structure Coordinate (R : Type) where
  e : R
  h : R

namespace Coordinate
omit [CommRing R] in
@[ext] theorem ext {x y : Coordinate R} (a : x.e = y.e) (b : x.h=y.h) : x=y := by
  cases x
  cases y
  congr

def det (x y : Coordinate R) := x.e*y.h-x.h*y.e

def zero : Coordinate R := ⟨0,1⟩

/-- Restore the suppressed factor in the first coordinate only. -/
def expand (s : R) (x : Coordinate R) : Coordinate R := ⟨s*x.e,x.h⟩

def scale (s : R) (x : Coordinate R) : Coordinate R := ⟨s*x.e,s*x.h⟩

theorem det_scale (x y : Coordinate R) (a b : R) :
    (x.scale a).det (y.scale b) = (a*b)*x.det y := by
  unfold det scale
  dsimp only
  grobner

theorem det_expand (x y : Coordinate R) (s : R) :
    (x.expand s).det (y.expand s) = s*x.det y := by
  simp only [det,expand]
  grobner
end Coordinate

def Regular (s : R) := ∀ a b : R, s*a=s*b → a=b

theorem regular_of_inv {s u : R} (hu : s*u=1) : Regular s := by
  intro a b h
  calc
    _ = (s*a)*u := by grobner
    _ = _ := by rw [h]; grobner

namespace Cubic
variable (C : Cubic R)

def norm (x : Coordinate R) :=
  4*x.h^3 - C.lam*x.h^2*x.e - 2*C.mu*x.h*x.e^2 - C.nu*x.e^3

def dbl (x : Coordinate R) : Coordinate R :=
  ⟨x.e*C.norm x, x.h^4+C.mu*x.h^2*x.e^2+2*C.nu*x.h*x.e^3+C.rho*x.e^4⟩

def mixed (x y : Coordinate R) :=
  2*x.h*y.h*(x.h*y.e+y.h*x.e) - C.lam*x.h*y.h*x.e*y.e -
    C.mu*(x.h*x.e*y.e^2+y.h*y.e*x.e^2)-C.nu*x.e^2*y.e^2

/-- Unscaled differential addition with a known difference d. -/
def addition (x y d : Coordinate R) (u : R) : Coordinate R :=
  let e := (x.det y)^2*u
  ⟨e,(C.mixed x y - e*d.h)*u⟩

structure Relation (x y d z : Coordinate R) : Prop where
  square : z.e*d.e = (x.det y)^2
  linear : z.h*d.e + z.e*d.h = C.mixed x y

theorem addition_eq {x y d z : Coordinate R} (h : C.Relation x y d z) {u : R}
    (hu : d.e*u=1) : C.addition x y d u = z := by
  have a := h.square
  have b := h.linear
  apply Coordinate.ext <;> simp only [addition] <;> grobner

def climbEven (s : R) (x : Coordinate R) : Coordinate R :=
  ⟨x.e*C.norm (x.expand s),(C.dbl (x.expand s)).h⟩

/-- The mixed coefficient with a literal factor s removed from every monomial. -/
def mixedReduced (s : R) (x y : Coordinate R) :=
  2*x.h*y.h*(x.h*y.e+y.h*x.e) - s*C.lam*x.h*y.h*x.e*y.e -
    s^2*C.mu*(x.h*x.e*y.e^2+y.h*y.e*x.e^2)-s^3*C.nu*x.e^2*y.e^2

theorem mixed_expand (s : R) (x y : Coordinate R) :
    C.mixed (x.expand s) (y.expand s) = s*C.mixedReduced s x y := by
  simp only [mixed,Coordinate.expand,mixedReduced]
  grobner

def climbOdd (base x y : Coordinate R) : Coordinate R :=
  let e := (x.det y)^2
  ⟨e,C.mixedReduced base.e x y - e*base.h⟩

theorem climb_even (s : R) (x : Coordinate R) :
    (C.climbEven s x).expand s = C.dbl (x.expand s) := by
  apply Coordinate.ext
  · simp only [climbEven,dbl,Coordinate.expand]
    grobner
  · rfl

theorem climb_odd {base x y z : Coordinate R} (reg : Regular base.e)
    (h : C.Relation (x.expand base.e) (y.expand base.e) base z) :
    (C.climbOdd base x y).expand base.e = z := by
  have a := h.square
  have b := h.linear
  rw [Coordinate.det_expand] at a
  rw [C.mixed_expand] at b
  have ce : base.e*(x.det y)^2 = z.e := reg _ _ (by grobner)
  apply Coordinate.ext
  · exact ce
  · apply reg
    simp only [Coordinate.expand,climbOdd]
    grobner

/-- Binary evaluation. Its support halves on even indices. At an odd index
larger than one, the two children are the adjacent half indices. -/
def ladder (C : Cubic R) (base : Coordinate R) (n : Nat) : Coordinate R :=
  if n=0 then .zero
  else if n=1 then ⟨1,base.h⟩
  else if n%2=0 then C.climbEven base.e (C.ladder base (n/2))
  else C.climbOdd base (C.ladder base (n/2+1)) (C.ladder base (n/2))
termination_by n
decreasing_by all_goals omega

theorem ladder_zero (base : Coordinate R) : C.ladder base 0 = .zero := by
  rw [ladder,ite_eq_left rfl]

theorem ladder_one (base : Coordinate R) : C.ladder base 1 = ⟨1,base.h⟩ := by
  rw [ladder,ite_eq_right (by omega),ite_eq_left rfl]

theorem ladder_even (base : Coordinate R) (j : Nat) (hj : 0<j) :
    C.ladder base (2*j) = C.climbEven base.e (C.ladder base j) := by
  rw [ladder,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
    show 2*j/2=j by omega]

theorem ladder_odd (base : Coordinate R) (j : Nat) (hj : 0<j) :
    C.ladder base (2*j+1) = C.climbOdd base (C.ladder base (j+1)) (C.ladder base j) := by
  rw [ladder,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    show (2*j+1)/2=j by omega]

/-- The normalized quotient corresponding to the multiplier 2j+1. -/
def odd (base : Coordinate R) (j : Nat) :=
  (C.ladder base (j+1)).det (C.ladder base j)

structure Sequence (f : Nat → Coordinate R) : Prop where
  initial : f 0=.zero
  even : ∀ j, f (2*j) = C.dbl (f j)
  next : ∀ j, C.Relation (f (j+1)) (f j) (f 1) (f (2*j+1))

namespace Sequence
variable {C : Cubic R} {f : Nat → Coordinate R} (s : C.Sequence f) (h : Regular (f 1).e)
include s h

theorem correct (n : Nat) : (C.ladder (f 1) n).expand (f 1).e = f n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n=0
    · rw [z,C.ladder_zero,s.initial]
      simp only [Coordinate.zero,Coordinate.expand,Semiring.mul_zero]
    by_cases one : n=1
    · rw [one,C.ladder_one]
      simp only [Coordinate.expand,Semiring.mul_one]
    by_cases e : n%2=0
    · rw [show n=2*(n/2) by omega,C.ladder_even _ _ (by omega),C.climb_even,
        ih _ (by omega),s.even]
    have b := s.next (n/2)
    rw [←ih (n/2+1) (by omega),←ih (n/2) (by omega)] at b
    rw [show n=2*(n/2)+1 by omega,C.ladder_odd _ _ (by omega)]
    exact C.climb_odd h b

theorem quotient (j : Nat) :
    (f 1).e * C.odd (f 1) j = (f (j+1)).det (f j) := by
  rw [odd,←Coordinate.det_expand, s.correct h, s.correct h]

theorem signed {F : Nat → R} (base : (f 1).e = F 1 ^ 2)
    (addition : ∀ j, (f (j+1)).det (f j) = F (2*j+1) * F 1) (j : Nat) :
    F 1 * C.odd (f 1) j = F (2*j+1) := by
  have a := s.quotient h j
  rw [addition] at a
  apply h
  grobner

end Sequence
end Cubic
end ECDLP.Tate
