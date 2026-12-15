import Review.formal.TateFay
import Review.formal.TateInterpolate

/-!
# The Kummer polynomial from the finite Riemann identity
A homogeneous two-coordinate abscissa is obtained by choosing a single
anchor.  Two anchors then suffice for the coefficients of the symmetric
Kummer polynomial.  The construction uses no differentiation and permits
zero divisors, including a singular cubic at q = 0.
-/
namespace ECDLP.Tate
open Lean.Grind
set_option autoImplicit false
variable {R : Type} [CommRing R]

namespace Char

theorem interchange (p q r : Char R) : p*q*r = p*r*q := by
  rw [mul_assoc,mul_comm q r,←mul_assoc]

theorem reciprocal (p q : Char R) : (p*q.rev).rev = q*p.rev := by
  rw [rev_mul,rev_rev,mul_comm]
end Char

namespace Trunc
variable (t : Trunc R)

def E2 (p : Char R) := t.half p ^ 2

def D (p q : Char R) := t.half (p*q)*t.half (p*q.rev)

theorem D_zero (p : Char R) : t.D p trivialChar = t.E2 p := by
  rw [D,Char.rev_trivial,Char.mul_trivial,E2]
  grobner

theorem D_same (p : Char R) : t.D p p = 0 := by
  rw [D,Char.mul_rev,t.half_zero,Semiring.mul_zero]

theorem D_swap (p q : Char R) : t.D p q = -t.D q p := by
  rw [D,D,Char.mul_comm q p,←Char.reciprocal p q,t.half_odd]
  grobner

theorem D_rev (p q : Char R) : t.D p.rev q = t.D p q := by
  rw [D,D,←Char.rev_mul p q, Char.mul_comm p.rev q, ←Char.reciprocal p q,
    t.half_odd,t.half_odd]
  grobner

theorem D_square (p q : Char R) : t.E2 (p*q)*t.E2 (p*q.rev) = t.D p q ^ 2 := by
  unfold D E2
  grobner

theorem D_fay (p q r : Char R) :
    t.D p q * t.E2 r + t.D q r * t.E2 p + t.D r p * t.E2 q = 0 := by
  have h := t.fay p q r trivialChar
  simp only [Char.mul_trivial] at h
  unfold D E2
  grobner

/-- The four-factor symmetric expression extends through p=±q. -/
def four (p q r : Char R) := t.D (p*q) r * t.D (p*q.rev) r

theorem four_swap (p q r : Char R) : t.four p q r = t.four q p r := by
  rw [four,four,Char.mul_comm q p,←Char.reciprocal p q,t.D_rev]

theorem four_last (p q r : Char R) : t.four p q r = t.four p r q := by
  unfold four D
  rw [Char.interchange p q r,Char.interchange p q r.rev,Char.interchange p q.rev r,
    Char.interchange p q.rev r.rev]
  grobner

theorem four_rotate (p q r : Char R) : t.four p q r = t.four q r p := by
  rw [t.four_swap p q r,t.four_last q p r]

/-- Two ordinary anchor points whose abscissas are separated by a unit. -/
structure Anchors (t : Trunc R) where
  a : Char R
  b : Char R
  ia : R
  ib : R
  id : R
  unitA : t.E2 a * ia = 1
  unitB : t.E2 b * ib = 1
  unitD : t.D a b * id = 1

namespace Anchors
variable {t : Trunc R} (A : t.Anchors)

/-- Homogeneous abscissa [h(p):E2(p)]. -/
def h (p : Char R) := t.D A.a p * A.ia

theorem h_anchor : A.h A.a=0 := by rw [h,t.D_same,Semiring.zero_mul]

theorem h_zero : A.h trivialChar=1 := by rw [h,t.D_zero,A.unitA]

theorem h_rev (p : Char R) : A.h p.rev = A.h p := by
  rw [h,h,t.D_swap A.a p.rev,t.D_rev,←t.D_swap A.a p]

theorem determinant (p q : Char R) :
    t.D p q = t.E2 p * A.h q - A.h p * t.E2 q := by
  have a := t.D_fay A.a p q
  rw [t.D_swap q A.a] at a
  have u := A.unitA
  unfold h
  grobner

def coordinates : Frame (Char R) R where
  U p := A.h p * t.E2 p
  V p := t.E2 p ^ 2
  a := A.a
  b := A.b
  va := A.ia ^ 2
  ub := A.id * t.E2 A.a * A.ib
  zero := by rw [A.h_anchor,Semiring.zero_mul]
  left := by have := A.unitA; grobner
  right := by
    have := A.unitA
    have := A.unitB
    have := A.unitD
    rw [h]
    grobner

/-- The part forced by the coefficient of the squared abscissa in each variable. -/
def universal (p q r : Char R) :=
  A.h p^2 * A.h q^2 * t.E2 r^2 +
  A.h q^2 * A.h r^2 * t.E2 p^2 +
  A.h r^2 * A.h p^2 * t.E2 q^2 -
  2*A.h p*A.h q*A.h r*(A.h p*t.E2 q*t.E2 r +
    A.h q*t.E2 p*t.E2 r + A.h r*t.E2 p*t.E2 q)

def rem (p q r : Char R) := t.four p q r - A.universal p q r

def linearTerm (p q : Char R) :=
  2*A.h p*A.h q*(A.h p*t.E2 q+A.h q*t.E2 p) -
    t.E2 (p*q)*A.h (p*q.rev) - A.h (p*q)*t.E2 (p*q.rev)

def constantTerm (p q : Char R) :=
  A.h (p*q)*A.h (p*q.rev) - A.h p^2*A.h q^2

theorem section_formula (p q r : Char R) :
    A.rem p q r =
      A.linearTerm p q * A.coordinates.U r + A.constantTerm p q * A.coordinates.V r := by
  have x := t.D_square p q
  rw [A.determinant p q] at x
  rw [rem,four,A.determinant (p*q) r,A.determinant (p*q.rev) r]
  simp only [coordinates,universal,linearTerm,constantTerm]
  grobner

theorem rem_symmetric : A.coordinates.Symmetric A.rem := by
  constructor
  · intro p q r
    rw [rem,rem,t.four_swap p q r]
    unfold universal
    grobner
  · intro p q r
    rw [rem,rem,t.four_rotate p q r]
    unfold universal
    grobner
  · intro p q
    exact ⟨_,_,A.section_formula p q⟩

def curve : Cubic R := A.coordinates.fit A.rem

theorem kummer (p q r : Char R) :
    t.four p q r = A.universal p q r + A.coordinates.form A.curve p q r := by
  have x : A.rem p q r = A.coordinates.form A.curve p q r :=
    A.coordinates.interpolate A.rem_symmetric p q r
  rw [rem] at x
  grobner

theorem coefficients (p q : Char R) :
    A.linearTerm p q = A.coordinates.slope A.curve p q ∧
    A.constantTerm p q = A.coordinates.offset A.curve p q := by
  have i := A.coordinates.identify
    (c:=A.linearTerm p q-A.coordinates.slope A.curve p q)
    (d:=A.constantTerm p q-A.coordinates.offset A.curve p q)
    (fun r => by
      have x := A.section_formula p q r
      rw [rem,A.kummer,A.coordinates.form_line] at x
      grobner)
  obtain ⟨l,r⟩ := i
  constructor <;> grobner

/-- The curve equation is obtained on the diagonal with no limiting argument. -/
theorem homogeneous_curve (p : Char R) :
    t.E2 (p*p) = 4*A.h p^3*t.E2 p - A.curve.lam*A.h p^2*t.E2 p^2 -
      2*A.curve.mu*A.h p*t.E2 p^3 - A.curve.nu*t.E2 p^4 := by
  have l := (A.coefficients p p).1
  have z : t.E2 trivialChar = 0 := by rw [E2,t.half_zero]; grobner
  simp only [linearTerm,Char.mul_rev,A.h_zero,z,Frame.slope,coordinates] at l
  grobner

theorem homogeneous_double (p : Char R) :
    A.h (p*p) = A.h p^4 + A.curve.mu*A.h p^2*t.E2 p^2 +
      2*A.curve.nu*A.h p*t.E2 p^3 + A.curve.rho*t.E2 p^4 := by
  have c := (A.coefficients p p).2
  simp only [constantTerm,Char.mul_rev,A.h_zero,Frame.offset,coordinates] at c
  grobner

end Anchors
end Trunc
end ECDLP.Tate
