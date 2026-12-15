import Review.formal.TateChart

/-!
# Affine change of abscissa and homogeneous scaling
A coordinate change x ↦ s x + t uses r = s⁻¹ on the denominator.  This
ensures the distinguished origin remains [1:0] in (h,e) order.
-/
namespace ECDLP.Tate
open Lean.Grind
set_option autoImplicit false
variable {R : Type} [CommRing R]

namespace Coordinate
variable (x : Coordinate R)

/-- New coordinates (e',h') = (r e,h+t r e). -/
def change (r t : R) : Coordinate R := ⟨r*x.e, x.h+t*r*x.e⟩

theorem change_zero (r t : R) : (zero : Coordinate R).change r t = zero := by
  apply ext <;> simp only [zero,change] <;> grobner

theorem change_det (r t : R) (y : Coordinate R) :
    (x.change r t).det (y.change r t) = r*x.det y := by
  simp only [change,det]
  grobner

theorem change_affine {s r a : R} (t : R) (inv : s*r=1) (hx : x.h=a*x.e) :
    (x.change r t).h=(s*a+t)*(x.change r t).e := by
  simp only [change,hx]
  grobner

theorem scale_zero : (zero : Coordinate R).scale 1 = zero := by
  apply ext <;> simp only [zero,scale] <;> grobner

theorem scale_affine {a : R} (k : R) (hx : x.h=a*x.e) :
    (x.scale k).h=a*(x.scale k).e := by
  simp only [scale,hx]
  grobner

end Coordinate
namespace Cubic
variable (C : Cubic R)

def change (s t : R) : Cubic R :=
  ⟨C.lam*s+12*t, C.mu*s^2-C.lam*s*t-6*t^2,
    C.nu*s^3-2*C.mu*s^2*t+C.lam*s*t^2+4*t^3,
    C.rho*s^4-3*C.nu*s^3*t+3*C.mu*s^2*t^2-C.lam*s*t^3-3*t^4⟩

theorem change_value (s t a : R) :
    (C.change s t).value (s*a+t) = s^3*C.value a := by
  simp only [change,value]
  grobner

theorem change_defect (s t : R) : (C.change s t).defect=s^4*C.defect := by
  simp only [defect,change]
  grobner

theorem change_dbl (x : Coordinate R) {s r : R} (t : R) (inv : s*r=1) :
    (C.change s t).dbl (x.change r t) = (C.dbl x).change r t := by
  apply Coordinate.ext <;> simp only [dbl,norm,Coordinate.change,change] <;> grobner

theorem change_mixed (x y : Coordinate R) {s r : R} (t : R) (inv : s*r=1) :
    (C.change s t).mixed (x.change r t) (y.change r t) =
      r*C.mixed x y + 2*t*r^2*(x.det y)^2 := by
  simp only [change,mixed,Coordinate.change,Coordinate.det]
  grobner

theorem change_secant {s t k a b c A B : R} (hk : k^2=s^3)
    (h : (4*(a+b+c)-C.lam)*(b-a)^2=(B-A)^2) :
    (4*((s*a+t)+(s*b+t)+(s*c+t))-(C.change s t).lam)*((s*b+t)-(s*a+t))^2 =
      (k*B-k*A)^2 := by
  calc
    _ = s^3 * ((4*(a+b+c)-C.lam)*(b-a)^2) := by simp only [change]; grobner
    _ = _ := by rw [h,←hk]; grobner

theorem scale_dbl (x : Coordinate R) (s : R) :
    C.dbl (x.scale s) = (C.dbl x).scale (s^4) := by
  apply Coordinate.ext <;> simp only [dbl,norm,Coordinate.scale] <;> grobner

theorem scale_mixed (x y : Coordinate R) (a b : R) :
    C.mixed (x.scale a) (y.scale b) = a^2*b^2*C.mixed x y := by
  simp only [mixed,Coordinate.scale]
  grobner

namespace Relation
variable {C : Cubic R} {x y d z : Coordinate R} (h : C.Relation x y d z)
include h

theorem change {s r : R} (t : R) (inv : s*r=1) :
    (C.change s t).Relation (x.change r t) (y.change r t) (d.change r t) (z.change r t) := by
  have a := h.square
  have b := h.linear
  constructor
  · rw [Coordinate.change_det]
    simp only [Coordinate.change]
    grobner
  · rw [C.change_mixed x y t inv]
    simp only [Coordinate.change]
    grobner

theorem scale {a b c f : R} (hscale : f*c=a^2*b^2) :
    C.Relation (x.scale a) (y.scale b) (d.scale c) (z.scale f) := by
  have p := h.square
  have q := h.linear
  constructor
  · rw [Coordinate.det_scale]
    simp only [Coordinate.scale]
    grobner
  · rw [C.scale_mixed]
    simp only [Coordinate.scale]
    grobner

end Relation
end Cubic
end ECDLP.Tate
