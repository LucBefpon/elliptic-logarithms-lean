import Review.formal.TateKummer
import Review.formal.TateLadder

/-!
# Matching the finite theta chart to Weierstrass arithmetic
The Kummer polynomial determines differential addition, doubling, and the
affine secant abscissa.  Sign is fixed by the odd theta normalization.
-/
namespace ECDLP.Tate
open Lean.Grind
set_option autoImplicit false
variable {R : Type} [CommRing R]

theorem Regular.mul {a b : R} (ha : Regular a) (hb : Regular b) : Regular (a*b) := by
  intro x y e
  rw [Semiring.mul_assoc,Semiring.mul_assoc] at e
  exact hb _ _ (ha _ _ e)

theorem Regular.square {a : R} (ha : Regular a) : Regular (a^2) := by
  rw [show a^2=a*a by grobner]
  exact ha.mul ha

theorem Regular.kill {a x : R} (ha : Regular a) (h : a*x=0) : x=0 :=
  ha _ _ (by rw [h,Semiring.mul_zero])

namespace Cubic
variable (C : Cubic R)

def value (x : R) := 4*x^3 - C.lam*x^2 - 2*C.mu*x - C.nu

def prod (x y : Coordinate R) :=
  x.h^2*y.h^2 + C.mu*x.h*x.e*y.h*y.e +
  C.nu*(x.h*x.e*y.e^2+y.h*y.e*x.e^2) + C.rho*x.e^2*y.e^2

def defect := C.mu^2-C.lam*C.nu-4*C.rho

theorem discriminant (x y : Coordinate R) :
    C.mixed x y ^ 2 - 4*(x.det y)^2*C.prod x y -
      (C.dbl x).e*(C.dbl y).e = C.defect * (x.e*y.e)^2 * (x.det y)^2 := by
  simp only [mixed,Coordinate.det,prod,dbl,norm,defect]
  grobner

theorem compatible {x y z d : Coordinate R} (h : C.Relation x y d z)
    (g : z.h*d.h=C.prod x y) (w : (z.det d)^2=(C.dbl x).e*(C.dbl y).e) :
    C.defect * (x.e*y.e)^2 * (x.det y)^2 = 0 := by
  rw [←C.discriminant,←w,←g,←h.linear,←h.square,Coordinate.det]
  grobner

theorem mixed_affine (x y : Coordinate R) {a b : R} (hx : x.h=a*x.e) (hy : y.h=b*y.e) :
    C.mixed x y = (x.e*y.e)^2 *
      (2*a*b*(a+b)-C.lam*a*b-C.mu*(a+b)-C.nu) := by
  rw [mixed,hx,hy]
  grobner

theorem secant_identity {a b c A B : R} (ha : A^2=C.value a) (hb : B^2=C.value b)
    (h : 2*c*(b-a)^2+A*B=2*a*b*(a+b)-C.lam*a*b-C.mu*(a+b)-C.nu) :
    (4*(a+b+c)-C.lam)*(b-a)^2=(B-A)^2 := by
  have e : A*B=(2*a*b*(a+b)-C.lam*a*b-C.mu*(a+b)-C.nu)-2*c*(b-a)^2 := by
    rw [←h]
    grobner
  rw [show (B-A)^2=B^2+A^2-2*(A*B) by grobner,ha,hb,e]
  clear h ha hb e
  unfold value
  grobner

theorem secant {x y d z : Coordinate R} (h : C.Relation x y d z)
    {a b c A B : R} (hx : x.h=a*x.e) (hy : y.h=b*y.e) (hz : z.h=c*z.e)
    (ha : A^2=C.value a) (hb : B^2=C.value b)
    (rx : Regular x.e) (ry : Regular y.e)
    (gap : z.det d=(x.e*y.e)^2*(A*B)) : (4*(a+b+c)-C.lam)*(b-a)^2=(B-A)^2 := by
  apply C.secant_identity ha hb
  have m := h.linear
  have e := h.square
  have det : x.det y=x.e*y.e*(b-a) := by rw [Coordinate.det,hx,hy]; grobner
  rw [C.mixed_affine x y hx hy,hz] at m
  rw [Coordinate.det,hz] at gap
  rw [det] at e
  apply (rx.mul ry).square
  rw [←m, Semiring.left_distrib,←gap,
    show (x.e*y.e)^2*(2*c*(b-a)^2) = 2*c*(x.e*y.e*(b-a))^2 by grobner,←e]
  clear ha hb m e gap
  grobner

end Cubic
namespace Trunc
variable (t : Trunc R)

theorem square_gap (p q : Char R) :
    t.D (p*q) (p*q.rev) = t.half (p*p)*t.half (q*q) := by
  have a : p*q*(p*q.rev)=p*p := by
    apply Char.ext
    intro i
    simp only [Char.mul_val,Char.rev_val]
    have := q.inv i
    grobner
  have b : p*q*(p*q.rev).rev=q*q := by
    apply Char.ext
    intro i
    simp only [Char.mul_val,Char.rev_val,Int.neg_neg]
    have := p.inv i
    grobner
  rw [D,a,b]

namespace Anchors
variable {t : Trunc R} (A : t.Anchors)

def coord (p : Char R) : Coordinate R := ⟨t.E2 p,A.h p⟩

theorem coord_zero : A.coord trivialChar = Coordinate.zero := by
  apply Coordinate.ext
  · change t.E2 trivialChar = 0
    rw [E2,t.half_zero]
    grobner
  · exact A.h_zero

theorem coord_rev (p : Char R) : A.coord p.rev = A.coord p := by
  apply Coordinate.ext
  · simp only [coord,E2,t.half_odd]; grobner
  · exact A.h_rev p

theorem coord_det (p q : Char R) : (A.coord p).det (A.coord q) = t.D p q :=
  (A.determinant p q).symm

theorem coord_double (p : Char R) :
    A.coord (p*p) = A.curve.dbl (A.coord p) := by
  apply Coordinate.ext
  · simp only [coord,Cubic.dbl,Cubic.norm]
    rw [A.homogeneous_curve]
    grobner
  · exact A.homogeneous_double _

theorem coord_rel (p q : Char R) :
    A.curve.Relation (A.coord p) (A.coord q) (A.coord (p*q.rev)) (A.coord (p*q)) := by
  constructor
  · rw [A.coord_det]
    exact t.D_square p q
  · have l := (A.coefficients p q).1
    simp only [linearTerm,Frame.slope,coordinates] at l
    simp only [coord,Cubic.mixed]
    grobner

theorem coord_prod (p q : Char R) :
    (A.coord (p*q)).h * (A.coord (p*q.rev)).h = A.curve.prod (A.coord p) (A.coord q) := by
  have b := (A.coefficients p q).2
  simp only [constantTerm,Frame.offset,coordinates] at b
  simp only [coord,Cubic.prod]
  grobner

theorem coord_gap (p q : Char R) :
    (A.coord (p*q)).det (A.coord (p*q.rev)) = t.half (p*p)*t.half (q*q) := by
  rw [A.coord_det,t.square_gap]

theorem defect_zero : A.curve.defect=0 := by
  have w : ((A.coord (A.a*A.b)).det (A.coord (A.a*A.b.rev)))^2 =
      (A.curve.dbl (A.coord A.a)).e * (A.curve.dbl (A.coord A.b)).e := by
    rw [A.coord_gap,←A.coord_double,←A.coord_double]
    simp only [coord,E2]
    grobner
  have h := A.curve.compatible (A.coord_rel A.a A.b) (A.coord_prod A.a A.b) w
  rw [A.coord_det] at h
  have a := regular_of_inv A.unitA
  have b := regular_of_inv A.unitB
  have d := regular_of_inv A.unitD
  apply ((a.mul b).square.mul d.square).kill
  change A.curve.defect * (t.E2 A.a*t.E2 A.b)^2 * t.D A.a A.b^2=0 at h
  grobner

def x (p : Char R) (ip : R) := A.h p * ip

end Anchors

def Y (p : Char R) (ip : R) := -t.half (p*p)*ip^2

namespace Anchors
variable {t : Trunc R} (A : t.Anchors)

theorem on_curve (p : Char R) {ip : R} (hp : t.E2 p * ip = 1) :
    (t.Y p ip)^2 = A.curve.value (A.x p ip) := by
  have h := A.homogeneous_curve p
  rw [show t.E2 (p*p) = t.half (p*p)^2 from rfl] at h
  rw [Y,Cubic.value,x]
  grobner

theorem secant (p q : Char R) {ip iq iu : R} (hp : t.E2 p * ip = 1)
    (hq : t.E2 q * iq = 1) (hu : t.E2 (p*q)*iu=1) :
    (4*(A.x p ip+A.x q iq+A.x (p*q) iu)-A.curve.lam)*(A.x q iq-A.x p ip)^2 =
      (t.Y q iq-t.Y p ip)^2 := by
  refine A.curve.secant (A.coord_rel p q) ?_ ?_ ?_ (A.on_curve p hp) (A.on_curve q hq)
    (regular_of_inv hp) (regular_of_inv hq) ?_
  · simp only [coord,x]; grobner
  · simp only [coord,x]; grobner
  · simp only [coord,x]; grobner
  · rw [A.coord_gap]
    simp only [coord,Y]
    grobner

end Anchors
end Trunc
end ECDLP.Tate
