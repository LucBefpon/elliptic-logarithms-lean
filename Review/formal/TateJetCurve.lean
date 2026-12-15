import Review.formal.TateJet
import Mathlib.Tactic.LinearCombination

/-!
# Recovering the initial Tate cubic by two doubling evaluations
Two ordinary anchors determine all four coefficients when two is a unit.
This computes the constant and linear terms of the short cubic without
using analytic theta formulas, polynomial interpolation at a third point,
or division by a potentially nonunit ordinate.
-/
namespace ECDLP.Tate
set_option autoImplicit false
variable {R : Type} [CommRing R]

namespace Cubic
variable {C D : Cubic R}

private theorem eval_diff {p : Coordinate R} {a : R} (h : C.dbl p=D.dbl p)
    (unit : IsUnit p.e) (e : p.h=a*p.e) :
    (C.lam-D.lam)*a^2+2*(C.mu-D.mu)*a+(C.nu-D.nu)=0 ∧
    (C.mu-D.mu)*a^2+2*(C.nu-D.nu)*a+(C.rho-D.rho)=0 := by
  have left := congrArg Coordinate.e h
  have right := congrArg Coordinate.h h
  simp only [dbl,norm,e] at left right
  constructor
  · apply (unit.pow 4).mul_right_cancel
    linear_combination -left
  · apply (unit.pow 4).mul_right_cancel
    linear_combination right

private theorem two_roots {a b u v w : R} (unit : IsUnit (b-a))
    (p : u*a^2+2*v*a+w=0) (q : u*b^2+2*v*b+w=0) :
    u*(a+b)+2*v=0 ∧ w=u*a*b := by
  have h : u*(a+b)+2*v=0 := by
    apply unit.mul_right_cancel
    linear_combination q-p
  exact ⟨h,by linear_combination p-a*h⟩

private theorem root_pair {a b u v w z : R} (two : IsUnit (2:R)) (unit : IsUnit (b-a))
    (p : u*a^2+2*v*a+w=0) (q : u*b^2+2*v*b+w=0)
    (r : v*a^2+2*w*a+z=0) (s : v*b^2+2*w*b+z=0) :
    u=0 ∧ v=0 ∧ w=0 ∧ z=0 := by
  obtain ⟨m,n⟩ := two_roots unit p q
  have t := (two_roots unit r s).1
  have eu : u=0 := by
    apply (unit.pow 2).mul_right_cancel
    linear_combination (a+b)*m-2*t+4*n
  have ev : v=0 := by
    apply two.mul_left_cancel
    rw [eu,zero_mul,zero_add] at m
    rw [m,mul_zero]
  have ew : w=0 := by rw [n,eu,zero_mul,zero_mul]
  exact ⟨eu,ev,ew,by simpa [ev,ew] using r⟩

theorem of_doubles (two : IsUnit (2:R)) {p q : Coordinate R} {ip iq id : R}
    (hp : p.e*ip=1) (hq : q.e*iq=1) (hd : p.det q*id=1)
    (a : C.dbl p=D.dbl p) (b : C.dbl q=D.dbl q) : C=D := by
  have u := eval_diff (a:=p.h*ip) a (IsUnit.of_mul_eq_one _ hp) (by grobner)
  have v := eval_diff (a:=q.h*iq) b (IsUnit.of_mul_eq_one _ hq) (by grobner)
  have gap : IsUnit (q.h*iq-p.h*ip) := by
    apply IsUnit.of_mul_eq_one (p.e*q.e*id)
    calc
      _ = ((p.e*q.h)*(q.e*iq)-(p.h*q.e)*(p.e*ip))*id := by ring
      _ = _ := by rw [hp,hq,mul_one,mul_one]; exact hd
  obtain ⟨a1,a2,a3,a4⟩ := root_pair two gap u.1 v.1 u.2 v.2
  cases C
  cases D
  simp only [sub_eq_zero] at a1 a2 a3 a4
  congr

theorem compose (C : Cubic R) (s z r t : R) :
    (C.change s z).change r t=C.change (r*s) (r*z+t) := by
  simp only [change,mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩

/-- Input i is an inverse of twelve. -/
def short (C : Cubic R) (i : R) := C.change 1 (-i*C.lam)

def shortA (C : Cubic R) (i : R) := -6*i*(C.short i).mu

def shortB (C : Cubic R) (i : R) := -3*i*(C.short i).nu

end Cubic

namespace Trunc.Anchors
variable {t : Trunc R} (A : t.Anchors) (j : t.q^2=0)
include j

theorem curve_jet (two : IsUnit (2:R)) : A.curve.change 1 A.jetShift=nodal t.q := by
  have h (p : Char R) :
      (A.curve.change 1 A.jetShift).dbl ((A.coord p).change 1 A.jetShift) =
      (nodal t.q).dbl ((A.coord p).change 1 A.jetShift) := by
    rw [Cubic.change_dbl _ _ _ (one_mul 1),←A.coord_double,A.coord_jet j,
      A.coord_jet j,dbl_jet j,Char.b_double]
  apply Cubic.of_doubles two (ip:=A.ia) (iq:=A.ib) (id:=A.id) _ _ _ (h A.a) (h A.b)
  · simpa only [Coordinate.change,one_mul,coord] using A.unitA
  · simpa only [Coordinate.change,one_mul,coord] using A.unitB
  · rw [Coordinate.change_det,A.coord_det,one_mul,A.unitD]

variable {i : R} (u : 12*i=1)
include u

theorem short_shift : -i*A.curve.lam=A.jetShift+i := by
  have two : IsUnit (2:R) := IsUnit.of_mul_eq_one (6*i) (by linear_combination u)
  have h := congrArg Cubic.lam (A.curve_jet j two)
  simp only [Cubic.change,nodal] at h
  grobner

theorem short_jet : A.curve.short i=(nodal t.q).change 1 i := by
  have two : IsUnit (2:R) := IsUnit.of_mul_eq_one (6*i) (by linear_combination u)
  rw [←A.curve_jet j two,Cubic.compose,one_mul,one_mul,Cubic.short,A.short_shift j u]

theorem short_coefficients :
    (A.curve.short i).lam=0 ∧ 48*A.curve.shortA i= -1-240*t.q ∧
      864*A.curve.shortB i=1-504*t.q := by
  unfold Cubic.shortA Cubic.shortB
  rw [A.short_jet j u]
  simp only [Cubic.change,nodal]
  exact ⟨by grobner,by grobner,by grobner⟩

theorem short_abscissa (p : Char R) {ip ib : R} (hp : t.E2 p*ip=1) (hb : p.b*ib=1) :
    A.x p ip-i*A.curve.lam=i+ib+t.q*p.b := by
  have h := congrArg Coordinate.h (A.coord_jet j p)
  simp only [Coordinate.change,coord,mul_one] at h
  have e : (jet t.q p.b).h=(ib+t.q*p.b)*t.E2 p := by
    rw [t.E2_jet j]
    simp only [jet]
    grobner
  rw [e] at h
  have sh := A.short_shift j u
  unfold x
  grobner
end Trunc.Anchors
end ECDLP.Tate
