import Review.formal.TateJetCurve
import Review.formal.TateAux

/-!
# Integral normalized cubic coefficients for deformation

A and B below equal −48 times and 864 times the two short-model
coefficients, respectively. They are integral polynomials, initialized at
one. No calculation of a fractional invariant is needed.
-/
namespace ECDLP.Tate
set_option autoImplicit false
variable {R S : Type} [CommRing R] [CommRing S]
namespace Cubic

def A (C : Cubic R) := 24*C.mu+C.lam^2
def B (C : Cubic R) := -216*C.nu-36*C.mu*C.lam-C.lam^3

theorem A_change (C : Cubic R) (s z : R) : (C.change s z).A=s^2*C.A := by
  simp only [A,change]
  ring

theorem B_change (C : Cubic R) (s z : R) : (C.change s z).B=s^3*C.B := by
  simp only [B,change]
  ring

theorem A_map (C : Cubic R) (f : R →+* S) : f C.A=(C.map f).A := by
  simp [A,map,map_ofNat]

theorem B_map (C : Cubic R) (f : R →+* S) : f C.B=(C.map f).B := by
  simp [B,map,map_ofNat]

theorem four_unit {i : R} (h : 12*i=1) : IsUnit (4:R) :=
  IsUnit.of_mul_eq_one (3*i) (by linear_combination h)

theorem two_unit {i : R} (h : 12*i=1) : IsUnit (2:R) :=
  IsUnit.of_mul_eq_one (6*i) (by linear_combination h)

theorem eq_of_profile {C D : Cubic R} {i : R} (h : 12*i=1) (l : C.lam=D.lam)
    (a : C.A=D.A) (b : C.B=D.B) (e : C.defect=0) (f : D.defect=0) : C=D := by
  have u : IsUnit (24:R) := IsUnit.of_mul_eq_one (6*i^2) (by grobner)
  have v : IsUnit (216:R) := IsUnit.of_mul_eq_one (8*i^3) (by grobner)
  have m : C.mu=D.mu := by
    apply u.mul_left_cancel
    simp only [A,l] at a
    exact add_right_cancel a
  have n : C.nu=D.nu := by
    apply v.mul_left_cancel
    simp only [B,l,m] at b
    linear_combination -b
  have r : C.rho=D.rho := by
    apply (four_unit h).mul_left_cancel
    simp only [defect,l,m,n] at e f
    linear_combination f-e
  cases C
  cases D
  congr

def shift (C D : Cubic R) (i s : R) := i*(D.lam-s*C.lam)

theorem change_eq {C D : Cubic R} {i s : R} (h : 12*i=1) (a : D.A=s^2*C.A)
    (b : D.B=s^3*C.B) (e : C.defect=0) (f : D.defect=0) :
    D=C.change s (C.shift D i s) := by
  refine eq_of_profile h ?_ ?_ ?_ f ?_
  · simp only [change,shift]
    grobner
  · rw [A_change,a]
  · rw [B_change,b]
  · rw [change_defect,e,mul_zero]

/-- Recover the abscissa scale from the cross-multiplied scalar equation. -/
theorem recover_scale {a b u v s : R} (ha : IsUnit a) (hb : IsUnit b)
    (hu : IsUnit u) (eq : a^3*v^2-b^2*u^3=0)
    (ratio : s*(u*b)=v*a) : u=s^2*a ∧ v=s^3*b := by
  have e := sub_eq_zero.mp eq
  have x : u=s^2*a := by
    apply ((hu.mul hb).pow 2).mul_right_cancel
    calc
      _ = b^2*u^3 := by ring
      _ = _ := by rw [←e,show s^2*a*(u*b)^2=(s*(u*b))^2*a by ring,ratio]; ring
  refine ⟨x,?_⟩
  apply ha.mul_right_cancel
  rw [←ratio,x]
  ring

end Cubic
namespace Curve
open WeierstrassCurve

theorem defect (W : Affine R) : (cubic W).defect=0 := by
  simp only [Cubic.defect,cubic,b₂,b₄,b₆,b₈]
  ring

theorem map_cubic (W : Affine R) (f : R →+* S) : (cubic W).map f=cubic (W.map f) := by
  simp [Cubic.map,cubic,b₂,b₄,b₆,b₈,map_ofNat]

end Curve

namespace Trunc.Anchors
variable {t : Trunc R} (a : t.Anchors)

theorem profiles (two : IsUnit (2:R)) (j : t.q^2=0) :
    a.curve.A=1+240*t.q ∧ a.curve.B=1-504*t.q := by
  have h := a.curve_jet j two
  have f := congrArg Cubic.A h
  have g := congrArg Cubic.B h
  rw [Cubic.A_change,one_pow,one_mul] at f
  rw [Cubic.B_change,one_pow,one_mul] at g
  rw [f,g]
  simp only [Cubic.A,Cubic.B,nodal]
  constructor <;> ring

theorem shift_zero {i : R} (u : 12*i=1) (j : t.q=0) :
    -i*a.curve.lam=a.jetShift+i := a.short_shift (by rw [j]; ring) u
end Trunc.Anchors
end ECDLP.Tate
