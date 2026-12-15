import Review.formal.TatePointLift

/-!
# Generalized ordinates on the two branches
The value 2y+a₁x+a₃ is a unit. Inversion of the multiplicative argument
reverses this value and fixes the abscissa. No square-root choices per
coefficient are required.
-/
namespace ECDLP.Tate
set_option autoImplicit false
noncomputable section
open WeierstrassCurve
variable {R K : Type} [CommRing R] [Field K] {H : Nat}

theorem Curve.equation_of_value (W : Affine R) {x y : R} (four : IsUnit (4:R))
    (e : (2*y+W.a₁*x+W.a₃)^2=(Curve.cubic W).value x) : W.Equation x y := by
  rw [W.equation_iff]
  apply four.mul_left_cancel
  simp only [Curve.cubic,Cubic.value,b₂,b₄,b₆] at e
  linear_combination e

namespace Path.Stage
variable (p : Stage K H) (a : Node K) (x : K)

def arg (sign : Bool) := if sign then p.U a x else (p.U a x).rev

def T (sign : Bool) := p.k*p.t.Y (p.arg a x sign) (inv (p.t.E2 (p.U a x)))

def Y (sign : Bool) :=
  6*Jet.C p.i*(p.T a x sign-p.target.a₁*a.abscissa H p.i x-p.target.a₃)

variable (sign : Bool)

theorem arg_e : p.t.E2 (p.arg a x sign)=p.t.E2 (p.U a x) := by
  cases sign <;> simp [arg,Trunc.E2,Trunc.half_odd]

theorem arg_h : p.a.h (p.arg a x sign)=p.a.h (p.U a x) := by
  cases sign <;> simp [arg,Trunc.Anchors.h_rev]

theorem arg_x : p.a.h (p.arg a x sign)+p.z*p.r*p.t.E2 (p.arg a x sign)=
      a.abscissa H p.i x*(p.r*p.t.E2 (p.arg a x sign)) := by
  rw [p.arg_h,p.arg_e,p.point_matched]

theorem affine_x :
    p.s*p.a.x (p.U a x) (inv (p.t.E2 (p.U a x)))+p.z=a.abscissa H p.i x := by
  have s := p.sr
  have e := inv_eq _ (p.U_unit a x)
  have m := p.point_matched a x
  apply ((IsUnit.of_mul_eq_one p.s (show p.r*p.s=1 by rw [mul_comm,s])).mul
    (p.U_unit a x)).mul_right_cancel
  rw [←m,Trunc.Anchors.x]
  grobner

theorem T_neg : p.T a x false= -p.T a x true := by
  simp only [T,arg,Bool.false_eq_true,ite_false,ite_true,Trunc.Y,←Char.rev_mul,Trunc.half_odd]
  ring

theorem Y_value : 2*p.Y a x sign+p.target.a₁*a.abscissa H p.i x+p.target.a₃=p.T a x sign := by
  have i : 12*Jet.C p.i=(1:Jet K H) := twelve_map p.u Jet.C
  unfold Y
  grobner

theorem T_unit : IsUnit (p.T a x sign) := by
  have hk : IsUnit p.k := by apply Jet.unit; rw [p.k_const]; exact isUnit_one
  have h : IsUnit (p.t.half (p.U a x*p.U a x)) := by
    apply Trunc.half_unit
    apply Jet.unit
    rw [map_sub,map_one,Char.mul_val,show (2:Int)=1+1 by rfl,Char.add,map_mul,map_mul,p.U_const]
    apply isUnit_iff_ne_zero.mpr
    intro e
    apply a.fourth
    grobner
  have i : IsUnit (inv (p.t.E2 (p.U a x))) :=
    IsUnit.of_mul_eq_one _ (by rw [mul_comm,inv_eq _ (p.U_unit _ _)])
  have b : IsUnit (p.T a x true) := hk.mul (h.neg.mul (i.pow _))
  cases sign
  · rw [p.T_neg]; exact b.neg
  · exact b

theorem arg_y :
    (2*p.Y a x sign+p.target.a₁*a.abscissa H p.i x+p.target.a₃)*p.t.E2 (p.arg a x sign)^2 =
      -p.k*p.t.half (p.arg a x sign*p.arg a x sign) := by
  have e := inv_eq _ (p.U_unit a x)
  rw [p.Y_value,p.arg_e,T,Trunc.Y]
  grobner

theorem equation_on : p.target.Equation (a.abscissa H p.i x) (p.Y a x sign) := by
  apply Curve.equation_of_value _ (Cubic.four_unit (twelve_map p.u Jet.C))
  have s : p.T a x sign^2=p.T a x true^2 := by
    cases sign
    · rw [p.T_neg,neg_sq]
    · rfl
  rw [p.Y_value,s,p.matched,←p.affine_x,Cubic.change_value,T,mul_pow,p.k_square]
  exact congrArg (p.s^3 * ·) (p.a.on_curve _ (inv_eq _ (p.U_unit a x)))

end Path.Stage
end
end ECDLP.Tate
