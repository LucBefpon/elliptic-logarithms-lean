import Review.formal.TateNome

/-!
# Exact scale, translation, and ordinate multiplier
The abscissa scale is a quotient of units with constant term one.
Only the ordinate multiplier uses an extra inversion, again with simple
root and constant-depth scalar coefficient access.
-/
namespace ECDLP.Tate.Path.Stage
set_option autoImplicit false
noncomputable section
variable {K : Type} [Field K] {H : Nat} (p : Stage K H)

def denominator := (Curve.cubic p.target).A*p.a.curve.B

def s := (Curve.cubic p.target).B*p.a.curve.A * inv p.denominator

def r := inv p.s

def z := p.a.curve.shift (Curve.cubic p.target) (Jet.C p.i) p.s

theorem den_const : Jet.const p.denominator=1 := by
  rw [denominator,map_mul,p.target_AB.1,p.a_AB.2,one_mul]

theorem s_const : Jet.const p.s=1 := by
  rw [s,map_mul,map_mul,p.target_AB.2,p.a_AB.1,const_inv p.den_const,one_mul,one_mul]

theorem r_const : Jet.const p.r=1 := const_inv p.s_const

theorem unit_s : IsUnit p.s := by apply Jet.unit; rw [p.s_const]; exact isUnit_one

theorem sr : p.s*p.r=1 := inv_eq _ p.unit_s

theorem scales :
    (Curve.cubic p.target).A=p.s^2*p.a.curve.A ∧
    (Curve.cubic p.target).B=p.s^3*p.a.curve.B := by
  apply Cubic.recover_scale _ _ _ p.response
  · have u : IsUnit p.denominator := by apply Jet.unit; rw [p.den_const]; exact isUnit_one
    change p.s*p.denominator=_
    rw [s,mul_assoc,mul_comm (inv _),inv_eq _ u,mul_one]
  · apply Jet.unit; rw [p.a_AB.1]; exact isUnit_one
  · apply Jet.unit; rw [p.a_AB.2]; exact isUnit_one
  · apply Jet.unit; rw [p.target_AB.1]; exact isUnit_one

theorem matched : Curve.cubic p.target=p.a.curve.change p.s p.z :=
  Cubic.change_eq (twelve_map p.u Jet.C) p.scales.1 p.scales.2 p.a.defect_zero (Curve.defect _)

def squareEquation : Jet (Jet K H) H := (1+Jet.X)^2-Jet.C (p.s^3)

theorem square_simple : Simple p.squareEquation := by
  apply simple p.positive (Cubic.two_unit p.u).ne_zero
  have x : (Jet.X:Jet K 1)^2=0 := Jet.X_pow
  rw [squareEquation,map_sub,map_pow,map_add,map_one,initial_X,initial_C,map_pow,
    p.s_const,one_pow,map_one,map_ofNat]
  grobner

def k := 1+argument p.squareEquation

theorem k_const : Jet.const p.k=1 := by rw [k,map_add,map_one,p.square_simple.zero,add_zero]

theorem k_square : p.k^2=p.s^3 := by
  have e : p.square_simple.substitution ((1+Jet.X)^2-Jet.C (p.s^3))=0 :=
    p.square_simple.solved
  rw [map_sub,map_pow,map_add,map_one,Simple.sub_X,Simple.sub_C] at e
  exact sub_eq_zero.mp e

theorem target_lam : Jet.const (Curve.cubic p.target).lam=0 := curve_lam _ _

theorem z_const : Jet.const p.z= -(p.i)*Jet.const p.a.curve.lam := by
  rw [z,Cubic.shift,map_mul,Jet.const_C,map_sub,map_mul,p.s_const,p.target_lam]
  ring

end
end ECDLP.Tate.Path.Stage
