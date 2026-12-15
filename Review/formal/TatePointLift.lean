import Review.formal.TateNode

/-!
# The individual point inversions
For each starting unit h, solve the homogeneous abscissa equation for
h+V. The initial derivative is certified by reducing t to zero and
retaining the dual-number part of the outer argument.
-/
namespace ECDLP.Tate.Path.Stage
set_option autoImplicit false
noncomputable section
variable {K : Type} [Field K] {H : Nat} (p : Stage K H) (a : Node K) (x : K)

def pointEquation : Jet (Jet K H) H :=
  (p.a.map Jet.C).h (a.perturb H) +
    (Jet.C p.z-Jet.C (a.abscissa H p.i x))*Jet.C p.r*(p.t.map Jet.C).E2 (a.perturb H)

theorem point_linear :
    initial p.positive (p.pointEquation a x)=Jet.X*Jet.C (-a.b⁻¹*a.deriv) := by
  let b := (p.a.map Jet.C).map (initial p.positive)
  have j : ((p.t.map Jet.C).map (initial p.positive)).q=0 := by
    rw [←Trunc.map_q,←Trunc.map_q,initial_C,p.origin,map_zero]
  have m : b.curve.lam=Jet.C (Jet.const p.a.curve.lam) := by
    unfold b
    rw [←Trunc.Anchors.map_curve,←Trunc.Anchors.map_curve]
    exact initial_C _ _
  have t := b.at_node (twelve_map p.u Jet.C) j
    ((a.perturb H).map (initial p.positive)) (Jet.C (a.start p.i))
  rw [pointEquation,map_add,map_mul,map_mul,map_sub,initial_C,initial_C,initial_C,
    p.r_const,map_one,mul_one,p.z_const,a.x_const,map_mul,map_neg,
    Trunc.Anchors.map_h,Trunc.map_E2,←m]
  exact t.trans (a.initial_x _ (a.perturb_initial _) _)

theorem point_simple : Simple (p.pointEquation a x) :=
  simple p.positive (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero a.b_ne))
    (a.deriv_ne (Cubic.two_unit p.u).ne_zero)) (p.point_linear a x)

def U := (a.perturb H).map (p.point_simple a x).substitution

theorem U_one : p.U a x 1 = Jet.C a.h + argument (p.pointEquation a x) := by
  rw [U,←Char.map_val,a.perturb_one,map_add,Simple.sub_C,Simple.sub_X]

theorem U_const : Jet.const (p.U a x 1)=a.h := by
  rw [p.U_one,map_add,Jet.const_C,(p.point_simple a x).zero,add_zero]

theorem point_matched :
    p.a.h (p.U a x)+p.z*p.r*p.t.E2 (p.U a x)=
      a.abscissa H p.i x*(p.r*p.t.E2 (p.U a x)) := by
  let f := (p.point_simple a x).substitution
  have h : ∀ y : Jet K H, f (Jet.C y)=y := (p.point_simple a x).sub_C
  have e : f ((p.a.map Jet.C).h (a.perturb H) +
      (Jet.C p.z-Jet.C (a.abscissa H p.i x))*Jet.C p.r*(p.t.map Jet.C).E2 (a.perturb H))=0 :=
    (p.point_simple a x).solved
  rw [map_add,map_mul,map_mul,map_sub,h,h,h,p.a.h_back Jet.C f h,Trunc.map_E2,
    Trunc.map_back _ _ _ h] at e
  change p.a.h (p.U a x)+(p.z-a.abscissa H p.i x)*p.r*p.t.E2 (p.U a x)=0 at e
  linear_combination e

theorem U_unit : IsUnit (p.t.E2 (p.U a x)) := by
  apply Trunc.E2_unit
  apply Jet.unit
  rw [map_sub,map_one,show (2:Int)=1+1 by rfl,Char.add,map_mul,p.U_const]
  apply isUnit_iff_ne_zero.mpr
  intro e
  apply a.fourth
  grobner

end
end ECDLP.Tate.Path.Stage
