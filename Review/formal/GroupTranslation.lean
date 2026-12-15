import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Tactic.Ring

/-!
Coordinate translations induce injections of point groups. A specialization
below completes the square and removes the quadratic term in characteristic
greater than three.
-/
namespace ECDLP.GroupReduction
open WeierstrassCurve WeierstrassCurve.Affine

structure Translation (K : Type*) where
  r : K
  s : K
  t : K

namespace Translation
variable {K : Type*} [Field K] (c : Translation K) (W : Affine K)

def change : VariableChange K := ⟨1,c.r,c.s,c.t⟩
def target : Affine K := c.change • W
def y (x v : K) : K := v - c.s*(x-c.r) - c.t

instance [W.IsElliptic] : (c.target W).IsElliptic :=
  inferInstanceAs (c.change • W).IsElliptic

lemma equation {x v : K} (h : W.Equation x v) :
    (c.target W).Equation (x-c.r) (c.y x v) := by
  rw [equation_iff'] at h ⊢
  simp only [target, change, y, variableChange_def, inv_one, Units.val_one]
  linear_combination h

lemma negY (x v : K) :
    (c.target W).negY (x-c.r) (c.y x v) = c.y x (W.negY x v) := by
  simp only [target, change, y, Affine.negY, variableChange_def, inv_one, Units.val_one]
  ring

lemma addX (x u m : K) : (c.target W).addX (x-c.r) (u-c.r) (m-c.s) =
    W.addX x u m - c.r := by
  simp only [target, change, Affine.addX, variableChange_def, inv_one, Units.val_one]
  ring

lemma addY (x u v m : K) :
    (c.target W).addY (x-c.r) (u-c.r) (c.y x v) (m-c.s) =
      c.y (W.addX x u m) (W.addY x u v m) := by
  simp only [Affine.addY, Affine.negAddY, c.addX]
  simp only [target, change, y, Affine.negY, variableChange_def, inv_one, Units.val_one]
  ring

lemma tangent_numerator (x v : K) :
    3*(x-c.r)^2 + 2*(c.target W).a₂*(x-c.r) + (c.target W).a₄ -
      (c.target W).a₁*c.y x v =
    3*x^2 + 2*W.a₂*x + W.a₄ - W.a₁*v - c.s*(v-W.negY x v) := by
  simp only [target, change, y, Affine.negY, variableChange_def, inv_one, Units.val_one]
  ring

variable {W}
lemma nonvertical {x u v w : K} (h : ¬(x=u ∧ v=W.negY u w)) :
    ¬(x-c.r=u-c.r ∧ c.y x v = (c.target W).negY (u-c.r) (c.y u w)) := by
  rintro ⟨e,g⟩
  have eq := sub_left_inj.mp e
  rw [eq, c.negY] at g
  exact h ⟨eq,sub_left_inj.mp (sub_left_inj.mp g)⟩

variable [DecidableEq K]

lemma slope {x u v w : K} (a : W.Equation x v) (b : W.Equation u w)
    (h : ¬(x=u ∧ v=W.negY u w)) :
    (c.target W).slope (x-c.r) (u-c.r) (c.y x v) (c.y u w) =
      W.slope x u v w - c.s := by
  by_cases e : x=u
  · subst u
    have n : v ≠ W.negY x w := fun bad => h ⟨rfl,bad⟩
    have same := (Y_eq_of_X_eq a b rfl).resolve_right n
    subst w
    have ne : c.y x v ≠ (c.target W).negY (x-c.r) (c.y x v) :=
      fun bad => c.nonvertical h ⟨rfl,bad⟩
    rw [slope_of_Y_ne rfl ne, slope_of_Y_ne rfl n, c.tangent_numerator,
      c.negY, show c.y x v - c.y x (W.negY x v) = v - W.negY x v by unfold y; ring,
      sub_div, mul_div_cancel_right₀ _ (sub_ne_zero.mpr n)]
  · have ne : x-c.r ≠ u-c.r := fun eq => e (sub_left_inj.mp eq)
    rw [slope_of_X_ne ne, slope_of_X_ne e, sub_sub_sub_cancel_right,
      show c.y x v - c.y u w = (v-w)-c.s*(x-u) by unfold y; ring,
      sub_div, mul_div_cancel_right₀ _ (sub_ne_zero.mpr e)]

variable [W.IsElliptic]

omit [DecidableEq K] in
def send : W.Point → (c.target W).Point
  | .zero => .zero
  | .some x v h => .some (x-c.r) (c.y x v) (equation_iff_nonsingular.mp (c.equation W h.left))

omit [DecidableEq K] in
lemma injective : Function.Injective (c.send (W:=W)) := by
  rintro (_|⟨x,v,a⟩) (_|⟨u,w,b⟩) e
  · rfl
  · contradiction
  · contradiction
  · obtain ⟨ex,ey⟩ := Point.some.inj e
    have eq := sub_left_inj.mp ex
    subst u
    have f : v=w := sub_left_inj.mp (sub_left_inj.mp ey)
    subst w
    rfl

lemma send_add (P Q : W.Point) : c.send (P+Q) = c.send P + c.send Q := by
  match P,Q with
  | 0, _ => rw [zero_add]; exact (zero_add _).symm
  | _, 0 => rw [add_zero]; exact (add_zero _).symm
  | .some x v a, .some u w b =>
    by_cases hit : x=u ∧ v=W.negY u w
    · rw [Point.add_of_Y_eq hit.1 hit.2, send, send]
      exact (Point.add_of_Y_eq (by rw [hit.1]) (by rw [c.negY, hit.1, hit.2])).symm
    · rw [Point.add_some hit, send, send, send, Point.add_some (c.nonvertical hit)]
      rw [Point.some.injEq, c.slope a.left b.left hit, c.addX, c.addY]
      exact ⟨rfl,rfl⟩

def hom : W.Point →+ (c.target W).Point where
  toFun := c.send
  map_zero' := rfl
  map_add' := c.send_add

end Translation
end ECDLP.GroupReduction
