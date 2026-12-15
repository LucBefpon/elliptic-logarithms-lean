import Review.formal.TateCurve

/-!
# Sum, product and signed difference of the two abscissas
These are proved for actual points, including tangent and infinity cases.
-/
namespace ECDLP.Tate.Curve
set_option autoImplicit false
open WeierstrassCurve WeierstrassCurve.Affine
variable {K : Type} [Field K] [DecidableEq K] {W : Affine K}

def factor (P Q : W.Point) :=
  if (coords P).det (coords Q)=0 then
    (if (coords P).e=0 then 1 else -ordinate P)
  else (coords P).det (coords Q)

structure Pair (P Q : W.Point) : Prop where
  linear : factor P Q ^ 2 *
     ((coords (P+Q)).h*(coords (P-Q)).e+(coords (P+Q)).e*(coords (P-Q)).h) =
       (cubic W).mixed (coords P) (coords Q)
  product : factor P Q ^ 2 * ((coords (P+Q)).h*(coords (P-Q)).h) =
       (cubic W).prod (coords P) (coords Q)
  gap : (coords (P+Q)).det (coords (P-Q)) * factor P Q ^ 2 = ordinate P * ordinate Q

theorem factor_neg (P Q : W.Point) : factor P (-Q)=factor P Q := by
  rw [factor,factor,coords_neg]

theorem Pair.flip {P Q : W.Point} (h : Pair P Q) : Pair P (-Q) := by
  constructor
  · rw [factor_neg,←sub_eq_add_neg,sub_neg_eq_add,coords_neg,←h.linear]
    ring
  · rw [factor_neg,←sub_eq_add_neg,sub_neg_eq_add,coords_neg,←h.product]
    ring
  · rw [factor_neg,←sub_eq_add_neg,sub_neg_eq_add,ordinate_neg,mul_neg,←h.gap]
    unfold Coordinate.det
    ring

omit [DecidableEq K] in
theorem ordinate_zero : ordinate (0 : W.Point)=0 := rfl

theorem zero_right (P : W.Point) : Pair P 0 := by
  match P with
  | 0 =>
    constructor <;> simp [factor,coords_zero,Coordinate.det,Coordinate.zero,ordinate,
      Cubic.mixed,Cubic.prod]
  | .some x y h =>
    constructor <;> simp [factor,ordinate_zero,coords_zero,coords_some,affine,Coordinate.det,Coordinate.zero,
      Cubic.mixed,Cubic.prod] <;> ring

theorem zero_left (Q : W.Point) : Pair 0 Q := by
  match Q with
  | 0 => exact zero_right _
  | .some x y h =>
    constructor <;> simp [factor,ordinate_zero,coords_zero,coords_some,affine,Coordinate.det,
      Coordinate.zero,Cubic.mixed,Cubic.prod] <;> ring

theorem same {x y : K} (h : W.Nonsingular x y)
    (hz : Point.some x y h + Point.some x y h ≠ 0) :
    Pair (Point.some x y h) (Point.some x y h) := by
  have n : y≠W.negY x y := fun e => hz (Point.add_self_of_Y_eq e)
  have s : factor (Point.some x y h) (Point.some x y h)^2 =
      4*x^3+W.b₂*x^2+2*W.b₄*x+W.b₆ := by
    rw [den_duplication_eq h.left]
    simp [factor,coords_some,affine,Coordinate.det,ordinate]
    ring
  have r : coords (Point.some x y h + Point.some x y h)=
      affine ((x^4-W.b₄*x^2-2*W.b₆*x-W.b₈)/(4*x^3+W.b₂*x^2+2*W.b₄*x+W.b₆)) := by
    rw [coords_rep,Point.xRep_add_self_of_Y_ne h n]
    rfl
  have b := (den_duplication_eq_zero_iff h.left).not.mpr n
  constructor
  · rw [sub_self,s,r,coords_zero,coords_some]
    simp only [affine,cubic,Cubic.mixed,Coordinate.zero]
    ring
  · rw [sub_self,s,r,coords_zero,coords_some]
    simp only [affine,cubic,Cubic.prod,Coordinate.zero,mul_one,mul_div_cancel₀ _ b]
    ring
  · rw [sub_self,s,r,coords_zero,den_duplication_eq h.left]
    simp only [affine,Coordinate.zero,Coordinate.det,ordinate]
    ring

theorem secant_add {x y u v : K} (h : W.Nonsingular x y)
    (j : W.Nonsingular u v) (n : x≠u) :
    coords (Point.some x y h + Point.some u v j)=affine (sec W x y u v / (x-u)^2) := by
  rw [coords_rep,Point.xRep_add_of_X_ne h j n]
  rfl

theorem secant_sub {x y u v : K} (h : W.Nonsingular x y)
    (j : W.Nonsingular u v) (n : x≠u) :
    coords (Point.some x y h - Point.some u v j)=affine (subsec W x y u v / (x-u)^2) := by
  rw [coords_rep,Point.xRep_sub_of_X_ne h j n]
  rfl

theorem distinct {x y u v : K} (h : W.Nonsingular x y)
    (j : W.Nonsingular u v) (n : x≠u) : Pair (Point.some x y h) (Point.some u v j) := by
  have s : factor (Point.some x y h) (Point.some u v j)^2=(x-u)^2 := by
    simp [factor,coords_some,affine,Coordinate.det,sub_ne_zero.mpr n.symm]
    ring
  have nz := pow_ne_zero 2 (sub_ne_zero.mpr n)
  constructor
  · rw [s,secant_add h j n,secant_sub h j n,coords_some,coords_some,←sum_sec h.left j.left]
    simp only [affine,mul_one,one_mul,mul_add,mul_div_cancel₀ _ nz]
  · rw [s,secant_add h j n,secant_sub h j n,coords_some,coords_some]
    change (x-u)^2 * (sec W x y u v / (x-u)^2 * (subsec W x y u v / (x-u)^2)) = _
    rw [←mul_assoc,mul_div_cancel₀ _ nz,←mul_div_assoc,prod_sec h.left j.left,mul_div_cancel_left₀ _ nz]
  · rw [s,secant_add h j n,secant_sub h j n]
    simp only [affine,Coordinate.det,one_mul,mul_one,sub_mul,div_mul_cancel₀ _ nz,ordinate]
    exact signed_gap _ _ _ _ _

theorem pair (P Q : W.Point) (h : P≠0 → P+P≠0) : Pair P Q := by
  match P, Q with
  | 0, _ => exact zero_left _
  | _, 0 => exact zero_right _
  | .some x y a, .some u v b =>
    by_cases n : x=u
    · have e := same a (h (Point.some_ne_zero a))
      rcases (Point.X_eq_iff (h₁:=a) (h₂:=b)).mp n with r|r
      · rw [←r]
        exact e
      · have m : Point.some u v b= -Point.some x y a := by rw [r,neg_neg]
        rw [m]
        exact e.flip
    exact distinct a b n
end ECDLP.Tate.Curve
