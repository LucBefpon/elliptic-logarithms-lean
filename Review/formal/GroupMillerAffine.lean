import Review.formal.GroupMillerChain
import Review.formal.GroupMillerJet
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
Instantiation on the actual Mathlib group of nonsingular affine points,
including infinity. The coordinate-ring witnesses are proof objects only.
The scalar emitted by each line is the ordinary affine slope.
-/

namespace ECDLP.GroupReduction.Miller

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open WeierstrassCurve.Affine.CoordinateRing
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {a b : K}

def curve (a b : K) : Affine K := ⟨0, 0, 0, a, b⟩

def slope [DecidableEq K] : (curve a b).Point → (curve a b).Point → K
  | .some x y _, .some u v _ => (curve a b).slope x u y v
  | _, _ => 0

noncomputable section

def atPoint : (curve a b).Point → Ideal (curve a b).CoordinateRing
  | .zero => 1
  | .some x y _ => XYIdeal (curve a b) x (C y)

def pair (a b : K) (g h : K[X]) : (curve a b).CoordinateRing :=
  g • (1 : (curve a b).CoordinateRing) + h • CoordinateRing.mk (curve a b) Y

def series (f : (curve a b).CoordinateRing) : K[X] :=
  let c := (CoordinateRing.basis (curve a b)).repr f
  raw (c 0) (c 1)

def pole (f : (curve a b).CoordinateRing) : ℕ := (series f).natDegree
def jet (f : (curve a b).CoordinateRing) : K := ratio (series f)

lemma series_pair (a b : K) (g h : K[X]) : series (pair a b g h) = raw g h := by
  simp only [series, pair, ← basis_zero, ← basis_one, map_add, map_smul, Finsupp.add_apply,
    Finsupp.smul_apply, Module.Basis.repr_self_apply, smul_eq_mul]
  simp

lemma pair_one (a b : K) : pair a b 1 0 = 1 := by simp [pair]

lemma series_one (a b : K) : series (1 : (curve a b).CoordinateRing) = 1 := by
  rw [← pair_one, series_pair]
  simp [raw]

lemma pair_x (a b x : K) : pair a b (X-C x) 0 = XClass (curve a b) x := by
  simp [pair, CoordinateRing.smul, XClass]

lemma pair_y (a b : K) (l : K[X]) : pair a b (-l) 1 = YClass (curve a b) l := by
  simp [pair, CoordinateRing.smul, YClass]
  ring

lemma pair_mul (a b : K) (g h r s : K[X]) :
    pair a b g h * pair a b r s = pair a b (g*r + h*s*cubic a b) (g*s + h*r) := by
  unfold pair
  rw [mul_add, mul_smul_comm, mul_one, mul_smul_comm, smul_basis_mul_Y]
  simp only [show (curve a b).a₁ = 0 from rfl, show (curve a b).a₂ = 0 from rfl,
    show (curve a b).a₃ = 0 from rfl, show (curve a b).a₄ = a from rfl,
    show (curve a b).a₆ = b from rfl, map_zero, zero_mul, add_zero, mul_zero, sub_zero]
  simp only [cubic, CoordinateRing.smul, map_add, map_mul]
  ring

lemma pair_ne {g h : K[X]} (nz : pair a b g h ≠ 0) : g ≠ 0 ∨ h ≠ 0 := by
  by_contra! e
  simp [pair, e] at nz

lemma product_jet {f g : (curve a b).CoordinateRing} (hf : f ≠ 0) (hg : g ≠ 0) :
    pole (f*g) = pole f + pole g ∧ jet (f*g) = jet f + jet g := by
  obtain ⟨r, s, e⟩ := exists_smul_basis_eq f
  obtain ⟨u, v, t⟩ := exists_smul_basis_eq g
  change pair a b r s = f at e
  change pair a b u v = g at t
  subst f g
  simp only [pole, jet, pair_mul, series_pair]
  exact raw_mul (pair_ne hf) (pair_ne hg) a b

lemma jet_unit {f : (curve a b).CoordinateRing} (hf : IsUnit f) : jet f = 0 := by
  obtain ⟨u, hu⟩ := hf.exists_right_inv
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have d := (product_jet hf.ne_zero hu0).1
  rw [hu, pole, series_one, natDegree_one] at d
  have h : (series f).natDegree = 0 := Nat.eq_zero_of_add_eq_zero_right d.symm
  rw [jet, ratio, nextCoeff, ite_eq_left h, zero_div]

lemma vertical_jet (a b x : K) :
    pole (XClass (curve a b) x) = 2 ∧ jet (XClass (curve a b) x) = 0 := by
  rw [← pair_x, pole, jet, series_pair]
  exact vertical x

lemma slope_jet (a b x y l : K) :
    pole (YClass (curve a b) (linePolynomial x y l)) = 3 ∧
    jet (YClass (curve a b) (linePolynomial x y l)) = l := by
  rw [← pair_y, pole, jet, series_pair]
  exact affine_line x y l

variable [DecidableEq K]

/-- Every affine addition, including tangencies and vertical chords,
satisfies the integral Miller identity. -/
theorem slope_law (a b : K) :
    Law (atPoint (a := a) (b := b)) slope pole jet := by
  have h1 : pole (1 : (curve a b).CoordinateRing) = 0 := by rw [pole, series_one, natDegree_one]
  have h2 : jet (1 : (curve a b).CoordinateRing) = 0 :=
    jet_unit isUnit_one
  refine ⟨rfl, h1, h2, fun h k => (product_jet h k).1, fun h k => (product_jet h k).2,
    fun _ => jet_unit, ?_⟩
  intro P Q
  cases P with
  | zero =>
    refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_, ?_, ?_⟩
    · change 1 * atPoint Q * _ = atPoint (0 + Q) * _
      rw [one_mul, zero_add]
    · change _ + wt (0 + Q) = _ + wt (0 : (curve a b).Point) + _
      simp [wt]
    · cases Q <;> simp [slope]
  | some x y h =>
    cases Q with
    | zero =>
      refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_, ?_, ?_⟩
      · change atPoint _ * 1 * _ = atPoint (_ + 0) * _
        rw [mul_one, add_zero]
      · change _ + wt (_ + 0) = _ + _ + wt (0 : (curve a b).Point)
        simp [wt]
      · simp [slope]
    | some u v k =>
      by_cases opp : x = u ∧ y = (curve a b).negY u v
      · obtain ⟨rfl, e⟩ := opp
        refine ⟨XClass (curve a b) x, 1, XClass_ne_zero _, one_ne_zero, ?_, ?_, ?_⟩
        · rw [Point.add_of_Y_eq rfl e]
          change XYIdeal _ _ _ * XYIdeal _ _ _ * _ = 1 * _
          rw [e, XYIdeal_neg_mul k, Ideal.span_singleton_one, ← Ideal.one_eq_top,
            mul_one, one_mul]
          rfl
        · rw [Point.add_of_Y_eq rfl e, (vertical_jet ..).1, h1]
          simp [wt, Point.some_ne_zero]
        · rw [(vertical_jet ..).2, h2, slope, slope_of_Y_eq rfl e, add_zero]
      · let l := (curve a b).slope x u y v
        refine ⟨YClass (curve a b) (linePolynomial x y l),
          XClass (curve a b) ((curve a b).addX x u l), YClass_ne_zero _, XClass_ne_zero _,
          ?_, ?_, ?_⟩
        · rw [Point.add_some opp, mul_comm, mul_comm _ (Ideal.span {YClass _ _})]
          exact XYIdeal_mul_XYIdeal h.left k.left opp
        · rw [Point.add_some opp, (slope_jet ..).1, (vertical_jet ..).1]
          simp [wt, Point.some_ne_zero]
        · rw [(slope_jet ..).2, (vertical_jet ..).2, zero_add]
          rfl
end
end ECDLP.GroupReduction.Miller
