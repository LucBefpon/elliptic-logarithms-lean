import Review.formal.GroupHeightMap
import Mathlib.RingTheory.Norm.Basic

/-!
Generic points throughout this development mean all but finitely many
geometric points. We use only polynomials in two coordinates and the usual
affine group law.
-/
noncomputable section
namespace ECDLP.GroupReduction.Trace
open Polynomial WeierstrassCurve WeierstrassCurve.Affine Filter
variable {K : Type*} [Field K] {W : Affine K}

def abscissa (P : W.Point) := P.xRep 0

def ordinate : W.Point → K
  | .zero => 0
  | .some _ y _ => y

def lin (W : Affine K) : K[X] := C W.a₁ * X + C W.a₃
def cub (W : Affine K) : K[X] := X^3 + C W.a₂ * X^2 + C W.a₄ * X + C W.a₆

lemma generic_equation : ∀ᶠ P : W.Point in cofinite,
    ordinate P ^ 2 + (lin W).eval (abscissa P) * ordinate P = (cub W).eval (abscissa P) := by
  filter_upwards [eventually_cofinite_ne (0 : W.Point)] with P hp
  cases P with
  | zero => exact False.elim (hp rfl)
  | some x y h =>
    have eq := (W.equation_iff x y).mp h.left
    simp [abscissa, ordinate, lin, cub, add_mul, ← add_assoc, eq]

lemma neg_abscissa (P : W.Point) : abscissa (-P) = abscissa P := by simp [abscissa]

lemma neg_ordinate (P : W.Point) (nz : P ≠ 0) :
    ordinate (-P) = -ordinate P - (lin W).eval (abscissa P) := by
  cases P with
  | zero => exact False.elim (nz rfl)
  | some x y h =>
    rw [Point.neg_some]
    simp [ordinate, abscissa, lin]
    ring

lemma abscissa_tendsto (W : Affine K) :
    Tendsto (abscissa (W:=W)) cofinite cofinite :=
  .cofinite_of_finite_preimage_singleton (fun x => finite_preimage_xRep0 x)

lemma generic_nonzero (W : Affine K) {A : K[X]} (nz : A ≠ 0) :
    ∀ᶠ P : W.Point in cofinite, A.eval (abscissa P) ≠ 0 := by
  apply (abscissa_tendsto W).eventually (p:=fun x => A.eval x ≠ 0)
  rw [eventually_cofinite]
  simp only [not_not]
  exact finite_setOfPred_isRoot nz

def norm (W : Affine K) (A B : K[X]) := A^2-A*B*lin W-B^2*cub W

lemma norm_ne_zero (W : Affine K) {A B : K[X]} (nz : A ≠ 0 ∨ B ≠ 0) :
    norm W A B ≠ 0 := by
  intro h
  have he : Algebra.norm K[X] (A • (1 : W.CoordinateRing) +
      B • CoordinateRing.mk W X) = 0 := (CoordinateRing.norm_smul_basis A B).trans h
  obtain ⟨ha, hb⟩ := CoordinateRing.smul_basis_eq_zero
    ((Algebra.norm_eq_zero_iff_of_basis (CoordinateRing.basis W)).mp he)
  exact nz.elim (fun n => n ha) (fun n => n hb)

lemma norm_eval (W : Affine K) (A B : K[X]) : ∀ᶠ P : W.Point in cofinite,
    (norm W A B).eval (abscissa P) =
      (A.eval (abscissa P)+B.eval (abscissa P)*ordinate P) *
      (A.eval (abscissa P)-B.eval (abscissa P)*(lin W).eval (abscissa P)-
        B.eval (abscissa P)*ordinate P) := by
  filter_upwards [generic_equation (W:=W)] with P eq
  simp only [norm, eval_sub, eval_mul, eval_pow]
  rw [← eq]
  ring

lemma generic_numerator (W : Affine K) {A B : K[X]} (nz : A ≠ 0 ∨ B ≠ 0) :
    ∀ᶠ P : W.Point in cofinite,
      A.eval (abscissa P)+B.eval (abscissa P)*ordinate P ≠ 0 := by
  filter_upwards [norm_eval W A B, generic_nonzero W (norm_ne_zero W nz)] with P eq ne
  rw [eq] at ne
  exact left_ne_zero_of_mul ne

lemma not_inseparable [W.IsElliptic] : lin W ≠ 0 ∨ (2:K) ≠ 0 := by
  by_cases nz : (2:K) ≠ 0
  · exact .inr nz
  left
  intro h
  have two := not_ne_iff.mp nz
  have four : (4:K) = 0 := by rw [show (4:K) = 2*2 by ring, two, zero_mul]
  have a : W.a₁ = 0 := by simpa [lin] using congrArg (fun p : K[X] => p.coeff 1) h
  have b : W.a₃ = 0 := by simpa [lin] using congrArg (fun p : K[X] => p.coeff 0) h
  have delta : W.Δ ≠ 0 := W.coe_Δ' ▸ W.Δ'.ne_zero
  apply delta
  simp [Δ, b₂, b₄, b₆, a, b, two, four]

lemma distinct_ordinate [W.IsElliptic] :
    ∀ᶠ P : W.Point in cofinite, ordinate P ≠ ordinate (-P) := by
  have nz : lin W ≠ 0 ∨ C (2:K) ≠ 0 :=
    (not_inseparable (W:=W)).imp_right C_ne_zero.mpr
  filter_upwards [generic_numerator W nz, eventually_cofinite_ne (0 : W.Point)] with P h hp
  rw [neg_ordinate P hp]
  intro eq
  apply h
  rw [eval_C]
  linear_combination eq

variable [IsAlgClosed K] [W.IsElliptic]

lemma exists_ordinate (W : Affine K) [W.IsElliptic] (x : K) :
    ∃ y, W.Nonsingular x y := by
  let p := C (1:K)*X^2 + C ((lin W).eval x)*X + C (-(cub W).eval x)
  have h : p.degree ≠ 0 := by
    rw [show p.degree = 2 from degree_quadratic one_ne_zero]
    decide
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root p h
  refine ⟨y, equation_iff_nonsingular.mp ((W.equation_iff' x y).mpr ?_)⟩
  simpa [p, IsRoot, lin, cub, add_mul, ← add_assoc, sub_eq_add_neg] using hy

scoped instance geometricPointsInfinite : Infinite W.Point :=
  Infinite.of_surjective abscissa fun x => by
    obtain ⟨y, h⟩ := exists_ordinate W x
    exact ⟨Point.some x y h, rfl⟩

lemma generic_cancel {A B : K[X]}
    (eq : ∀ᶠ P : W.Point in cofinite, A.eval (abscissa P) = B.eval (abscissa P)) :
    A = B := by
  by_contra ne
  obtain ⟨P, e, n⟩ := (eq.and (generic_nonzero W (sub_ne_zero.mpr ne))).exists
  exact n (by rw [eval_sub, e, sub_self])

lemma generic_cross {ι : Type*} {U V : ι → K[X]}
    (eq : ∀ᶠ P : W.Point in cofinite, ∃ s : K, atX U (abscissa P) = s • atX V (abscissa P)) :
    ∀ i j, U i * V j = U j * V i := by
  intro i j
  apply generic_cancel (W:=W)
  filter_upwards [eq] with P h
  obtain ⟨s, e⟩ := h
  simp only [eval_mul]
  change atX U (abscissa P) i * atX V (abscissa P) j =
    atX U (abscissa P) j * atX V (abscissa P) i
  rw [e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

end ECDLP.GroupReduction.Trace
