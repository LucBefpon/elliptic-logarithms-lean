import Review.formal.GroupMillerAffine
import Review.formal.GroupMillerNorm

/-!
A deterministic order-p digit algorithm in characteristic p > 3.
It uses two binary Miller chains and a prime-field coordinate.
All elliptic-curve identities use Mathlib's nonsingular affine point group.
-/

namespace ECDLP.GroupReduction.Miller
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open WeierstrassCurve.Affine.CoordinateRing
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {a b x y : K} {g h : K[X]} {p : ℕ}

noncomputable section

lemma norm_pair (a b : K) (g h : K[X]) :
    Algebra.norm K[X] (pair a b g h) = g^2 - h^2 * cubic a b := by
  rw [pair, norm_smul_basis]
  simp [curve, cubic]

lemma divides_norm (e : XYIdeal (curve a b) x (C y) ^ p = Ideal.span {pair a b g h}) :
    g^2 - h^2 * cubic a b ∣ (X-C x)^(2*p) := by
  have d : pair a b g h ∣ XClass (curve a b) x ^ p := by
    rw [← Ideal.mem_span_singleton, ← e]
    exact Ideal.pow_mem_pow (Ideal.subset_span (by simp)) p
  have h := _root_.map_dvd (Algebra.norm K[X]) d
  rw [norm_pair, map_pow, ← pair_x, norm_pair] at h
  simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero, pow_mul] using h

/-- Evaluation at an affine point of the short curve. -/
def ev (e : (curve a b).Equation x y) : (curve a b).CoordinateRing →+* K :=
  AdjoinRoot.lift (evalRingHom x) (evalRingHom x (C y)) (by
    rw [eval₂_at_apply]
    exact e)

lemma ev_pair (e : (curve a b).Equation x y) (g h : K[X]) :
    ev e (pair a b g h) = g.eval x + h.eval x * y := by
  simp [ev, pair, CoordinateRing.smul, CoordinateRing.mk]

lemma ev_y (e : (curve a b).Equation x y) (v : K) :
    ev e (YClass (curve a b) (C v)) = y - v := by
  rw [← pair_y, ev_pair]
  simp [sub_eq_add_neg, add_comm]

/-- The generator cannot vanish on the other branch. Otherwise even the
p-th power of Y-y would vanish there. -/
lemma separated (xy : (curve a b).Equation x y) (opp : y ≠ (curve a b).negY x y)
    (e : XYIdeal (curve a b) x (C y) ^ p = Ideal.span {pair a b g h}) :
    ¬ (X - C x ∣ g ∧ X - C x ∣ h) := by
  rintro ⟨hg, hh⟩
  have d : pair a b g h ∣ YClass (curve a b) (C y) ^ p := by
    rw [← Ideal.mem_span_singleton, ← e]
    exact Ideal.pow_mem_pow (Ideal.subset_span (by simp)) p
  have oppEq := (equation_neg x y).mpr xy
  have m := _root_.map_dvd (ev oppEq) d
  rw [ev_pair, map_pow, ev_y, show g.eval x = 0 from dvd_iff_isRoot.mp hg,
    show h.eval x = 0 from dvd_iff_isRoot.mp hh, zero_mul, add_zero, zero_dvd_iff] at m
  exact pow_ne_zero p (sub_ne_zero.mpr opp.symm) m

variable [DecidableEq K] [Finite K] [CharP K p] [Fact p.Prime]

theorem jet_ne_zero (hp : 3 < p) (smooth : a ≠ 0 ∨ b ≠ 0)
    (P : (curve a b).Point) (ord : addOrderOf P = p)
    (f : (curve a b).CoordinateRing) (ideals : atPoint P ^ p = Ideal.span {f})
    (d : pole f = p) : jet f ≠ 0 := by
  cases P with
  | zero =>
    change addOrderOf (0 : (curve a b).Point) = p at ord
    simp only [addOrderOf_zero] at ord
    omega
  | some x y e =>
    have opp : y ≠ (curve a b).negY x y := by
      intro eq
      have kill : 2 • Point.some _ _ e = 0 := by
        rw [two_smul, Point.add_self_of_Y_eq eq]
      have div := addOrderOf_dvd_of_nsmul_eq_zero kill
      rw [ord] at div
      exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) div
    obtain ⟨g, h, eq⟩ := exists_smul_basis_eq f
    change pair a b g h = f at eq
    subst f
    change XYIdeal _ _ _ ^ p = _ at ideals
    rw [pole, series_pair] at d
    rw [jet, series_pair]
    exact ratio_ne_zero hp smooth d (divides_norm ideals) (separated e.left opp ideals)

end

variable [DecidableEq K] [Finite K] [CharP K p] [Fact p.Prime]

theorem digit_spec_of_noncuspidal (hp : 3 < p) (smooth : a ≠ 0 ∨ b ≠ 0)
    (decode : K → ℕ) (hd : ∀ k < p, decode (k : K) = k) :
    DigitSpec p (digit (slope (a := a) (b := b)) decode p) := by
  exact (slope_law a b).digit_correct (by omega) hd
    (fun P ord f _ => jet_ne_zero hp smooth P ord f)

/-- On an elliptic curve the cuspidal obstruction is automatic. -/
theorem digit_spec [ell : (curve a b).IsElliptic] (hp : 3 < p)
    (decode : K → ℕ) (hd : ∀ k < p, decode (k : K) = k) :
    DigitSpec p (digit (slope (a := a) (b := b)) decode p) := by
  apply digit_spec_of_noncuspidal hp _ decode hd
  by_contra! bad
  have nz := (curve a b).Δ'.ne_zero
  rw [coe_Δ'] at nz
  simp [curve, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, bad] at nz

end ECDLP.GroupReduction.Miller
