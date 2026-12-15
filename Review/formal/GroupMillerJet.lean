import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.Ring

/-!
For the short equation Y² = X³+aX+b and t = -X/Y, put T = 1/t.
Replacing X by T² and Y by -T³ preserves the first two leading terms.
The proof below uses ordinary polynomials and the low degree of the
multiplication error, without assuming Laurent expansions or completeness.
-/

noncomputable section
namespace ECDLP.GroupReduction.Miller

open Polynomial

variable {K : Type*} [Field K]

def cubic (a b : K) : K[X] := X^3 + C a * X + C b

def raw (g h : K[X]) : K[X] := expand K 2 g - expand K 2 h * X^3

def ratio (u : K[X]) : K := u.nextCoeff / u.leadingCoeff

lemma ratio_mul {u v : K[X]} (hu : u ≠ 0) (hv : v ≠ 0) :
    ratio (u*v) = ratio u + ratio v := by
  have h := (monic_mul_leadingCoeff_inv hu).nextCoeff_mul (monic_mul_leadingCoeff_inv hv)
  rw [show u * C u.leadingCoeff⁻¹ * (v * C v.leadingCoeff⁻¹) =
      u * v * C (u*v).leadingCoeff⁻¹ by
        rw [leadingCoeff_mul, mul_inv, map_mul]
        ac_rfl, nextCoeff_mul_C, nextCoeff_mul_C, nextCoeff_mul_C] at h
  simpa only [ratio, div_eq_mul_inv] using h

lemma ratio_of_low_degree {u v : K[X]} (h : v.natDegree + 1 < u.natDegree) :
    ratio (u+v) = ratio u := by
  have lt : v.natDegree < u.natDegree := by omega
  have d := natDegree_add_eq_left_of_natDegree_lt lt
  rw [ratio, ratio, nextCoeff_of_natDegree_pos (by omega),
    nextCoeff_of_natDegree_pos (by omega), d, coeff_add,
    coeff_eq_zero_of_natDegree_lt (p := v) (by omega), add_zero,
    leadingCoeff_add_of_degree_lt' (degree_lt_degree lt)]

lemma raw_degree {g h : K[X]} (hh : h ≠ 0) :
    (raw g h).natDegree = max (g.natDegree * 2) (h.natDegree * 2 + 3) := by
  have e : (expand K 2 h * X^3).natDegree = h.natDegree * 2 + 3 := by
    rw [natDegree_mul ((expand_ne_zero (by decide : 0 < 2)).mpr hh)
      (pow_ne_zero _ X_ne_zero), natDegree_expand, natDegree_X_pow]
  unfold raw
  have d := natDegree_expand 2 g
  rcases lt_or_ge (g.natDegree * 2) (h.natDegree * 2 + 3) with l|l
  · rw [natDegree_sub_eq_right_of_natDegree_lt (by omega), e, max_eq_right l.le]
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by omega), d, max_eq_left l]

lemma raw_ne_zero {g h : K[X]} (nz : g ≠ 0 ∨ h ≠ 0) : raw g h ≠ 0 := by
  by_cases hh : h = 0
  · simpa [raw, hh, expand_ne_zero (by decide : 0 < 2)] using nz.resolve_right (not_not.mpr hh)
  intro e
  have d := raw_degree (g := g) hh
  rw [e, natDegree_zero] at d
  omega

lemma raw_product (a b : K) (g h r s : K[X]) :
    raw (g*r + h*s*cubic a b) (g*s + h*r) =
    raw g h * raw r s + (expand K 2 h * expand K 2 s) * (C a * X^2 + C b) := by
  simp only [raw, cubic, map_add, map_mul, map_pow, expand_X, expand_C]
  ring

lemma raw_product_low {g h r s : K[X]} (hh : h ≠ 0) (hs : s ≠ 0) (a b : K) :
    ((expand K 2 h * expand K 2 s) * (C a * X^2 + C b)).natDegree + 1 <
      (raw g h * raw r s).natDegree := by
  rw [natDegree_mul (raw_ne_zero (.inr hh)) (raw_ne_zero (.inr hs)),
      raw_degree hh, raw_degree hs]
  have e : (C a * X^2 + C b).natDegree ≤ 2 := by
    apply (natDegree_add_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le)
      (by simp)
  have u := natDegree_mul_le (p := expand K 2 h * expand K 2 s) (q := C a * X^2 + C b)
  have v := natDegree_mul_le (p := expand K 2 h) (q := expand K 2 s)
  rw [natDegree_expand, natDegree_expand] at v
  omega

lemma raw_mul {g h r s : K[X]} (u : g ≠ 0 ∨ h ≠ 0) (v : r ≠ 0 ∨ s ≠ 0) (a b : K) :
    (raw (g*r + h*s*cubic a b) (g*s + h*r)).natDegree =
      (raw g h).natDegree + (raw r s).natDegree ∧
    ratio (raw (g*r + h*s*cubic a b) (g*s + h*r)) = ratio (raw g h) + ratio (raw r s) := by
  rw [raw_product, ← natDegree_mul (raw_ne_zero u) (raw_ne_zero v),
    ← ratio_mul (raw_ne_zero u) (raw_ne_zero v)]
  by_cases hh : h = 0
  · simp [hh]
  by_cases hs : s = 0
  · simp [hs]
  have e := raw_product_low (g := g) (r := r) hh hs a b
  exact ⟨natDegree_add_eq_left_of_natDegree_lt (by omega), ratio_of_low_degree e⟩

lemma vertical (x : K) : (raw (X-C x) 0).natDegree = 2 ∧ ratio (raw (X-C x) 0) = 0 := by
  have d : (raw (X-C x) 0).natDegree = 2 := by
    simp only [raw, map_zero, zero_mul, sub_zero, natDegree_expand, natDegree_X_sub_C]
  refine ⟨d, ?_⟩
  rw [ratio, nextCoeff_of_natDegree_pos (by omega), d]
  simp [raw]

lemma affine_line (x y l : K) :
    (raw (-(C l * (X - C x) + C y)) 1).natDegree = 3 ∧
    ratio (raw (-(C l * (X - C x) + C y)) 1) = l := by
  let q := -(C l * (X - C x) + C y)
  have dq : q.natDegree ≤ 1 := by
    unfold q
    rw [natDegree_neg]
    apply (natDegree_add_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ _).trans (natDegree_X_sub_C _).le) (by simp)
  have low : (expand K 2 q).natDegree < (X^3 : K[X]).natDegree := by
    rw [natDegree_expand, natDegree_X_pow]
    omega
  have d : (raw q 1).natDegree = 3 := by rw [raw_degree one_ne_zero, natDegree_one]; omega
  refine ⟨d, ?_⟩
  change ratio (raw q 1) = l
  rw [ratio, nextCoeff_of_natDegree_pos (by omega), d, raw, map_one, one_mul,
    leadingCoeff_sub_of_degree_lt' (degree_lt_degree low), leadingCoeff_X_pow,
    coeff_sub, coeff_X_pow, coeff_expand (by decide : 0 < 2)]
  simp [q, mul_sub]

/-- At odd pole order, vanishing of the ratio forces the even part to
have degree strictly below its natural upper bound. -/
lemma degree_of_odd_ratio_zero {g h : K[X]} {p : ℕ} (odd : Odd p)
    (d : (raw g h).natDegree = p) (z : ratio (raw g h) = 0) :
    h ≠ 0 ∧ h.natDegree * 2 + 3 = p ∧ g.natDegree ≤ h.natDegree := by
  obtain ⟨t, eq⟩ := odd
  have hh : h ≠ 0 := by
    intro bad
    simp only [raw, bad, map_zero, zero_mul, sub_zero, natDegree_expand] at d
    omega
  have e := raw_degree (g := g) hh
  have hdeg : h.natDegree * 2 + 3 = p := by omega
  refine ⟨hh, hdeg, ?_⟩
  by_contra! bad
  have gdeg : g.natDegree = t := by omega
  have gn : g ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at bad
    omega
  have n : (raw g h).nextCoeff = 0 :=
    (div_eq_zero_iff.mp z).resolve_right (leadingCoeff_ne_zero.mpr (raw_ne_zero (.inr hh)))
  rw [nextCoeff_of_natDegree_pos (by omega), d, show p - 1 = t * 2 by omega,
    raw, coeff_sub, coeff_expand_mul (by decide : 0 < 2), coeff_mul_X_pow'] at n
  split at n
  · have even : ¬ 2 ∣ t * 2 - 3 := by omega
    rw [coeff_expand (by decide : 0 < 2), ite_eq_right even, sub_zero, ← gdeg,
      coeff_natDegree] at n
    exact (leadingCoeff_ne_zero.mpr gn) n
  · rw [sub_zero, ← gdeg, coeff_natDegree] at n
    exact (leadingCoeff_ne_zero.mpr gn) n

end ECDLP.GroupReduction.Miller
end
