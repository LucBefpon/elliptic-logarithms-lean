import Review.formal.GroupMillerJet
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
Nonvanishing of the normalized second coefficient.

The norm at an order-p point is a nonzero scalar times (X-x)^p. Its
derivative is zero. If the normalized coefficient vanished, g would
have degree at most deg h, yet h would divide g'. This forces g constant
and the cubic to divide a power of a single linear factor. The latter
case is the cuspidal exception, excluded explicitly.
-/

noncomputable section
namespace ECDLP.GroupReduction.Miller

open Polynomial
variable {K : Type*} [Field K] {p : ℕ} {a b x c : K} {g h : K[X]}

lemma cubic_degree (a b : K) : (cubic a b).natDegree = 3 := by
  simpa [cubic] using (natDegree_cubic (b := 0) (c := a) (d := b) one_ne_zero)

lemma cubic_ne_zero (a b : K) : cubic a b ≠ 0 := by
  intro eq
  have e := cubic_degree a b
  simp [eq] at e

/-- The exponent of an arbitrary divisor of a linear power is its degree. -/
lemma scalar_power {f : K[X]} {m : ℕ} (h : f ∣ (X - C x)^m) :
    ∃ u : K, u ≠ 0 ∧ f = C u * (X - C x)^f.natDegree := by
  obtain ⟨i, _, hi⟩ := (dvd_prime_pow (prime_X_sub_C x) m).mp h
  obtain ⟨u, hu⟩ := hi.symm
  obtain ⟨d, hd⟩ := natDegree_eq_zero.mp (natDegree_eq_zero_of_isUnit u.isUnit)
  have d0 : d ≠ 0 := by
    intro z
    rw [z, map_zero] at hd
    exact u.ne_zero hd.symm
  rw [← hd, mul_comm] at hu
  refine ⟨d, d0, ?_⟩
  rw [← hu, natDegree_C_mul d0, natDegree_pow, natDegree_X_sub_C, mul_one]

lemma cubic_not_linear (h3 : (3 : K) ≠ 0) (smooth : a ≠ 0 ∨ b ≠ 0) (x : K) (m : ℕ) :
    ¬ cubic a b ∣ (X - C x)^m := by
  intro h
  obtain ⟨u, hu, eq⟩ := scalar_power h
  rw [cubic_degree, show (X - C x)^3 =
    X^3 - C (3*x) * X^2 + C (3*x^2) * X - C (x^3) by
      simp only [map_mul, map_pow, map_ofNat]
      ring] at eq
  have e := congrArg (fun f : K[X] => f.coeff 2) eq
  simp [cubic, coeff_X_pow, -map_mul, -map_pow] at e
  have hx : x = 0 := by
    by_contra h0
    simp [hu, h3, h0] at e
  subst x
  have e1 := congrArg (fun f : K[X] => f.coeff 1) eq
  have e0 := congrArg (fun f : K[X] => f.coeff 0) eq
  simp [cubic, coeff_X_pow] at e1 e0
  exact smooth.elim (fun h => h e1) (fun h => h e0)

lemma norm_degree (hh : h ≠ 0) (d : g.natDegree ≤ h.natDegree) (a b : K) :
    (g^2 - h^2 * cubic a b).natDegree = h.natDegree * 2 + 3 := by
  have e : (h^2 * cubic a b).natDegree = 2 * h.natDegree + 3 := by
    rw [natDegree_mul (pow_ne_zero _ hh) (cubic_ne_zero a b), natDegree_pow, cubic_degree]
  have e' := natDegree_pow g 2
  rw [natDegree_sub_eq_right_of_natDegree_lt (by omega), e, mul_comm]

variable [CharP K p]

lemma cast_ne_zero (n : ℕ) (lo : 0 < n) (hi : n < p) : (n : K) ≠ 0 :=
  fun e => (Nat.not_le_of_lt hi) (Nat.le_of_dvd lo ((CharP.cast_eq_zero_iff K p n).mp e))

lemma constant_of_derivative_zero (d : g.natDegree < p) (e : derivative g = 0) :
    ∃ c, g = C c := by
  suffices g.natDegree = 0 from ⟨_, eq_C_of_natDegree_eq_zero this⟩
  by_contra bad
  have gn : g ≠ 0 := by intro z; simp [z] at bad
  have eq := coeff_derivative g (g.natDegree - 1)
  rw [e, coeff_zero, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), coeff_natDegree] at eq
  exact (mul_ne_zero (leadingCoeff_ne_zero.mpr gn) (cast_ne_zero _ (by omega) d)) eq.symm

lemma derivative_divides (hp : 3 < p) (hc : c ≠ 0)
    (hx : ¬ X - C x ∣ h) (eq : g^2 - h^2 * cubic a b = C c * (X - C x)^p) :
    h ∣ derivative g := by
  have h2 : (2 : K) ≠ 0 := by simpa using (cast_ne_zero (K := K) 2 (by decide) (by omega : 2 < p))
  have e := congrArg (derivative (R := K)) eq
  rw [map_sub, derivative_sq, derivative_mul, derivative_sq, derivative_mul,
    derivative_C, derivative_pow, CharP.cast_eq_zero K p, map_zero, zero_mul, zero_mul,
    zero_mul, mul_zero, add_zero, sub_eq_zero] at e
  have dv : h ∣ C 2 * g * derivative g := by
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left h _) _) _)
      (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
  have un : IsUnit (C (2 : K)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr h2)
  rw [mul_assoc, un.dvd_mul_left] at dv
  have dv' : h ∣ C c * (X - C x)^p * derivative g := by
    rw [← eq, sub_mul, pow_two, mul_assoc]
    exact dvd_sub (dvd_mul_of_dvd_right dv _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_pow_self _ (by decide : 2 ≠ 0)) _) _)
  have un' : IsUnit (C c) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  rw [mul_assoc, un'.dvd_mul_left] at dv'
  exact ((irreducible_X_sub_C x).coprime_iff_not_dvd.mpr hx).symm.pow_right.dvd_of_dvd_mul_left dv'

variable [Fact p.Prime] [Finite K]

lemma constant_impossible (hp : 3 < p) (hc : c ≠ 0)
    (smooth : a ≠ 0 ∨ b ≠ 0) (r : K)
    (eq : (C r)^2 - h^2 * cubic a b = C c * (X - C x)^p) : False := by
  have h3 : (3 : K) ≠ 0 := by simpa using (cast_ne_zero (K := K) 3 (by decide) hp)
  obtain ⟨u, hu⟩ := Finite.injective_iff_surjective.mp (frobenius_inj K p) (r^2/c)
  change u^p = r^2/c at hu
  have e : C c * (X - C (x+u))^p = -(h^2 * cubic a b) := by
    rw [map_add, ← sub_sub, sub_pow_char, mul_sub, ← map_pow, ← map_mul, hu,
      mul_div_cancel₀ _ hc, map_pow, ← eq]
    ring
  apply cubic_not_linear h3 smooth (x+u) p
  rw [← (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)).dvd_mul_left, e, dvd_neg]
  exact dvd_mul_left _ _

/-- A local polynomial criterion for nonvanishing. The hypotheses about
the norm and the opposite branch will follow from the ideal equality. -/
theorem ratio_ne_zero (hp : 3 < p) (smooth : a ≠ 0 ∨ b ≠ 0)
    (d : (raw g h).natDegree = p)
    (div : g^2 - h^2 * cubic a b ∣ (X - C x)^(2*p))
    (sep : ¬ (X - C x ∣ g ∧ X - C x ∣ h)) : ratio (raw g h) ≠ 0 := by
  intro z
  have pp := Fact.out (p := p.Prime)
  obtain ⟨hh, hd, gd⟩ := degree_of_odd_ratio_zero (pp.odd_of_ne_two (by omega)) d z
  obtain ⟨u, hu, eq⟩ := scalar_power div
  rw [norm_degree hh gd, hd] at eq
  have hx : ¬ X - C x ∣ h := by
    intro bad
    apply sep
    refine ⟨(prime_X_sub_C x).dvd_of_dvd_pow (n := 2) ?_, bad⟩
    rw [sub_eq_iff_eq_add.mp eq]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_pow_self _ pp.ne_zero) _)
      (dvd_mul_of_dvd_left (dvd_pow bad (by decide : 2 ≠ 0)) _)
  have zero : derivative g = 0 := by
    by_contra nz
    have bound := natDegree_le_of_dvd (derivative_divides hp hu hx eq) nz
    have small := natDegree_derivative_le g
    omega
  obtain ⟨r, rfl⟩ := constant_of_derivative_zero (by omega : g.natDegree < p) zero
  exact constant_impossible hp hu smooth r eq

end ECDLP.GroupReduction.Miller
end
