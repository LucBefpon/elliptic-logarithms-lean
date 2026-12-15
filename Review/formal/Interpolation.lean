import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
Streamable interpolation over a finite field. The sum uses every nonzero
element exactly once. This avoids storing samples or computing a Vandermonde
inverse. The zero coefficient and the case of a field of two elements
need no separate algorithm.
-/
namespace ECDLP.Interpolation
open Finset Polynomial

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Characteristic of the extraction field accounts for the minus sign. -/
def recover (j : ℕ) (f : K → K) : K :=
  -∑ x : Kˣ, (x:K)^(Fintype.card K - 1 - j) * f x

private theorem compare {d i j : ℕ} (hi : i < d) (hj : j < d) :
    d ∣ d - j + i ↔ i = j := by
  constructor
  · intro dvd
    have ge := Nat.le_of_dvd (by omega) dvd
    obtain ⟨k, hk⟩ := dvd
    by_cases h : k < 2
    · interval_cases k <;> simp at hk <;> omega
    · have := Nat.mul_le_mul_left d (show 2 ≤ k by omega)
      omega
  · rintro rfl; rw [Nat.sub_add_cancel hi.le]

theorem coeff (P : K[X]) {j : ℕ} (hj : j < Fintype.card K - 1)
    (deg : P.natDegree < Fintype.card K - 1) :
    recover j (fun x => P.eval x) = P.coeff j := by
  have eval (x : K) :
      P.eval x = ∑ i ∈ range (Fintype.card K - 1), P.coeff i * x^i := by
    calc
      _ = (∑ i ∈ range (Fintype.card K - 1), C (P.coeff i)*X^i).eval x :=
          congrArg (Polynomial.eval x) (P.as_sum_range_C_mul_X_pow' deg)
      _ = _ := by simp [eval_finsetSum]
  unfold recover
  simp_rw [eval, mul_sum]
  rw [sum_comm]
  have term (i : ℕ) (hi : i ∈ range (Fintype.card K - 1)) :
      ∑ x : Kˣ, (x:K)^(Fintype.card K - 1-j) * (P.coeff i * (x:K)^i) =
        if i=j then -P.coeff i else 0 := by
    simp_rw [mul_left_comm _ (P.coeff i), ←pow_add, ←mul_sum,
      FiniteField.sum_pow_units, compare (mem_range.mp hi) hj]
    split <;> simp
  rw [sum_congr rfl term]
  simp [hj]

/-- A bounded exponent table exists and can be found by enumeration. -/
theorem generator (K : Type*) [Field K] [Fintype K] :
    ∃ g : K, g ≠ 0 ∧ ∀ x : K, x ≠ 0 → ∃ e < Fintype.card K - 1, g^e=x := by
  have two : 1 < Fintype.card K := Fintype.one_lt_card
  obtain ⟨g,h⟩ := IsCyclic.exists_monoid_generator (α:=Kˣ)
  refine ⟨g,g.ne_zero,fun x hx => ?_⟩
  obtain ⟨j,hj⟩ := h (Units.mk0 x hx)
  have e : (g:K)^j = x := by simpa using congrArg Units.val hj
  refine ⟨j%(Fintype.card K - 1), Nat.mod_lt _ (by omega), ?_⟩
  calc
    (g:K)^(j%(Fintype.card K-1)) =
      (g:K)^(j%(Fintype.card K-1)) *
        ((g:K)^(Fintype.card K-1))^(j/(Fintype.card K-1)) := by
        rw [FiniteField.pow_card_sub_one_eq_one _ g.ne_zero, one_pow, mul_one]
    _ = x := by rw [←pow_mul, ←pow_add, Nat.mod_add_div, e]

/-- Tail-recursive sum indexed by initial segments of the naturals. -/
def loop {R : Type*} [Add R] (f : ℕ → R) : ℕ → R → R
  | 0, a => a
  | n+1, a => loop f n (a+f n)

theorem loop_eq {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) (a : R) :
    loop f n a = a + ∑ i ∈ range n, f i := by
  induction n generalizing a with
  | zero => simp [loop]
  | succ n ih => rw [loop, ih, sum_range_succ]; ac_rfl

end ECDLP.Interpolation
