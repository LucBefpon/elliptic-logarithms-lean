import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Irreducible binomials with degrees a power of two

When `p ≡ 5 (mod 8)`, Euler's criterion gives the initial sign. Squaring a
root reduces its level by one. Conversely, taking a square root doubles
the least Frobenius period, since after half the new period the root is
sent to its negative. We only need a lower bound on periods.
-/
namespace CompactFamily
open Polynomial
set_option autoImplicit false

private theorem half_square {q : ℕ} (hq : q % 4 = 1) :
    q ^ 2 / 2 = 2 * (q / 2) * (q / 2 + 1) := by
  have eq : q ^ 2 = 2 * (2 * (q / 2) * (q / 2 + 1)) + 1 := by
    calc
      _ = (2 * (q / 2) + 1) ^ 2 := congrArg (· ^ 2) (by omega)
      _ = _ := by ring
  omega

private theorem period_bound {K : Type*} [Field K] {p : ℕ} (hp : p % 4 = 1)
    (h2 : (2 : K) ≠ 0) (he : (2 : K) ^ (p / 2) = -1)
    (k : ℕ) (x : K) (hx : x ^ (2 ^ k) = 2) :
    x ^ (p ^ (2 ^ k) / 2) = -1 ∧
      ∀ m : ℕ, 0 < m → x ^ (p ^ m) = x → 2 ^ k ≤ m := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, pow_one] at hx ⊢
    exact ⟨hx ▸ he, fun _ hm _ => hm⟩
  | succ k ih =>
    let q := p ^ (2 ^ k)
    have hq : q % 4 = 1 := by
      unfold q
      rw [Nat.pow_mod, hp, one_pow]
      rfl
    have step : (x ^ 2) ^ (2 ^ k) = 2 := by
      rw [← pow_mul, mul_comm, ← pow_succ, hx]
    obtain ⟨sign, lower⟩ := ih (x ^ 2) step
    -- Here q is odd, so 2 * (q / 2) is q - 1.
    have sign' : x ^ (2 * (q / 2)) = -1 := by
      rw [pow_mul]
      exact sign
    constructor
    · have ho : Odd (q / 2 + 1) := ⟨q / 4, by omega⟩
      have eq : p ^ (2 ^ (k + 1)) = q ^ 2 := by rw [pow_succ, pow_mul]
      rw [eq, half_square hq, pow_mul, sign', ho.neg_one_pow]
    intro m hm fixed
    have fixed' : (x ^ 2) ^ (p ^ m) = x ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, fixed]
    have le := lower m hm fixed'
    have flip : x ^ q = -x := by
      calc
        x ^ q = x ^ (2 * (q / 2) + 1) := congrArg (x ^ ·) (by omega)
        _ = -x := by rw [pow_succ, sign', neg_one_mul]
    -- A period of x fixes its square. Equality with the old period is
    -- impossible, and any excess is itself a period of the square.
    rcases le.eq_or_lt with eq | lt
    · subst m
      have hn : x ≠ 0 := by
        intro hz
        rw [hz, zero_pow (by positivity)] at hx
        exact h2 hx.symm
      have hz : (2 : K) * x = 0 := by
        rw [two_mul]
        exact (eq_neg_iff_add_eq_zero.mp (fixed.symm.trans flip))
      exact (mul_ne_zero h2 hn hz).elim
    · have full : (x ^ 2) ^ (p ^ (2 ^ k)) = x ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul, flip, neg_sq]
      have rest : (x ^ 2) ^ (p ^ (m - 2 ^ k)) = x ^ 2 := by
        calc
          _ = ((x ^ 2) ^ (p ^ (2 ^ k))) ^ (p ^ (m - 2 ^ k)) := by rw [full]
          _ = _ := by rw [← pow_mul, ← pow_add, Nat.add_sub_of_le le, fixed']
      have := lower _ (by omega) rest
      rw [pow_succ]
      omega

/-- For primes congruent to five modulo eight, all the indicated binomials
are irreducible, including the linear case. -/
theorem binomial {p : ℕ} [Fact p.Prime] (h : p % 8 = 5) (k : ℕ) :
    Irreducible (X ^ (2 ^ k) - C (2 : ZMod p)) := by
  have ns : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  have nz : (2 : ZMod p) ≠ 0 := fun e => ns (e.symm ▸ IsSquare.zero)
  have he := (ZMod.pow_div_two_eq_neg_one_or_one p nz).resolve_left
    (fun e => ns ((ZMod.euler_criterion p nz).mpr e))
  have hm := monic_X_pow_sub_C (2 : ZMod p) (n := 2 ^ k) (by positivity)
  -- In the field cut out by any irreducible factor g, the residue of X
  -- must be fixed after natDegree g applications of Frobenius.
  obtain ⟨g, mg, ig, dg⟩ := exists_monic_irreducible_factor _
    (not_isUnit_of_natDegree_pos (X ^ (2 ^ k) - C (2 : ZMod p))
      (by rw [natDegree_X_pow_sub_C]; positivity))
  let : Fact (Irreducible g) := ⟨ig⟩
  let : Fintype (AdjoinRoot g) :=
    Fintype.ofEquiv _ (AdjoinRoot.powerBasisAux' mg).equivFun.toEquiv.symm
  have size : Fintype.card (AdjoinRoot g) = p ^ g.natDegree := by
    rw [Fintype.card_congr (AdjoinRoot.powerBasisAux' mg).equivFun.toEquiv,
        Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hr := AdjoinRoot.mk_eq_zero.mpr dg
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_ofNat, sub_eq_zero] at hr
  have he' := congrArg (AdjoinRoot.of g) he
  rw [map_pow, map_ofNat, map_neg, map_one] at he'
  have nz' : (2 : AdjoinRoot g) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using (AdjoinRoot.of g).injective.ne nz
  apply (associated_of_dvd_of_natDegree_le dg hm.ne_zero ?_).irreducible ig
  rw [natDegree_X_pow_sub_C]
  apply (period_bound (p := p) (by omega) nz' he' k _ hr).2 _ ig.natDegree_pos
  rw [← size, FiniteField.pow_card]

#print axioms binomial
end CompactFamily
