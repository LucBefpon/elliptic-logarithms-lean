import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Factors

/-!
# Unbounded primes congruent to five modulo eight

An elementary source of characteristics for the compact encoding example.
We use the prime factorization with multiplicity of a square plus one.
-/

namespace CompactFamily
set_option autoImplicit false

/-- Product of the first `n` positive odd integers. -/
private def odds : ℕ → ℕ
  | 0 => 1
  | n + 1 => (2 * n + 1) * odds n

private theorem odds_mod (n : ℕ) : odds n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [odds, Nat.mul_mod, ih, show (2 * n + 1) % 2 = 1 by omega]

private theorem dvd_odds {j n : ℕ} (h : j < n) : 2 * j + 1 ∣ odds n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [odds]
    by_cases he : j = n
    · subst j
      exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih (by omega)) _

private theorem prod_mod (xs : List ℕ) (h : ∀ p ∈ xs, p % 8 = 1) :
    xs.prod % 8 = 1 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [List.prod_cons, Nat.mul_mod, h p (by simp), ih (fun q hq => h q (by simp [hq]))]

/-- There are arbitrarily large primes congruent to five modulo eight. -/
theorem primes (N : ℕ) : ∃ p : ℕ, p.Prime ∧ N < p ∧ p % 8 = 5 := by
  let R := odds (N + 1)
  let M := (2 * R) ^ 2 + 1
  have hR : R ^ 2 % 2 = 1 := by
    rw [pow_two, Nat.mul_mod, show R % 2 = 1 from odds_mod _]
  have hM : M % 8 = 5 := by
    unfold M
    rw [mul_pow, show 2 ^ 2 = (4 : ℕ) by rfl]
    omega
  -- Without such a prime, every prime factor would be 1 modulo 8.
  by_contra h
  have hprod : M.primeFactorsList.prod % 8 = 1 := by
    apply prod_mod
    intro p hp
    obtain ⟨hprime, hd⟩ := (Nat.mem_primeFactorsList (show M ≠ 0 by omega)).mp hp
    have hodd : p % 2 = 1 := by
      have h2 : ¬ 2 ∣ p := fun hd2 => (show ¬ 2 ∣ M by omega) (hd2.trans hd)
      omega
    -- Every odd p ≤ N divides R, so cannot divide M.
    have hlarge : N < p := by
      by_contra hn
      have hRp : p ∣ R := by
        have he : 2 * (p / 2) + 1 = p := by omega
        simpa only [he] using
          (dvd_odds (j := p / 2) (n := N + 1) (by omega))
      have hs : p ∣ (2 * R) ^ 2 := dvd_pow (dvd_mul_of_dvd_right hRp 2) (by decide)
      exact hprime.not_dvd_one ((Nat.dvd_add_right hs).mp hd)
    have : Fact p.Prime := ⟨hprime⟩
    have hz : ((2 * R : ℕ) : ZMod p) ^ 2 = -1 := by
      have hzero := (ZMod.natCast_eq_zero_iff _ p).mpr hd
      unfold M at hzero
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hzero
      exact eq_neg_of_add_eq_zero_left hzero
    have h4 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hz
    have h5 : p % 8 ≠ 5 := fun h5 => h ⟨p, hprime, hlarge, h5⟩
    omega
  rw [Nat.prod_primeFactorsList (by omega)] at hprod
  omega

#print axioms primes
end CompactFamily
