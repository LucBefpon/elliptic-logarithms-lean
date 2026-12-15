import Review.formal.GroupSolver
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Powerset

/-!
Selecting a radix at which every nonzero polynomial of degree below m
with coefficients in {-1, 0, 1} is a unit modulo the rough annihilator.
Only the proof uses prime factors of that annihilator. A polynomial is
specified by the difference of two subset sums. Overlapping subsets
are permitted, with cancellation at their intersection.
-/
namespace ECDLP.GroupReduction.Signed
open Finset Polynomial

variable {b m n p seed len j D : ℕ}

abbrev Pattern := Finset ℕ × Finset ℕ

def Valid (m : ℕ) (z : Pattern) : Prop :=
  z.1 ⊆ range m ∧ z.2 ⊆ range m ∧ z.1 ≠ z.2

def unsigned (D : ℕ) (a : Finset ℕ) := ∑ i ∈ a, D^i

/-- A nonnegative representative of the signed polynomial modulo n. -/
def weight (n D : ℕ) (z : Pattern) :=
  unsigned D z.1 + (n - unsigned D z.2 % n)

def Safe (m n D : ℕ) : Prop :=
  ∀ z : Pattern, Valid m z → (weight n D z).Coprime n

def trials (b m : ℕ) := b * (2^(2*m) * m) + 1

/-- The cutoff includes the older pairwise bound to simplify reuse. -/
def threshold (b m : ℕ) := 2 * trials b m + cutoff b

private def patterns (m : ℕ) : Finset Pattern :=
  ((range m).powerset ×ˢ (range m).powerset).filter (fun z => z.1 ≠ z.2)

private theorem mem_patterns {z : Pattern} : z ∈ patterns m ↔ Valid m z := by
  simp only [patterns, mem_filter, mem_product, mem_powerset, Valid, and_assoc]

private theorem patterns_card (m : ℕ) : (patterns m).card ≤ 2^(2*m) := by
  unfold patterns
  refine (card_filter_le _ _).trans ?_
  rw [card_product, card_powerset, card_range, two_mul, pow_add]

noncomputable def polynomial (p : ℕ) (z : Pattern) : (ZMod p)[X] :=
  (∑ i ∈ z.1, X^i) - ∑ i ∈ z.2, X^i

theorem polynomial_coeff (p : ℕ) (z : Pattern) (i : ℕ) :
    (polynomial p z).coeff i =
      (if i ∈ z.1 then 1 else 0) - (if i ∈ z.2 then 1 else 0) := by
  simp [polynomial, coeff_X_pow]

theorem polynomial_ne_zero (hp : p.Prime) {z : Pattern} (valid : Valid m z) :
    polynomial p z ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro h
  apply valid.2.2
  ext i
  have eq := polynomial_coeff p z i
  rw [h, coeff_zero] at eq
  by_cases a : i ∈ z.1 <;> by_cases c : i ∈ z.2 <;> simp [a, c] at eq ⊢

theorem polynomial_degree (p : ℕ) {z : Pattern} (valid : Valid m z) :
    (polynomial p z).natDegree ≤ m := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_X_pow_le i).trans (mem_range.mp (valid.1 hi)).le
  · exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_X_pow_le i).trans (mem_range.mp (valid.2.1 hi)).le

theorem weight_eval (hn : 0 < n) (pd : p ∣ n) (D : ℕ) (z : Pattern) :
    (weight n D z : ZMod p) = (polynomial p z).eval (D : ZMod p) := by
  have modEq : ((unsigned D z.2 % n : ℕ) : ZMod p) = (unsigned D z.2 : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq _ _).of_dvd pd)
  rw [weight, Nat.cast_add, Nat.cast_sub (Nat.mod_lt _ hn).le, modEq,
    (ZMod.natCast_eq_zero_iff _ _).mpr pd, zero_sub, ← sub_eq_add_neg]
  simp [unsigned, polynomial, eval_finsetSum]

private def fails (seed len n p : ℕ) (z : Pattern) : Finset ℕ :=
  (range len).filter fun j => p ∣ weight n (candidate seed j) z

private theorem fails_card (seed : ℕ) (hn : 0 < n) (hp : p.Prime) (pd : p ∣ n)
    {z : Pattern} (valid : Valid m z) (space : 2*len ≤ p) :
    (fails seed len n p z).card ≤ m := by
  let _ : Fact p.Prime := ⟨hp⟩
  have nz := polynomial_ne_zero hp valid
  let f := polynomial p z
  have le : (fails seed len n p z).card ≤ f.roots.toFinset.card := by
    apply card_le_card_of_injOn (fun j => (candidate seed j : ZMod p))
    · intro j hj
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots nz).mpr
      rw [IsRoot, ← weight_eval hn pd]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (mem_filter.mp hj).2
    · intro x hx y hy eq
      exact candidate_inj space (mem_range.mp (mem_filter.mp hx).1)
        (mem_range.mp (mem_filter.mp hy).1) eq
  exact le.trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (polynomial_degree _ valid)))

private def bad (b m seed n : ℕ) : Finset ℕ :=
  n.primeFactors.biUnion fun p =>
    (patterns m).biUnion (fails seed (trials b m) n p)

private theorem bad_card (seed : ℕ) (hn : 0 < n) (size : n ≤ 2^b)
    (rough : Rough (threshold b m) n) : (bad b m seed n).card < trials b m := by
  have bound (p : ℕ) (mem : p ∈ n.primeFactors) :
      ((patterns m).biUnion (fails seed (trials b m) n p)).card ≤ 2^(2*m) * m := by
    obtain ⟨hp, pd, _⟩ := Nat.mem_primeFactors.mp mem
    have big := rough p hp pd
    have spacing : 2 * trials b m ≤ p := (Nat.le_add_right _ _).trans big.le
    calc
      _ ≤ ∑ z ∈ patterns m, (fails seed (trials b m) n p z).card := card_biUnion_le
      _ ≤ ∑ _ ∈ patterns m, m :=
        sum_le_sum fun z hz => fails_card seed hn hp pd (mem_patterns.mp hz) spacing
      _ = (patterns m).card * m := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right m (patterns_card m)
  calc
    _ ≤ ∑ p ∈ n.primeFactors, ((patterns m).biUnion
        (fails seed (trials b m) n p)).card := card_biUnion_le
    _ ≤ ∑ _ ∈ n.primeFactors, 2^(2*m) * m := sum_le_sum bound
    _ = n.primeFactors.card * (2^(2*m) * m) := by rw [sum_const, smul_eq_mul]
    _ ≤ b * (2^(2*m) * m) := Nat.mul_le_mul_right _ (primeFactors_card_le hn size)
    _ < trials b m := Nat.lt_succ_self _

/-- A single progression suffices simultaneously for all coefficient
patterns and all prime divisors of the annihilator. -/
theorem exists_safe (seed : ℕ) (hn : 0 < n) (size : n ≤ 2^b)
    (rough : Rough (threshold b m) n) :
    ∃ j < trials b m, Safe m n (candidate seed j) := by
  have few : (bad b m seed n).card < (range (trials b m)).card := by
    rw [card_range]
    exact bad_card seed hn size rough
  obtain ⟨j, mem, good⟩ := exists_mem_notMem_of_card_lt_card few
  refine ⟨j, mem_range.mp mem, ?_⟩
  intro z valid
  by_contra fail
  obtain ⟨p, prime, dvd⟩ := Nat.exists_prime_and_dvd
    (show (weight n (candidate seed j) z).gcd n ≠ 1 from fail)
  have d1 := dvd.trans (Nat.gcd_dvd_left _ _)
  have d2 := dvd.trans (Nat.gcd_dvd_right _ _)
  exact good (mem_biUnion.mpr ⟨p, prime.mem_primeFactors d2 hn.ne',
    mem_biUnion.mpr ⟨z, mem_patterns.mpr valid, mem_filter.mpr ⟨mem, d1⟩⟩⟩)

end ECDLP.GroupReduction.Signed
