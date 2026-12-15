import Review.formal.CRTRound
import Mathlib.Data.Nat.Choose.Factorization

/-!
A concrete polynomial interval of auxiliary primes, proved using the
prime-power divisors of a central binomial coefficient. Ineligible
candidates use modulus one. No list of primes is stored.
-/

namespace ECDLP.SignedCRT
open Finset Nat

/-- Test all d in [2,k+1] in descending order. -/
def trial (i : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => if i%(k+2)=0 then false else trial i k

theorem trial_iff (i k : ℕ) :
    trial i k = true ↔ ∀ d, 2 ≤ d → d ≤ k+1 → ¬d ∣ i := by
  induction k with
  | zero => simp [trial]; omega
  | succ k ih =>
    rw [trial]
    split
    · rename_i h
      exact iff_of_false (by decide) (fun bad => bad (k+2) (by omega) (by omega)
        (Nat.dvd_of_mod_eq_zero h))
    · rename_i h
      rw [ih]
      refine ⟨fun a d h1 h2 => ?_, fun a d h1 h2 => a _ h1 (by omega)⟩
      by_cases e : d = k+2
      · subst d; exact mt Nat.mod_eq_zero_of_dvd h
      · exact a _ h1 (by omega)

def primeTest (i : ℕ) : Bool := if i < 2 then false else trial i (i-2)

theorem primeTest_iff {i : ℕ} : primeTest i = true ↔ i.Prime := by
  unfold primeTest
  rw [prime_def_lt']
  split
  · rename_i h; simp [Nat.not_le.mpr h]
  · rename_i h
    rw [trial_iff, and_iff_right (le_of_not_gt h)]
    exact ⟨fun a d h1 h2 => a _ h1 (by omega), fun a d h1 h2 => a _ h1 (by omega)⟩

def aux (cut i : ℕ) : ℤ := if cut < i ∧ primeTest i then i else 1

theorem aux_eq (cut i : ℕ) : aux cut i = if cut < i ∧ i.Prime then i else 1 := by
  simp [aux, primeTest_iff]

theorem aux_good (cut n : ℕ) : Good (aux cut) n := by
  constructor
  · intro i _
    rw [aux_eq]
    split
    · rename_i h; exact_mod_cast h.2.pos
    · decide
  intro i _ j _ ne
  change IsCoprime (aux cut i) (aux cut j)
  rw [aux_eq, aux_eq]
  split
  · rename_i h
    split
    · rename_i hj
      rw [Int.isCoprime_iff_nat_coprime]
      simpa using (Nat.coprime_primes h.2 hj.2).mpr ne
    · exact isCoprime_one_right
  · exact isCoprime_one_left

def bound (u : ℕ) := 2*(8*u^2)+1

theorem many (u : ℕ) (hu : 0 < u) :
    u < ((range (bound u)).filter Nat.Prime).card := by
  let m := 8*u^2
  have big : 4 ≤ m := by unfold m; nlinarith
  have h : 2^m < centralBinom m := by
    apply lt_of_mul_lt_mul_left _ (by omega : 0 ≤ m)
    calc
      m * 2^m ≤ 2^m * 2^m := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 4^m := by rw [←mul_pow]; rfl
      _ < m * centralBinom m := four_pow_lt_mul_centralBinom _ big
  let s := (range (bound u)).filter Nat.Prime
  have up : centralBinom m ≤ (2*m)^s.card := by
    rw [←prod_pow_factorization_centralBinom, ←Finset.prod_const]
    change (∏ p ∈ range (bound u), p ^ (centralBinom m).factorization p) ≤ _
    rw [←prod_filter_of_ne (p:=Nat.Prime) (by
      intro p _ hne
      by_contra hh
      simp [factorization_eq_zero_of_not_prime _ hh] at hne)]
    apply prod_le_prod
    intro p _
    exact Nat.pow_factorization_choose_le (n:=2*m) (k:=m) (p:=p) (by omega)
  have low : (2*m)^u ≤ 2^m := by
    have est : 2*m ≤ 2^(4+2*u) := by
      rw [pow_add, mul_comm 2 u, pow_mul]
      calc
        2*m = 2^4 * u^2 := by unfold m; ring
        _ ≤ 2^4 * (2^u)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    refine (Nat.pow_le_pow_left est u).trans ?_
    rw [←pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    unfold m
    nlinarith
  by_contra! f
  exact (not_lt.mpr (up.trans ((Nat.pow_le_pow_right (by omega) f).trans low))) h

/-- Exclude all unsuitable small characteristics and still have enough
moduli to cover any H-bit signed integer, with three guard bits. -/
def span (cut H : ℕ) := bound (cut+H+4)

theorem room (cut H : ℕ) : 8 * (2:ℤ)^H ≤ modulus (aux cut) (span cut H) := by
  let b := span cut H
  let s := (range b).filter Nat.Prime
  let t := (range b).filter fun i => cut < i ∧ i.Prime
  have cnt : H+3 ≤ t.card := by
    have sub : s ⊆ t ∪ range (cut+1) := by
      intro i hi
      obtain ⟨m,h⟩ := mem_filter.mp hi
      by_cases e : cut < i
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨m,e,h⟩))
      · exact mem_union.mpr (.inr (mem_range.mpr (by omega)))
    have a := (card_le_card sub).trans (card_union_le _ _)
    rw [card_range] at a
    have m : cut+H+4 < s.card := many _ (by omega)
    omega
  have lo : 2^(H+3) ≤ ∏ i ∈ t, i := by
    refine (Nat.pow_le_pow_right (by decide : 0<2) cnt).trans ?_
    rw [← prod_const]
    exact prod_le_prod (fun _ hi => (mem_filter.mp hi).2.2.two_le)
  have e : modulus (aux cut) b = ((∏ i ∈ t, i : ℕ) : ℤ) := by
    unfold modulus t
    rw [prod_filter]
    simp [aux_eq]
  rw [e, show (8:ℤ)*2^H = 2^(H+3) by rw [pow_add,mul_comm]; rfl]
  exact_mod_cast lo

def fromPrimes (p : ℤ) (cut H : ℕ) (r : ℕ → ℤ) :=
  residue p (aux cut) (fun i => if aux cut i = 1 then 0 else r i) (span cut H)

theorem fromPrimes_eq (p : ℤ) {cut H : ℕ} (r : ℕ → ℤ) {z : ℤ}
    (h : |z| ≤ 2^H)
    (read : ∀ i, cut < i → i < span cut H → i.Prime → r i ≡ z [ZMOD (i:ℤ)]) :
    fromPrimes p cut H r = z%p := by
  refine recover p (aux_good _ _) (le_trans (by gcongr) (room cut H)) ?_
  intro i hi
  rw [aux_eq]
  split
  · rename_i e
    rw [ite_eq_right (by have := e.2.two_le; omega)]
    exact read _ e.1 hi e.2
  · simp [Int.ModEq]

end ECDLP.SignedCRT
