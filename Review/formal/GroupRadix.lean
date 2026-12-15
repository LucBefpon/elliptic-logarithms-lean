import Review.formal.GroupCollision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith

/-!
Choosing a radix from a short progression without factoring the residual
annihilator. Prime divisors and polynomial roots enter the proof only.
Excluding X^(2i) = 1 handles both signs for the i-th power.
-/

namespace ECDLP.GroupReduction
open Finset

variable {G : Type*} [AddCommGroup G] {P Q : G}
variable {T n p b m d w seed len i j : ℕ}

def Rough (T n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → T < p

def candidate (seed j : ℕ) : ℕ := seed + 2*j

def rootBudget (m : ℕ) := ∑ i ∈ range m, 2*(i+1)

def trialCount (b m : ℕ) := b + 2 * rootBudget m + 1

def cutoff (b : ℕ) := 100 * (b+2)^2

theorem rootBudget_le (m : ℕ) : rootBudget m ≤ 2*m*m := by
  have h := sum_le_card_nsmul (range m) (fun i => 2*(i+1)) (2*m)
    (fun i hi => Nat.mul_le_mul_left _ (show i+1 ≤ m from mem_range.mp hi))
  rw [card_range, smul_eq_mul, Nat.mul_comm m] at h
  exact h

theorem trialCount_small (hm : m ≤ 2*b) : 2 * trialCount b m ≤ cutoff b := by
  have h := rootBudget_le m
  have sq := Nat.mul_le_mul hm hm
  unfold trialCount cutoff
  nlinarith

theorem primeFactors_card_le (hn : 0 < n) (bits : n ≤ 2 ^ b) :
    n.primeFactors.card ≤ b := by
  have prod : (∏ _ ∈ n.primeFactors, 2) ≤ ∏ r ∈ n.primeFactors, r :=
    prod_le_prod fun r hr => (Nat.mem_primeFactors.mp hr).1.two_le
  rw [prod_const] at prod
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (prod.trans ((Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)).trans bits))

theorem candidate_inj (spacing : 2*len ≤ p) (hi : i < len) (hj : j < len)
    (e : (candidate seed i : ZMod p) = (candidate seed j : ZMod p)) :
    i = j := by
  have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mp e
  have small := (Nat.ModEq.add_left_cancel' seed eq).eq_of_lt_of_lt (by omega) (by omega)
  omega

private def rootIndices (seed len p d c : ℕ) : Finset ℕ :=
  (range len).filter fun j => (candidate seed j : ZMod p)^d = (c : ZMod p)

private theorem rootIndices_card (seed c : ℕ) (hp : p.Prime)
    (spacing : 2*len ≤ p) (hd : 0 < d) :
    (rootIndices seed len p d c).card ≤ d := by
  let _ : Fact p.Prime := ⟨hp⟩
  let roots := Polynomial.nthRoots d (c : ZMod p)
  have h : (rootIndices seed len p d c).card ≤ roots.toFinset.card := by
    apply card_le_card_of_injOn (fun j => (candidate seed j : ZMod p))
    · intro j hj
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hd).mpr (mem_filter.mp hj).2)
    · intro x hx y hy eq
      exact candidate_inj spacing (mem_range.mp (mem_filter.mp hx).1)
        (mem_range.mp (mem_filter.mp hy).1) eq
  exact h.trans ((Multiset.toFinset_card_le roots).trans (Polynomial.card_nthRoots d _))

private def unitFailures (seed len n : ℕ) : Finset ℕ :=
  n.primeFactors.biUnion fun p => rootIndices seed len p 1 0

private def powerFailures (seed len m p : ℕ) : Finset ℕ :=
  (range m).biUnion fun i => rootIndices seed len p (2*(i+1)) 1

private theorem unitFailures_card (seed : ℕ) (hn : 0 < n) (bits : n ≤ 2 ^ b)
    (rough : Rough T n) (short : 2*len ≤ T) :
    (unitFailures seed len n).card ≤ b := by
  calc
    _ ≤ ∑ p ∈ n.primeFactors, (rootIndices seed len p 1 0).card := card_biUnion_le
    _ ≤ ∑ _ ∈ n.primeFactors, 1 := by
      apply sum_le_sum
      intro p h
      obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp h
      exact rootIndices_card _ _ prime (short.trans (rough _ prime dvd).le) (by decide)
    _ = n.primeFactors.card := by simp
    _ ≤ b := primeFactors_card_le hn bits

private theorem powerFailures_card (seed m : ℕ) (hp : p.Prime) (spacing : 2*len ≤ p) :
    (powerFailures seed len m p).card ≤ rootBudget m := by
  apply card_biUnion_le.trans
  exact sum_le_sum fun i _ => rootIndices_card _ _ hp spacing (by omega)

private theorem outside_units (hn : 0 < n) (hj : j < len)
    (outside : j ∉ unitFailures seed len n) : (candidate seed j).Coprime n := by
  by_contra bad
  obtain ⟨p, prime, dvd⟩ :=
    Nat.exists_prime_and_dvd (show (candidate seed j).gcd n ≠ 1 from bad)
  have d1 := dvd.trans (Nat.gcd_dvd_left _ _)
  have d2 := dvd.trans (Nat.gcd_dvd_right _ _)
  apply outside
  refine mem_biUnion.mpr ⟨p, prime.mem_primeFactors d2 hn.ne', ?_⟩
  apply mem_filter.mpr
  exact ⟨mem_range.mpr hj, by rw [pow_one, Nat.cast_zero, ZMod.natCast_eq_zero_iff]; exact d1⟩

private theorem outside_powers (dvd : p ∣ addOrderOf P) (hj : j < len)
    (outside : j ∉ powerFailures seed len m p) : Avoids (candidate seed j) m P := by
  intro t ht hm
  cases t with
  | zero => omega
  | succ i =>
    have nofix : (candidate seed j ^ (2*(i+1))) • P ≠ P := by
      intro hit
      have eq : candidate seed j ^ (2*(i+1)) ≡ 1 [MOD p] := by
        apply Nat.ModEq.of_dvd dvd
        rw [← nsmul_eq_nsmul_iff_modEq, hit, one_smul]
      apply outside
      refine mem_biUnion.mpr ⟨i, mem_range.mpr hm, mem_filter.mpr ⟨mem_range.mpr hj, ?_⟩⟩
      rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
      exact eq
    rw [two_mul, pow_add, mul_smul] at nofix
    constructor
    · intro e
      exact nofix (by rw [e, e])
    · intro e
      exact nofix (by rw [e, smul_neg, e, neg_neg])

/-- One prime per nonzero point controls every within-family collision.
The primes are existential witnesses in the proof, never solver inputs. -/
theorem exists_candidate (seed m : ℕ) (hn : 0 < n) (bits : n ≤ 2 ^ b)
    (rough : Rough T n) (short : 2 * trialCount b m ≤ T)
    (hp : n • P = 0) (hq : n • Q = 0) (pn : P ≠ 0) (qn : Q ≠ 0) :
    ∃ j < trialCount b m, (candidate seed j).Coprime n ∧
      Avoids (candidate seed j) m P ∧ Avoids (candidate seed j) m Q := by
  let len := trialCount b m
  obtain ⟨p, pp, pd⟩ := Nat.exists_prime_and_dvd
    (show addOrderOf P ≠ 1 from fun h => pn (AddMonoid.addOrderOf_eq_one_iff.mp h))
  obtain ⟨q, qp, qd⟩ := Nat.exists_prime_and_dvd
    (show addOrderOf Q ≠ 1 from fun h => qn (AddMonoid.addOrderOf_eq_one_iff.mp h))
  have pbig := rough p pp (pd.trans (addOrderOf_dvd_of_nsmul_eq_zero hp))
  have qbig := rough q qp (qd.trans (addOrderOf_dvd_of_nsmul_eq_zero hq))
  let U := unitFailures seed len n
  let A := powerFailures seed len m p
  let B := powerFailures seed len m q
  have hu : U.card ≤ b := unitFailures_card seed hn bits rough short
  have ha : A.card ≤ rootBudget m := powerFailures_card seed m pp (short.trans pbig.le)
  have hb : B.card ≤ rootBudget m := powerFailures_card seed m qp (short.trans qbig.le)
  have few : (U ∪ A ∪ B).card < (range len).card := by
    rw [card_range]
    have h1 := card_union_le U A
    have h2 := card_union_le (U ∪ A) B
    change (U ∪ A ∪ B).card < b + 2 * rootBudget m + 1
    omega
  obtain ⟨j, mem, good⟩ := exists_mem_notMem_of_card_lt_card few
  have hj := mem_range.mp mem
  rw [mem_union, mem_union, not_or, not_or] at good
  exact ⟨j, hj, outside_units hn hj good.1.1, outside_powers pd hj good.1.2,
    outside_powers qd hj good.2⟩

/-- The odd seed 2^w+1 preserves the digit-size bound. -/
theorem candidate_size (hw : 0 < w) (size : b+1 ≤ 2^w) (hm : m ≤ 2*b)
    (hj : j < trialCount b m) :
    Odd (candidate (2^w+1) j) ∧ 2^w < candidate (2^w+1) j ∧
      candidate (2^w+1) j < 2^(2*w+9) := by
  unfold candidate
  refine ⟨?_, by omega, ?_⟩
  · cases w with
    | zero => omega
    | succ w =>
      refine ⟨2^w+j, ?_⟩
      rw [Nat.pow_succ]
      omega
  · have short := trialCount_small hm
    unfold cutoff at short
    have sb : b+2 ≤ 2*(2^w) := by omega
    have sq := Nat.mul_le_mul sb sb
    rw [pow_add, Nat.mul_comm 2 w, pow_mul]
    change 2^w+1+2*j < (2^w)^2 * 512
    nlinarith [Nat.two_pow_pos w]

theorem radix_room {D : ℕ} (hd : 0 < d) (bits : b ≤ w*d) (wide : 2^w < D) :
    2^b < D^d := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) bits
  rw [pow_mul] at h
  exact lt_of_le_of_lt h (Nat.pow_lt_pow_left wide hd.ne')

variable [DecidableEq G]

def testPowers (D m : ℕ) (P : G) : Bool :=
  (List.range m).all fun i => decide ((D^(i+1)) • P ≠ P ∧ (D^(i+1)) • P ≠ -P)

theorem testPowers_iff (D m : ℕ) (P : G) : testPowers D m P = true ↔ Avoids D m P := by
  simp only [testPowers, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h t ht hm
    cases t with
    | zero => omega
    | succ i => exact h i hm
  · exact fun h i hi => h (i+1) (Nat.succ_pos _) hi

def passes (D n m : ℕ) (P Q : G) : Bool :=
  decide (D.Coprime n) && testPowers D m P && testPowers D m Q

theorem passes_iff (D n m : ℕ) (P Q : G) :
    passes D n m P Q = true ↔ D.Coprime n ∧ Avoids D m P ∧ Avoids D m Q := by
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq, testPowers_iff, and_assoc]

/-- The enumerated indices and gcd tests do not use a factorization. -/
def chooseRadix (b m seed n : ℕ) (P Q : G) : Option ℕ :=
  ((List.range (trialCount b m)).find? fun j => passes (candidate seed j) n m P Q).map
    (candidate seed)

theorem chooseRadix_correct (seed : ℕ) (hn : 0 < n) (bits : n ≤ 2^b)
    (rough : Rough (cutoff b) n) (hm : m ≤ 2*b)
    (hp : n • P = 0) (hq : n • Q = 0) (pn : P ≠ 0) (qn : Q ≠ 0) :
    ∃ j < trialCount b m, chooseRadix b m seed n P Q = some (candidate seed j) ∧
      (candidate seed j).Coprime n ∧ Avoids (candidate seed j) m P ∧
      Avoids (candidate seed j) m Q := by
  rw [chooseRadix]
  cases e : (List.range (trialCount b m)).find? (fun j => passes (candidate seed j) n m P Q) with
  | none =>
    obtain ⟨j, hj, good⟩ := exists_candidate seed m hn bits rough (trialCount_small hm) hp hq pn qn
    exact False.elim (List.find?_eq_none.mp e j (List.mem_range.mpr hj)
      ((passes_iff _ _ _ _ _).mpr good))
  | some j =>
    have good := List.find?_some e
    exact ⟨j, List.mem_range.mp (List.mem_of_find?_eq_some e), rfl,
      (passes_iff _ _ _ _ _).mp good⟩

end ECDLP.GroupReduction
