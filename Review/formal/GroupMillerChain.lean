import Review.formal.GroupDigits
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.CharP.Defs

/-!
A Miller chain evaluated on the first two leading coefficients at infinity.
The algorithm retains one point and one field element per recursive step.
Its proof uses integral ideals. No ideal or function-field calculation is
an input to the algorithm.
-/
namespace ECDLP.GroupReduction.Miller

open Ideal

variable {G R K : Type*} [AddCommGroup G] [DecidableEq G] [Field K]

/-- The slope is zero on a vertical line or when either input is zero. -/
def join (s : G → G → K) (A B : G × K) : G × K :=
  (A.1 + B.1, A.2 + B.2 + s A.1 B.1)

/-- One recursive call with half the index. -/
def chain (s : G → G → K) (P : G) (n : ℕ) : G × K :=
  if hn : n = 0 then (0, 0)
  else
    let B := chain s P (n/2)
    let D := join s B B
    if n % 2 = 1 then join s D (P, 0) else D
termination_by n
decreasing_by omega

def digit (s : G → G → K) (decode : K → ℕ) (p : ℕ) (U V : G) : Option ℕ :=
  let k := decode ((chain s V p).2 / (chain s U p).2)
  if k < p ∧ k • U = V then some k else none

/-- Pole order contributed by a finite point. -/
def wt (P : G) : ℕ := if P = 0 then 0 else 1

variable [CommRing R] [IsDomain R]

/-- A numerator and denominator for the one-step addition formula,
including their pole orders and first normalized coefficients. -/
structure Law (I : G → Ideal R) (s : G → G → K)
    (ord : R → ℕ) (jet : R → K) : Prop where
  infinity : I 0 = 1
  order_one : ord 1 = 0
  jet_one : jet 1 = 0
  order_mul : ∀ {a b}, a ≠ 0 → b ≠ 0 → ord (a * b) = ord a + ord b
  jet_mul : ∀ {a b}, a ≠ 0 → b ≠ 0 → jet (a * b) = jet a + jet b
  jet_unit : ∀ a, IsUnit a → jet a = 0
  line : ∀ P Q, ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧
    I P * I Q * span {b} = I (P+Q) * span {a} ∧
    ord a + wt (P+Q) = ord b + wt P + wt Q ∧ jet a = jet b + s P Q

variable {I : G → Ideal R} {s : G → G → K} {ord : R → ℕ} {jet : R → K}

/-- An invariant for an arbitrary multiplication chain starting at P. -/
def Cert (I : G → Ideal R) (ord : R → ℕ) (jet : R → K)
    (P : G) (n : ℕ) (B : G × K) : Prop :=
  B.1 = n • P ∧ ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧
    I P ^ n * span {b} = I B.1 * span {a} ∧
    ord a + wt B.1 = ord b + n * wt P ∧ jet a = jet b + B.2

namespace Law
variable (L : Law I s ord jet)
include L

lemma start (P : G) : Cert I ord jet P 0 (0, 0) :=
  ⟨by simp, 1, 1, one_ne_zero, one_ne_zero, by simp [L.infinity], by simp [wt], by simp⟩

omit L in
lemma base (P : G) : Cert I ord jet P 1 (P, 0) :=
  ⟨by simp, 1, 1, one_ne_zero, one_ne_zero, by simp, by simp, by simp⟩

lemma join_cert {P : G} {m n : ℕ} {A B : G × K}
    (hA : Cert I ord jet P m A) (hB : Cert I ord jet P n B) :
    Cert I ord jet P (m+n) (join s A B) := by
  obtain ⟨hA, a, b, ha, hb, iA, dA, jA⟩ := hA
  obtain ⟨hB, c, d, hc, hd, iB, dB, jB⟩ := hB
  obtain ⟨e, f, he, hf, iC, dC, jC⟩ := L.line A.1 B.1
  refine ⟨by simp [join, hA, hB, add_smul], a*c*e, b*d*f,
    mul_ne_zero (mul_ne_zero ha hc) he, mul_ne_zero (mul_ne_zero hb hd) hf, ?_, ?_, ?_⟩
  · simp only [join, pow_add, ← span_singleton_mul_span_singleton]
    calc
      _ = (I P ^ m * span {b}) * (I P ^ n * span {d}) * span {f} := by ac_rfl
      _ = (I A.1 * I B.1 * span {f}) * (span {a} * span {c}) := by rw [iA, iB]; ac_rfl
      _ = _ := by rw [iC]; ac_rfl
  · simp only [join, L.order_mul (mul_ne_zero ha hc) he, L.order_mul ha hc,
      L.order_mul (mul_ne_zero hb hd) hf, L.order_mul hb hd, add_mul]
    omega
  · simp only [join, L.jet_mul (mul_ne_zero ha hc) he, L.jet_mul ha hc,
      L.jet_mul (mul_ne_zero hb hd) hf, L.jet_mul hb hd, jA, jB, jC]
    ac_rfl

lemma chain_cert (P : G) (n : ℕ) : Cert I ord jet P n (chain s P n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [chain]
    split
    · rename_i hn
      subst n
      exact L.start _
    · have h := ih (n/2) (by omega)
      have d := L.join_cert h h
      dsimp only
      split
      · simpa only [show n/2 + n/2 + 1 = n by omega] using L.join_cert d (base P)
      · simpa only [show n/2 + n/2 = n by omega] using d

/-- At a killing index the denominator cancels integrally. -/
theorem principal {P : G} {n : ℕ} (kill : n • P = 0) :
    ∃ f : R, f ≠ 0 ∧ I P ^ n = span {f} ∧ ord f = n * wt P ∧
      jet f = (chain s P n).2 := by
  obtain ⟨h, a, b, ha, hb, ideals, deg, ratio⟩ := L.chain_cert P n
  rw [h, kill, L.infinity, one_mul] at ideals
  rw [h, kill, show wt (0 : G) = 0 by simp [wt], add_zero] at deg
  have div : b ∣ a := by
    rw [← mem_span_singleton, ← span_singleton_le_iff_mem, ← ideals]
    exact Ideal.mul_le_right
  obtain ⟨f, rfl⟩ := div
  have hf := right_ne_zero_of_mul ha
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · apply (Ideal.span_singleton_mul_left_inj hb).mp
    rw [ideals, span_singleton_mul_span_singleton, mul_comm]
  · rwa [L.order_mul hb hf, Nat.add_left_cancel_iff] at deg
  · rwa [L.jet_mul hb hf, add_right_inj] at ratio

lemma jet_same {a b : R} (ha : a ≠ 0) (h : span {a} = span {b}) : jet a = jet b := by
  obtain ⟨u, rfl⟩ := span_singleton_eq_span_singleton.mp h
  rw [L.jet_mul ha u.ne_zero, L.jet_unit _ u.isUnit, add_zero]

lemma jet_pow {a : R} (ha : a ≠ 0) (n : ℕ) : jet (a ^ n) = (n : K) * jet a := by
  induction n with
  | zero => simp [L.jet_one]
  | succ n ih => rw [pow_succ, L.jet_mul (pow_ne_zero _ ha) ha, ih, Nat.cast_succ,
      add_mul, one_mul]

/-- Raising a chain identity to the characteristic eliminates both
auxiliary functions after passing to the normalized coefficient. -/
theorem linear {p : ℕ} [CharP K p] {P : G} (kill : p • P = 0) (k : ℕ) :
    (chain s (k • P) p).2 = (k : K) * (chain s P p).2 := by
  obtain ⟨f, hf, iF, _, jF⟩ := L.principal kill
  have h : p • (k • P) = 0 := by rw [smul_comm, kill, smul_zero]
  obtain ⟨g, hg, iG, _, jG⟩ := L.principal h
  obtain ⟨E, a, b, ha, hb, ih, _, _⟩ := L.chain_cert P k
  have eq := congrArg (fun J : Ideal R => J ^ p) ih
  rw [E, mul_pow, mul_pow, pow_right_comm, iF, iG, span_singleton_pow,
    span_singleton_pow, span_singleton_pow, span_singleton_mul_span_singleton,
    span_singleton_mul_span_singleton] at eq
  have e := L.jet_same (mul_ne_zero (pow_ne_zero _ hf) (pow_ne_zero _ hb)) eq
  rw [L.jet_mul (pow_ne_zero _ hf) (pow_ne_zero _ hb),
    L.jet_mul hg (pow_ne_zero _ ha), L.jet_pow hf, L.jet_pow hb, L.jet_pow ha,
    CharP.cast_eq_zero K p, zero_mul, zero_mul, add_zero, add_zero, jF, jG] at e
  exact e.symm

/-- No rank or subgroup promise on the target is used. -/
theorem digit_correct {p : ℕ} [CharP K p] (hp : 0 < p)
    {decode : K → ℕ} (hd : ∀ k < p, decode (k : K) = k)
    (nz : ∀ P, addOrderOf P = p → ∀ f : R, f ≠ 0 → I P ^ p = span {f} →
      ord f = p → jet f ≠ 0) :
    DigitSpec p (digit s decode p) := by
  intro U V hU _
  have kill : p • U = 0 := by rw [← hU, addOrderOf_nsmul_eq_zero]
  have ratio_ne : (chain s U p).2 ≠ 0 := by
    by_cases hu : U = 0
    · subst U
      have h1 : p = 1 := by simpa using hU.symm
      exact False.elim (one_ne_zero (show (1 : K) = 0 by
        simpa [h1] using CharP.cast_eq_zero K p))
    obtain ⟨f, hf, ef, of', jf⟩ := L.principal kill
    rw [← jf]
    exact nz U hU f hf ef (by simpa [wt, hu] using of')
  simp only [digit]
  split
  · rename_i ok
    exact ⟨by rw [hU]; exact ok.1, ok.2⟩
  · rename_i bad
    intro k hit
    apply bad
    have hit' : (k % p) • U = V := by rw [← hU, mod_addOrderOf_nsmul, hit]
    rw [← hit', L.linear kill, mul_div_cancel_right₀ _ ratio_ne, hd _ (Nat.mod_lt _ hp)]
    exact ⟨Nat.mod_lt _ hp, rfl⟩

end Law
end ECDLP.GroupReduction.Miller
