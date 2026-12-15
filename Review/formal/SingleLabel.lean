import Review.formal.ShiftedProduct
import Review.formal.Histogram

/-!
From accurate rational quadratic sums to one coefficient of an ordinary
polynomial. The evaluator consumes a stream of signed integer numerators.
A uniform accuracy guarantee is needed only on the nonvanishing fibers.
The exponent polynomial is doubled to accommodate integer-valued quadratics
with half-integral coefficients.
-/
namespace ECDLP.Deform
open Finset Polynomial Histogram Interpolation

variable {K α ι : Type} [Field K]
    (S : Finset α) (A : α → ℕ) (B : ℕ)

def phaseIndex (A : α → ℕ) (z : α) : ℤ := 2 * (A z : ℤ)

def sampleSum (g : K) (N : ℕ) (samples : ℕ → ℕ → ℤ) : K :=
  loop (fun j => (extract (2*B+1) N (samples j) : K) * g^j) (B+1) 0

def Accurate (N : ℕ) (samples : ℕ → ℕ → ℤ) :=
  ∀ j ≤ B, ∀ a < 2*B+1, |(samples j a:ℝ) - (N:ℝ) *
    (inner S (phaseIndex A) (2*(j:ℤ)) (2*B+1) a).re| ≤ (N:ℝ)/4

theorem sampleSum_eq (g : K) {N : ℕ} (pos : 0<N) {samples : ℕ → ℕ → ℤ}
    (h : Accurate S A B N samples) (rangeA : ∀ z ∈ S, A z ≤ B) :
    sampleSum B g N samples = ∑ z ∈ S, g^(A z) := by
  have valid (z : α) (hz : z ∈ S) : A z ∈ range (B+1) := mem_range.mpr (by
    have := rangeA _ hz
    omega)
  rw [sampleSum, loop_eq, zero_add, ←sum_fiberwise_of_maps_to valid]
  refine sum_congr rfl (fun j hj => ?_)
  have le : j ≤ B := Nat.le_of_lt_succ (mem_range.mp hj)
  have hr (z : α) (hz : z ∈ S) :
      (phaseIndex A z - 2*(j:ℤ)).natAbs < 2*B+1 := by
    have := rangeA _ hz
    unfold phaseIndex
    omega
  rw [Histogram.recover _ _ _ _ (Nat.succ_pos _) hr pos _ (h j le)]
  have eq : count S (phaseIndex A) (2*(j:ℤ)) = (S.filter fun z => A z=j).card := by
    unfold count phaseIndex
    simp
  rw [eq, Int.cast_natCast]
  calc
    _ = ∑ _z ∈ S with A _z = j, g^j := by simp
    _ = _ := sum_congr rfl (fun _ hz => by rw [(mem_filter.mp hz).2])

variable (I : Finset ι) (P : ι → K[X]) (Q : α → ℕ) (E : ι → α → ℤ) (M : ℕ)
    (L : ℕ) (log : K → ℕ)

def bound (u M L : ℕ) := L*M + u*(L*(2*M))

noncomputable def indexed (s : K) :=
  label I Q E M (log s) (fun i => log ((P i).eval s))

def regular (s : K) := ∀ i ∈ I, (P i).eval s ≠ 0

variable [DecidableEq K] [Fintype K]

/-- All inputs to the finite evaluator are given pointwise. In particular
the discrete logarithms, evaluations and samples can be recomputed on demand. -/
def read (g : K) (N : ℕ) (samples : K → ℕ → ℕ → ℤ) (s : K) :=
  if ∀ i ∈ I, (P i).eval s ≠ 0 then
    sampleSum (bound I.card M L) g N (samples s) else 0

omit [Fintype K] in
theorem read_eq (e : ∀ i ∈ I, ∀ z ∈ S, |E i z| < (M:ℤ))
    (q : ∀ z ∈ S, Q z ≤ M) {g : K}
    (correct : ∀ a : K, a ≠ 0 → a=g^(log a) ∧ log a ≤ L)
    {N : ℕ} (pos : 0<N) {samples : K → ℕ → ℕ → ℤ} {s : K} (hs : s ≠ 0)
    (acc : regular I P s →
      Accurate S (indexed I P Q E M log s) (bound I.card M L) N (samples s)) :
    read I P M L g N samples s = (liftPoly S I P Q E M).eval s := by
  unfold read
  split
  · rename_i ok
    have h (i : ι) (hi : i ∈ I) := correct _ (ok _ hi)
    rw [sampleSum_eq _ _ _ _ pos (acc ok) (fun z hz => label_bound _ _ _ _ _ e
      (correct _ hs).2 (fun i hi => (h _ hi).2) hz (q _ hz))]
    exact (at_unit _ _ _ _ _ _ (correct _ hs).1 (fun i hi => (h _ hi).1)).symm
  · rename_i bad
    push Not at bad
    obtain ⟨i, hi, zero⟩ := bad
    exact (at_zero _ _ _ _ _ _ hi zero e).symm

def coefficient (g : K) (N : ℕ) (samples : K → ℕ → ℕ → ℤ) (j : ℕ) :=
  Interpolation.recover j (read I P M L g N samples)

omit [DecidableEq K] in
theorem bound_degree {h : ℕ} (p : ∀ i ∈ I, (P i).natDegree ≤ h)
    (q : ∀ z ∈ S, Q z ≤ M) (e : ∀ i ∈ I, ∀ z ∈ S, |E i z| < (M:ℤ))
    (room : M + I.card * (2*M*h) < Fintype.card K - 1) :
    (liftPoly S I P Q E M).natDegree < Fintype.card K - 1 :=
  (degree_bound _ _ _ _ _ _ p q e).trans_lt room

theorem coefficient_eq {h : ℕ} (p : ∀ i ∈ I, (P i).natDegree ≤ h)
    (q : ∀ z ∈ S, Q z ≤ M) (e : ∀ i ∈ I, ∀ z ∈ S, |E i z| < (M:ℤ))
    (room : M + I.card * (2*M*h) < Fintype.card K - 1)
    {g : K} (correct : ∀ a : K, a ≠ 0 → a=g^(log a) ∧ log a ≤ L)
    {N : ℕ} (pos : 0<N) {samples : K → ℕ → ℕ → ℤ}
    (acc : ∀ s : K, s ≠ 0 → regular I P s →
      Accurate S (indexed I P Q E M log s) (bound I.card M L) N (samples s))
    {j : ℕ} (hj : j < Fintype.card K - 1) :
    coefficient I P M L g N samples j = (liftPoly S I P Q E M).coeff j := by
  rw [←Interpolation.coeff _ hj (bound_degree _ _ _ _ _ _ p q e room)]
  unfold coefficient Interpolation.recover
  congr 1
  refine sum_congr rfl (fun s _ => ?_)
  rw [read_eq _ _ _ _ _ _ _ _ e q correct pos s.ne_zero (acc _ s.ne_zero)]

end ECDLP.Deform
