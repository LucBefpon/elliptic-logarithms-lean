import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Elementary polynomial heights over an algebraically closed field.
The coefficient at an upper bound is tracked even when it vanishes.
-/
noncomputable section
namespace ECDLP.GroupReduction.Trace
open Polynomial
variable {K : Type*} [Field K] {ι : Type*}

structure Top (P : K[X]) (d : ℕ) (a : K) : Prop where
  bound : P.natDegree ≤ d
  coeff : P.coeff d = a

namespace Top
variable {P Q : K[X]} {d e : ℕ} {a b : K}

lemma of_bound (h : P.natDegree ≤ d) : Top P d (P.coeff d) := ⟨h, rfl⟩

lemma c (a : K) : Top (C a) 0 a := ⟨by simp, coeff_C_zero⟩

lemma x : Top (X : K[X]) 1 1 := ⟨by simp, coeff_X_one⟩

lemma one : Top (1 : K[X]) 0 1 := by simpa using (c (1:K))

lemma exact_degree (h : Top P d a) (nz : a ≠ 0) : P.natDegree = d :=
  le_antisymm h.bound (le_natDegree_of_ne_zero (h.coeff ▸ nz))

lemma nonzero (h : Top P d a) (nz : a ≠ 0) : P ≠ 0 := by
  intro eq
  have := h.coeff
  simp [eq, nz.symm] at this

lemma raise (h : Top P d a) (lt : d < e) : Top P e 0 :=
  ⟨h.bound.trans lt.le, coeff_eq_zero_of_natDegree_lt (h.bound.trans_lt lt)⟩

lemma add (h : Top P d a) (k : Top Q d b) : Top (P+Q) d (a+b) :=
  ⟨(natDegree_add_le_of_le h.bound k.bound).trans (max_le le_rfl le_rfl),
    by rw [coeff_add, h.coeff, k.coeff]⟩

lemma sub (h : Top P d a) (k : Top Q d b) : Top (P-Q) d (a-b) :=
  ⟨(natDegree_sub_le_of_le h.bound k.bound).trans (max_le le_rfl le_rfl),
    by rw [coeff_sub, h.coeff, k.coeff]⟩

lemma mul (h : Top P d a) (k : Top Q e b) : Top (P*Q) (d+e) (a*b) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h.bound k.bound), ?_⟩
  rw [← h.coeff, ← k.coeff]
  rcases h.bound.eq_or_lt with hp|hp
  · rcases k.bound.eq_or_lt with hq|hq
    · rw [← hp, ← hq]
      exact coeff_mul_degree_add_degree _ _
    · rw [coeff_eq_zero_of_natDegree_lt hq, mul_zero]
      exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt hp, zero_mul]
    exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt
      (Nat.add_lt_add_of_lt_of_le hp k.bound))

lemma cmul (h : Top P d a) (b : K) : Top (C b * P) d (b*a) := by
  simpa only [zero_add] using (c b).mul h

lemma pow (h : Top P d a) (n : ℕ) : Top (P^n) (n*d) (a^n) := by
  induction n with
  | zero => simpa using (one (K:=K))
  | succ n ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact ih.mul h

lemma sum {s : Finset ι} {f : ι → K[X]} {g : ι → K}
    (h : ∀ i ∈ s, Top (f i) d (g i)) : Top (∑ i ∈ s, f i) d (∑ i ∈ s, g i) := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (h i hi).bound, ?_⟩
  rw [finsetSum_coeff]
  exact Finset.sum_congr rfl fun i hi => (h i hi).coeff

end Top

/-- A primitive polynomial vector, including a nonzero leading vector. -/
structure Height (U : ι → K[X]) (d : ℕ) : Prop where
  bound : ∀ i, (U i).natDegree ≤ d
  leading : (fun i => (U i).coeff d) ≠ 0
  finite : ∀ z : K, (fun i => (U i).eval z) ≠ 0

namespace Height
variable {U V : ι → K[X]} {d e : ℕ}

lemma top (h : Height U d) (i : ι) : Top (U i) d ((U i).coeff d) :=
  Top.of_bound (h.bound i)

lemma full (h : Height U d) : ∃ i, U i ≠ 0 ∧ (U i).natDegree = d := by
  obtain ⟨i, nz⟩ := Function.ne_iff.mp h.leading
  exact ⟨i, (h.top i).nonzero nz, (h.top i).exact_degree nz⟩

lemma of_top {a : ι → K} (t : ∀ i, Top (U i) d (a i)) (nz : a ≠ 0)
    (finite : ∀ z : K, (fun i => (U i).eval z) ≠ 0) : Height U d := by
  refine ⟨fun i => (t i).bound, ?_, finite⟩
  rwa [show (fun i => (U i).coeff d) = a from funext fun i => (t i).coeff]

lemma reduce {P Q : K[X]} (hq : Q ≠ 0) :
    ∃ A B : K[X], B ≠ 0 ∧ IsCoprime A B ∧ A * Q = P * B := by
  let r := algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q
  exact ⟨r.num, r.denom, r.denom_ne_zero, r.isCoprime_num_denom,
    (RatFunc.num_mul_eq_mul_denom_iff hq).mpr rfl⟩

variable [IsAlgClosed K]

lemma common_divisor (h : Height U d) {B : K[X]} (div : ∀ i, B ∣ U i) :
    B.natDegree = 0 := by
  by_cases eq : B.degree = 0
  · exact natDegree_eq_of_degree_eq_some (n:=0) (by simpa using eq)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root B eq
  exfalso
  apply h.finite z
  funext i
  obtain ⟨P, hp⟩ := div i
  rw [hp, eval_mul, show B.eval z = 0 from hz, zero_mul]
  rfl

lemma le (h : Height U d) (k : Height V e)
    (cross : ∀ i j, U i * V j = U j * V i) : d ≤ e := by
  obtain ⟨i, u, deg⟩ := h.full
  have v : V i ≠ 0 := by
    obtain ⟨j, nz, _⟩ := k.full
    intro he
    exact mul_ne_zero u nz ((cross i j).trans (by rw [he, mul_zero]))
  obtain ⟨A, B, bn, cop, eq⟩ := reduce (P:=V i) u
  have an : A ≠ 0 := fun hz => mul_ne_zero v bn (by rw [← eq, hz, zero_mul])
  have db : B.natDegree = 0 := by
    apply h.common_divisor
    intro j
    apply cop.symm.dvd_of_dvd_mul_left
    refine ⟨V j, mul_right_cancel₀ u ?_⟩
    calc
      A * U j * U i = U j * (A * U i) := by ring
      _ = B * (U j * V i) := by rw [eq]; ring
      _ = B * V j * U i := by rw [← cross i j]; ring
  have ed := congrArg natDegree eq
  rw [natDegree_mul an u, natDegree_mul v bn, deg, db] at ed
  have := k.bound i
  omega

lemma unique (h : Height U d) (k : Height V e)
    (cross : ∀ i j, U i * V j = U j * V i) : d = e := by
  refine le_antisymm (h.le k cross) (k.le h ?_)
  intro i j
  rw [mul_comm (V i), cross j i, mul_comm]

end Height
end ECDLP.GroupReduction.Trace
