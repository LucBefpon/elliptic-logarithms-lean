import Review.formal.LinearIndex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fixed-width integer digits, evaluated from least to most significant.
The proof of the exact prefix decomposition needs strict comparison at
the last differing coordinate, including leading zeroes. -/
namespace ECDLP.GroupReduction.RadixBox

open Finset

variable {d D r : ℕ} {x y : Fin d → ℤ}

/-- Unrestricted signed evaluation for the power lattice. -/
def value (D : ℕ) (x : Fin d → ℤ) : ℤ := ∑ i, x i * (D : ℤ)^i.val

def digits (d D r : ℕ) (i : Fin d) : ℤ := ↑(r / D^i.val % D)

def Valid (D : ℕ) (x : Fin d → ℤ) := ∀ i, 0 ≤ x i ∧ x i < D

lemma valid_digits (pos : 0 < D) (d r : ℕ) : Valid D (digits d D r) :=
  fun _ => ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.mod_lt _ pos)⟩

lemma value_nonneg (h : Valid D x) : 0 ≤ value D x :=
  sum_nonneg fun i _ => mul_nonneg (h i).1 (pow_nonneg (Int.natCast_nonneg _) _)

lemma value_zero (D : ℕ) : value D (0 : Fin d → ℤ) = 0 := by simp [value]

lemma value_add (D : ℕ) (x y : Fin d → ℤ) :
    value D (x+y) = value D x + value D y := by simp [value, add_mul, sum_add_distrib]

lemma value_succ (D : ℕ) (x : Fin (d+1) → ℤ) :
    value D x = x 0 + (D : ℤ) * value D (fun i : Fin d => x i.succ) := by
  rw [value, Fin.sum_univ_succ, value, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

lemma digits_succ (d D r : ℕ) :
    (fun i : Fin d => digits (d+1) D r i.succ) = digits d D (r/D) := by
  funext i
  simp [digits, pow_succ', Nat.div_div_eq_div_mul]

lemma value_digits (pos : 0 < D) (room : r < D^d) : value D (digits d D r) = r := by
  induction d generalizing r with
  | zero =>
    rw [pow_zero, Nat.lt_one_iff] at room
    simp [room, value]
  | succ d ih =>
    rw [pow_succ] at room
    rw [value_succ, digits_succ, ih ((Nat.div_lt_iff_lt_mul pos).mpr room)]
    simpa [digits] using congrArg Int.ofNat (Nat.mod_add_div r D)

/-- The final unequal coordinate dominates the sum of all lower powers. -/
def Diff (x y : Fin d → ℤ) (i : Fin d) := x i < y i ∧ ∀ j, i < j → x j = y j

lemma Diff.lt (hx : Valid D x) (hy : Valid D y) {i : Fin d} (h : Diff x y i) :
    value D x < value D y := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    rw [value_succ, value_succ]
    cases i using Fin.cases with
    | zero =>
      have e : (fun i : Fin d => x i.succ) = (fun i : Fin d => y i.succ) :=
        funext fun i => h.2 _ (Fin.succ_pos i)
      rw [e]
      exact add_lt_add_left h.1 _
    | succ i =>
      have s : Diff (fun j : Fin d => x j.succ) (fun j : Fin d => y j.succ) i :=
        ⟨h.1, fun j hj => h.2 j.succ (Fin.succ_lt_succ_iff.mpr hj)⟩
      have lt := ih (fun j => hx j.succ) (fun j => hy j.succ) s
      have m := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt lt) (Int.natCast_nonneg D)
      rw [mul_add, mul_one] at m
      have l := (hx 0).2
      have u := (hy 0).1
      omega

lemma Diff.unique {i j : Fin d} (h : Diff x y i) (k : Diff x y j) : i = j := by
  rcases lt_trichotomy i j with e|e|e
  · exact False.elim (k.1.ne (h.2 j e))
  · exact e
  · exact False.elim (h.1.ne (k.2 i e))

lemma compare (hne : x ≠ y) : (∃ i, Diff x y i) ∨ (∃ i, Diff y x i) := by
  let s := univ.filter (fun i => x i ≠ y i)
  have any : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let i := s.max' any
  have neq : x i ≠ y i := (mem_filter.mp (max'_mem s any)).2
  have rest : ∀ j, i < j → x j = y j := by
    intro j hj
    by_contra bad
    exact hj.not_ge (le_max' s j (mem_filter.mpr ⟨mem_univ _, bad⟩))
  rcases lt_or_gt_of_ne neq with h|h
  · exact .inl ⟨i, h, rest⟩
  · exact .inr ⟨i, h, fun j hj => (rest j hj).symm⟩

lemma value_inj (hx : Valid D x) (hy : Valid D y) (eq : value D x = value D y) :
    x = y := by
  by_contra neq
  rcases compare neq with ⟨i, h⟩|⟨i,h⟩
  · exact (h.lt hx hy).ne eq
  · exact (h.lt hy hx).ne eq.symm

lemma diff_of_lt (hx : Valid D x) (hy : Valid D y) (lt : value D x < value D y) :
    ∃ i, Diff x y i := by
  have neq : x ≠ y := fun e => lt.ne (congrArg _ e)
  rcases compare neq with h|⟨i, h⟩
  · exact h
  · exact False.elim (lt.not_ge (h.lt hy hx).le)

end ECDLP.GroupReduction.RadixBox
