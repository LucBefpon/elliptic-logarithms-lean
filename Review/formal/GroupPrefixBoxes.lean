import Review.formal.GroupRadixDigits
import Review.formal.GridTensor

/-!
Prefix decomposition using at most d nonempty boxes.

Only the outer sum in `visit` is used computationally. The exponentially
large disjoint union and digit sums occur exclusively in specifications.
The callback receives the inclusive lower corner and the positive integer
side lengths.
-/
namespace ECDLP.GroupReduction.RadixBox
open Finset

variable {d D t : ℕ} {x y : Fin d → ℤ}

def active (y : Fin d → ℤ) := univ.filter (fun i => 0 < y i)

def lower (y : Fin d → ℤ) (k i : Fin d) := if k < i then y i else 0

def lengths (D : ℕ) (y : Fin d → ℤ) (k i : Fin d) : ℤ :=
  if k < i then 1 else if k = i then y i else D

def ValidBox (D : ℕ) (lo B : Fin d → ℤ) :=
  ∀ i, 0 ≤ lo i ∧ 0 < B i ∧ lo i + B i ≤ D

lemma inside (h : ValidBox D x y) {z : Fin d → ℤ} (hz : z ∈ Poisson.box x y) : Valid D z := by
  simp only [Poisson.box, Fintype.mem_piFinset, Poisson.strip, mem_Ico] at hz
  intro i
  exact ⟨(h i).1.trans (hz i).1, (hz i).2.trans_le (h i).2.2⟩

lemma active_count (y : Fin d → ℤ) : (active y).card ≤ d := by
  simpa using card_le_univ (active y)

lemma valid_box (hy : Valid D y) {k : Fin d} (hk : k ∈ active y) :
    ValidBox D (lower y k) (lengths D y k) := by
  have a : 0 < y k := (mem_filter.mp hk).2
  intro i
  have v := hy i
  unfold lower lengths
  split
  · omega
  · split
    · subst k
      omega
    · omega

lemma box_iff (hy : Valid D y) (k : Fin d) :
    k ∈ active y ∧ x ∈ Poisson.box (lower y k) (lengths D y k) ↔
      Valid D x ∧ Diff x y k := by
  constructor
  · rintro ⟨hk, hx⟩
    refine ⟨inside (valid_box hy hk) hx, ?_, ?_⟩
    · simp only [Poisson.box, Fintype.mem_piFinset, Poisson.strip, mem_Ico] at hx
      simpa [lower, lengths] using (hx k).2
    · intro i hi
      simp only [Poisson.box, Fintype.mem_piFinset, Poisson.strip, mem_Ico] at hx
      have e := hx i
      simp only [lower, lengths, ite_eq_left hi] at e
      omega
  · rintro ⟨hx, lt, e⟩
    refine ⟨mem_filter.mpr ⟨mem_univ _, (hx k).1.trans_lt lt⟩, ?_⟩
    simp only [Poisson.box, Fintype.mem_piFinset, Poisson.strip, mem_Ico]
    intro i
    have v := hx i
    unfold lower lengths
    split
    · rename_i h
      rw [e _ h]
      omega
    · split
      · subst k
        omega
      · omega

variable {A : Type*} [AddCommMonoid A]

/-- An outer traversal of at most d calls, with no enumeration of the
points of a box. -/
def visit (d D t : ℕ) (read : (Fin d → ℤ) → (Fin d → ℤ) → A) : A :=
  let y := digits d D t
  ∑ k ∈ active y, read (lower y k) (lengths D y k)

theorem digit_sum (pos : 0 < D) (room : t < D^d) (f : (Fin d → ℤ) → A) :
    visit d D t (fun lo B => ∑ x ∈ Poisson.box lo B, f x) =
      ∑ r ∈ range t, f (digits d D r) := by
  let y := digits d D t
  have vy := valid_digits pos d t
  have ey := value_digits pos room
  let allBoxes := (active y).sigma fun k => Poisson.box (lower y k) (lengths D y k)
  have spec (a : Σ _ : Fin d, Fin d → ℤ) (ha : a ∈ allBoxes) :
      Valid D a.2 ∧ Diff a.2 y a.1 :=
    (box_iff vy a.1).mp (mem_sigma.mp ha)
  have member (a : Σ _ : Fin d, Fin d → ℤ) (ha : a ∈ allBoxes) :
      (value D a.2).toNat < t := by
    have lt := (spec a ha).2.lt (spec a ha).1 vy
    change value D _ < value D (digits d D t) at lt
    rw [ey] at lt
    have := value_nonneg (spec a ha).1
    omega
  unfold visit
  dsimp only
  rw [sum_sigma']
  apply sum_bij (fun a _ => (value D a.2).toNat)
  · exact fun a ha => mem_range.mpr (member a ha)
  · intro a ha b hb e
    obtain ⟨va, da⟩ := spec a ha
    obtain ⟨vb, db⟩ := spec b hb
    have na := value_nonneg va
    have nb := value_nonneg vb
    have eq : a.2 = b.2 := value_inj va vb (by omega)
    rw [eq] at da
    exact Sigma.ext (da.unique db) (heq_of_eq eq)
  · intro r hr
    have lt := mem_range.mp hr
    have er := value_digits pos (lt.trans room)
    have small : value D (digits d D r) < value D (digits d D t) := by rw [er, ey]; omega
    obtain ⟨i, hi⟩ := diff_of_lt (valid_digits pos _ _) vy small
    refine ⟨⟨i, digits d D r⟩, mem_sigma.mpr ((box_iff vy i).mpr
      ⟨valid_digits pos _ _, hi⟩), ?_⟩
    simp only [er, Int.toNat_natCast]
  · intro a ha
    apply congrArg f
    apply value_inj (spec a ha).1 (valid_digits pos _ _)
    rw [value_digits pos ((member _ ha).trans room)]
    exact (Int.toNat_of_nonneg (value_nonneg (spec a ha).1)).symm

/-- A box oracle needs to work only on strictly positive side lengths
and digit values between zero and D-1. -/
theorem visit_correct (pos : 0 < D) (room : t < D^d)
    (read : (Fin d → ℤ) → (Fin d → ℤ) → A) (f : (Fin d → ℤ) → A)
    (ok : ∀ lo B, ValidBox D lo B → read lo B = ∑ x ∈ Poisson.box lo B, f x) :
    visit d D t read = ∑ r ∈ range t, f (digits d D r) := by
  rw [← digit_sum pos room]
  exact sum_congr rfl fun _ hk => ok _ _ (valid_box (valid_digits pos _ _) hk)

end ECDLP.GroupReduction.RadixBox
