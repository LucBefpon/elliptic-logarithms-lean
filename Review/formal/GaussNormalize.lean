import Review.formal.GaussFrame
import Mathlib.Tactic.Linarith

/-!
# Concentrating an integer column in a single horizontal coordinate

A minimum of its integral one-norm in the orbit of the elementary
moves can have only one nonzero component. This is an existence argument
for the geometry. The logarithmic word for the full frame uses a
different algorithm, proved in GaussDescent.
-/

namespace ECDLP.Gauss.Frame
open Matrix
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {F : Frame ι} {c : ι}

def weight (F : Frame ι) (c : ι) : ℕ :=
  ∑ j, ((F.p j c).natAbs + (F.q j c).natAbs)

def Minimal (F : Frame ι) (c : ι) : Prop :=
  ∀ l : List (Move ι), F.weight c ≤ (F.walk l).weight c

theorem minimize (F : Frame ι) (c : ι) : ∃ l, (F.walk l).Minimal c := by
  classical
  have ex : ∃ w : ℕ, ∃ l : List (Move ι), (F.walk l).weight c = w := ⟨_,[],rfl⟩
  obtain ⟨l,e⟩ := Nat.find_spec ex
  refine ⟨l,?_⟩
  intro r
  rw [e, ← walk_append]
  exact Nat.find_min' ex ⟨_,rfl⟩

theorem Minimal.move (h : F.Minimal c) (m : Move ι)
    (e : (F.move m).weight c = F.weight c) : (F.move m).Minimal c := by
  intro r
  rw [e]
  exact h (m::r)

theorem Minimal.rotate (h : F.Minimal c) (i : ι) : (F.rotate i).Minimal c := by
  apply h.move (.one i)
  unfold weight
  apply Finset.sum_congr rfl
  intro j _
  by_cases d : j=i
  · simp [d,Frame.move,Frame.rotate,Nat.add_comm]
  · simp [Frame.move,Frame.rotate,Matrix.updateRow_ne d]

theorem Minimal.all (h : F.Minimal c) : (F.move .all).Minimal c := by
  apply h.move .all
  simp [weight,Frame.move,Nat.add_comm]

private theorem shrink {p q : ℤ} (hn : q ≠ 0) (h : q.natAbs ≤ p.natAbs) :
    ∃ k : ℤ, (p-k*q).natAbs < p.natAbs := by
  by_cases hp : 0 ≤ p <;> by_cases hq : 0 ≤ q
  · exact ⟨1,by rw [one_mul]; omega⟩
  · exact ⟨-1,by rw [neg_one_mul]; omega⟩
  · exact ⟨-1,by rw [neg_one_mul]; omega⟩
  · exact ⟨1,by rw [one_mul]; omega⟩

private theorem Minimal.strict (h : F.Minimal c) (i j : ι)
    (side : i = j ∨ F.q i c = 0) (non : F.q j c ≠ 0) :
    (F.p i c).natAbs < (F.q j c).natAbs := by
  by_contra! big
  obtain ⟨k,hk⟩ := shrink non big
  have mat : ∃ K : Matrix ι ι ℤ, Kᵀ = K ∧ (K*F.q) i c = k*F.q j c ∧
      ∀ a, a ≠ i → (K*F.q) a c = 0 := by
    by_cases ij : i=j
    · subst j
      exact ⟨Matrix.single i i k, by simp, by simp,
        fun a ha => Matrix.single_mul_apply_of_ne _ _ _ _ _ ha _⟩
    · have d := side.resolve_left ij
      refine ⟨Matrix.single i j k + Matrix.single j i k, ?_,?_,?_⟩
      · rw [transpose_add,transpose_single,transpose_single,add_comm]
      · rw [add_mul,Matrix.add_apply,Matrix.single_mul_apply_same,
          Matrix.single_mul_apply_of_ne _ _ _ _ _ ij,add_zero]
      · intro a ai
        rw [add_mul,Matrix.add_apply,Matrix.single_mul_apply_of_ne _ _ _ _ _ ai,zero_add]
        by_cases aj : a=j
        · rw [aj, Matrix.single_mul_apply_same, d, mul_zero]
        exact Matrix.single_mul_apply_of_ne _ _ _ _ _ aj _
  obtain ⟨K,sym,e,r⟩ := mat
  apply (h [.shear K sym]).not_gt
  change weight ⟨F.p-K*F.q,F.q⟩ c < weight F c
  unfold weight
  simp only [Matrix.sub_apply]
  apply Finset.sum_lt_sum
  · intro a _
    by_cases ai : a=i
    · rw [ai,e]
      exact Nat.add_le_add_right hk.le _
    · rw [r a ai, sub_zero]
  · exact ⟨i,Finset.mem_univ _,by rw [e]; exact Nat.add_lt_add_right hk _⟩

theorem Minimal.exclusive (h : F.Minimal c) (i : ι) :
    F.p i c = 0 ∨ F.q i c = 0 := by
  by_contra! ne
  have lt := h.strict i i (.inl rfl) ne.2
  have gt := h.all.strict i i (.inl rfl) ne.1
  simp only [Frame.move, Matrix.neg_apply, Int.natAbs_neg] at gt
  exact lt.asymm gt

theorem Minimal.separate (h : F.Minimal c) (i : ι) (hi : F.p i c ≠ 0) (j : ι) :
    F.q j c = 0 := by
  by_contra ne
  have lt := h.strict i j (.inr ((h.exclusive i).resolve_left hi)) ne
  have gt := h.all.strict j i (.inr ((h.exclusive j).resolve_right ne)) hi
  simp only [Frame.move,Matrix.neg_apply,Int.natAbs_neg] at gt
  exact lt.asymm gt

theorem Minimal.single (h : F.Minimal c) (i : ι) (hi : F.p i c ≠ 0) (j : ι) (e : j ≠ i) :
    F.p j c = 0 := by
  have ne : (F.rotate j).p i c ≠ 0 := by
    simpa [Frame.rotate,updateRow_ne e.symm] using hi
  have z := (h.rotate j).separate i ne j
  simpa [Frame.rotate] using z

theorem concentrate (F : Frame ι) (c : ι) :
    ∃ (l : List (Move ι)) (i : ι),
      (∀ j, (F.walk l).q j c = 0) ∧
      (∀ j, j ≠ i → (F.walk l).p j c = 0) := by
  obtain ⟨l,h⟩ := minimize F c
  by_cases nz : ∃ i, (F.walk l).p i c ≠ 0
  · obtain ⟨i,hi⟩ := nz
    exact ⟨l,i,h.separate i hi,h.single i hi⟩
  push Not at nz
  by_cases non : ∃ i, ((F.walk l).move .all).p i c ≠ 0
  · obtain ⟨i,hi⟩ := non
    refine ⟨l++[.all],i,?_⟩
    rw [walk_append]
    exact ⟨h.all.separate i hi,h.all.single i hi⟩
  push Not at non
  exact ⟨l,c,by simpa [Frame.move] using non,fun j _ => nz j⟩

end ECDLP.Gauss.Frame

