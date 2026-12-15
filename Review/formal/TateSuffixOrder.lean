import Review.formal.TateSuffixRun
import Review.formal.TateRAMIndex
import Review.formal.GroupTateSize

/-!
# The public deterministic pickers take the least active ordinal
-/
namespace ECDLP.Tate.Suffix
set_option autoImplicit false
open ECDLP.Tate.Lattice ECDLP.Tate.Schedule.Exec ECDLP.Tate.Uniform
variable {I : Type} [DecidableEq I] {a : Axes I} {pick : Picker I}

def Ordered (a : Axes I) (pick : Picker I) :=
  ∀ (S : Finset I) (h : S.Nonempty) (j : I), j ∈ S →
    rank a (pick S h).val ≤ rank a j

theorem fromList (l : List I) (ordered : l.Pairwise (fun i j => rank a i < rank a j))
    (S : Finset I) (h : ∃ i ∈ l, i ∈ S)
    (j : I) (active : j ∈ S) (inside : j ∈ l) :
    rank a (pickFrom l S h).val ≤ rank a j := by
  induction l with
  | nil => simp at inside
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.pairwise_cons.mp ordered
    rw [pickFrom]
    split
    · rcases List.mem_cons.mp inside with rfl | hj
      · exact le_rfl
      exact (hi _ hj).le
    · rename_i hn
      rcases List.mem_cons.mp inside with rfl | hj
      · exact False.elim (hn active)
      exact ih hl _ hj

theorem orderedList (l : List I) (all : ∀ i, i ∈ l)
    (ordered : l.Pairwise (fun i j => rank a i < rank a j)) :
    Ordered a (listPicker l all) :=
  fun S _ j hj => fromList l ordered S _ j hj (all _)

omit [DecidableEq I] in
theorem Ordered.atMin (h : Ordered a pick) {S : Finset I} {i : I}
    (hi : i ∈ S) (low : ∀ j ∈ S, rank a i ≤ rank a j) :
    (pick S ⟨i,hi⟩).val = i := by
  apply (a.enum.symm).injective
  apply Fin.ext
  exact Nat.le_antisymm (h _ _ _ hi) (low _ (pick _ _).property)

open ECDLP.GroupReduction.RadixBox in
theorem order (d : ℕ) : Ordered (Axes.fin (2*d)) (orderPicker d) := by
  apply orderedList
  exact List.pairwise_lt_finRange _

open ECDLP.GroupReduction.RadixBox in
theorem logarithm (d : ℕ) :
    Ordered ((Axes.fin (2*d)).combine (Axes.fin (2*d))) (logPicker d) := by
  apply orderedList
  rw [List.pairwise_append,List.pairwise_map,List.pairwise_map]
  refine ⟨List.pairwise_lt_finRange _,?_,?_⟩
  · apply (List.pairwise_lt_finRange _).imp
    intro k l h
    change 2*d+k.val < 2*d+l.val
    exact Nat.add_lt_add_left h _
  intro k hk l hl
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
  change i.val < 2*d+j.val
  omega

end ECDLP.Tate.Suffix
