import Review.formal.BitFiniteGraph

/-!
# Physical stacks with a finite directory of active names

The directory is an ordered list without repetitions in a fixed finite
set. All inactive stacks are empty. Its length may change without a
change to the number of physical stacks.
-/
namespace ECDLP.BitStacks.FiniteControl
set_option autoImplicit false
open ECDLP.GroupReduction.BitMachine (Reg)
variable {A B : Type} {p q : Prog} {s t u : Pile} {x y : Strip}
    {i j k l m n : ℕ}
abbrev File (k : ℕ) := Fin k → Strip
abbrev Layout (k : ℕ) := {l : List (Fin k) // l.Nodup}

variable {L : Layout k} {v : File k}

def cells (v : File k) : ℕ := (∑ j, (v j).length) + k

structure Matches (L : Layout k) (v : File k) (s : Pile) : Prop where
  view : L.val.map v = s
  unused : ∀ j, j ∉ L.val → v j = []

namespace Matches

theorem length_mass (s : Pile) : (s.map List.length).sum + s.length = mass s := by
  induction s with
  | nil => rfl
  | cons a s h =>
    rw [List.map_cons,List.sum_cons,List.length_cons,mass_cons,←h]
    omega

theorem size (h : Matches L v s) : cells v+s.length = mass s+k := by
  have u : ∑ j ∈ L.val.toFinset, (v j).length = ∑ j, (v j).length := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro j _ n
    rw [h.unused j (by simpa using n)]
    rfl
  rw [List.sum_toFinset _ L.property] at u
  have a := length_mass s
  rw [←h.view,List.map_map] at a
  rw [←h.view,cells,←u,←a]
  exact Nat.add_right_comm _ _ _

theorem bound (h : Matches L v s) (room : mass s ≤ m) : cells v ≤ m+k :=
  by have := h.size; omega

theorem update (a b : List (Fin k)) (j : Fin k) (e : L.val = a ++ j :: b)
    (x : Strip) (h : Matches L v s) :
    Matches L (Function.update v j x) (a.map v ++ x :: b.map v) := by
  have nd := L.property
  rw [e] at nd
  have hj : j ∉ a ∧ j ∉ b := by
    have w := List.nodup_append.mp nd
    exact ⟨fun p => w.2.2 j p j (by simp) rfl,(List.nodup_cons.mp w.2.1).1⟩
  have eq (d : List (Fin k)) (r : j ∉ d) :
      d.map (Function.update v j x) = d.map v :=
    List.map_congr_left fun z hz => Function.update_of_ne (by rintro rfl;exact r hz) _ _
  constructor
  · rw [e,List.map_append,List.map_cons,eq a hj.1,eq b hj.2,Function.update_self]
  · intro z nz
    rw [Function.update_of_ne (show z ≠ j by rintro rfl; simp [e] at nz)]
    exact h.unused _ nz

end Matches

def rename (l : List (Fin k)) : Layout k :=
  if h : l.Nodup then ⟨l,h⟩ else ⟨[],by simp⟩

theorem rename_val {l : List (Fin k)} (h : l.Nodup) : (rename l).val = l := by
  rw [rename,dite_eq_left h]

variable [NeZero k]

def fresh (l : List (Fin k)) : Fin k :=
  ((List.finRange k).find? (fun j => decide (j ∉ l))).getD 0

theorem fresh_notMem (l : List (Fin k)) (h : l.length < k) : fresh l ∉ l := by
  unfold fresh
  cases a : (List.finRange k).find? (fun j => decide (j ∉ l)) with
  | some j => exact of_decide_eq_true (List.find?_some (p:=fun i => decide (i ∉ l)) a)
  | none =>
    have u : List.finRange k ⊆ l := by
      intro j hj
      by_contra r
      exact List.find?_eq_none.mp a j hj (decide_eq_true r)
    have z := ((List.nodup_finRange k).subperm u).length_le
    rw [List.length_finRange] at z
    omega

theorem Matches.add (a b : List (Fin k)) (e : L.val = a ++ b)
    (h : Matches L v s) (room : a.length + b.length < k) :
    Matches (rename (a ++ fresh L.val :: b)) v (a.map v ++ [] :: b.map v) := by
  have new := fresh_notMem L.val (by rw [e,List.length_append]; exact room)
  have nd : (a ++ fresh L.val :: b).Nodup :=
    (List.perm_cons_append_cons _ (List.Perm.of_eq e)).nodup
      (List.Nodup.cons new L.property)
  constructor
  · rw [rename_val nd,List.map_append,List.map_cons,h.unused _ new]
  · intro j n
    apply h.unused
    rw [rename_val nd] at n
    rw [e]
    simp only [List.mem_append,List.mem_cons] at *
    tauto

omit [NeZero k] in
theorem Matches.remove (a b : List (Fin k)) (j : Fin k) (e : L.val = a ++ j :: b)
    (h : Matches L v s) (empty : v j = []) :
    Matches (rename (a ++ b)) v (a.map v ++ b.map v) := by
  have nd := L.property
  rw [e] at nd
  have nd' := nd.sublist ((List.sublist_cons_of_sublist j (List.Sublist.refl b)).append_left a)
  constructor
  · rw [rename_val nd',List.map_append]
  · intro z n
    by_cases q : z=j
    · exact q.symm ▸ empty
    apply h.unused
    rw [rename_val nd'] at n
    simpa [e,q] using n

omit [NeZero k] in
theorem Matches.swap (a b : List (Fin k)) (j l : Fin k) (e : L.val = a ++ j :: l :: b)
    (h : Matches L v s) :
    Matches (rename (a ++ l :: j :: b)) v (a.map v ++ v l :: v j :: b.map v) := by
  have nd := L.property
  rw [e] at nd
  have eq := (List.Perm.swap l j b).append_left a
  have nd' := eq.nodup nd
  constructor
  · rw [rename_val nd',List.map_append,List.map_cons,List.map_cons]
  · intro z n
    apply h.unused
    rw [e,eq.mem_iff]
    rwa [rename_val nd'] at n

end ECDLP.BitStacks.FiniteControl
