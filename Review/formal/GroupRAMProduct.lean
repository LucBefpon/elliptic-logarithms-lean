import Review.formal.GroupRAMSequence

/-!
The index field of a pair in a rectangular list is recovered by
ordinary division, including the two-row basis of the torsion algebra.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth

theorem product_index {T U : Type} {xs : List T} {ys : List U} {k : ℕ}
    (h : k < (xs ×ˢ ys).length) :
    k / ys.length < xs.length ∧ k % ys.length < ys.length := by
  rw [List.length_product] at h
  have p := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt h)
  exact ⟨(Nat.div_lt_iff_lt_mul p).mpr h, Nat.mod_lt _ p⟩

theorem get_product {T U : Type} {xs : List T} {ys : List U} {k : ℕ}
    (h : k < (xs ×ˢ ys).length) :
    (xs ×ˢ ys)[k] = (xs[k / ys.length]'(product_index h).1,ys[k % ys.length]'(product_index h).2) := by
  induction xs generalizing k with
  | nil => simp at h
  | cons x xs ih =>
    by_cases u : k < ys.length
    · have s : k < (ys.map (fun y => (x,y))).length := by simpa using u
      simp only [List.product_cons,List.getElem_append_left s,List.getElem_map,
        Nat.div_eq_of_lt u,List.getElem_cons_zero,Nat.mod_eq_of_lt u]
    · have s : (ys.map (fun y => (x,y))).length ≤ k := by simpa using Nat.le_of_not_lt u
      have q : k - ys.length < (xs ×ˢ ys).length := by
        simp only [List.product_cons,List.length_append,List.length_map] at h
        omega
      have p : 0 < ys.length := (product_index q).2 |> Nat.lt_of_le_of_lt (Nat.zero_le _)
      have w : k / ys.length = (k - ys.length) / ys.length + 1 :=
        (congrArg (· / ys.length) (Nat.add_sub_of_le (Nat.le_of_not_lt u)).symm).trans
          (Nat.add_div_left _ p)
      have v : k % ys.length = (k - ys.length) % ys.length :=
        (congrArg (· % ys.length) (Nat.add_sub_of_le (Nat.le_of_not_lt u)).symm).trans
          (Nat.add_mod_left ..)
      simp only [List.product_cons,List.getElem_append_right s,List.length_map,ih q,w,v,
        List.getElem_cons_succ]

theorem map_product {T U V : Type} (xs : List T) (ys : List U) (f : T → U → V) :
    (xs ×ˢ ys).map (fun j => f j.1 j.2) = xs.flatMap (fun x => ys.map (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, Function.comp_def]

variable {ι : Type} {e : Env ι} {T U : ι → Type} {c : ∀ i, T i → Data} {b : ∀ i, U i → Data}
  {xs : ∀ i, List (T i)} {ys : ∀ i, List (U i)}

theorem SeqE.product (a : SeqE e c xs) (v : SeqE e b ys) :
    SeqE e (T:=fun i => T i × U i) (fun i x => .pair (c i x.1) (b i x.2))
      (fun i => xs i ×ˢ ys i) := by
  refine ofRead ((a.length.mul v.length).congr fun _ => (List.length_product ..).symm)
    ((a.count.mul v.count).down fun _ => (List.length_product ..).le) ?_
  intro κ d r w k hk valid
  have h := (a.over w).read (hk.div (v.length.lift w)) (fun j => (product_index (valid j)).1)
  have g := (v.over w).read (hk.mod (v.length.lift w)) (fun j => (product_index (valid j)).2)
  exact (h.pair g).congr fun j => by rw [get_product]

end ECDLP.RAM
