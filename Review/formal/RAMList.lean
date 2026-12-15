import Review.formal.RAMFold

/-!
# Finite list encodings and bounded scanning
-/
namespace ECDLP.RAM
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters
variable {ι κ : Type}
variable {e : Env ι} {f g : ι → Data} {u v : ι → ℕ}

theorem Build.getFirst (h : Build e f) : Build e (fun i => (f i).first) := by
  apply h.comp
  apply Build.atom .first (fun _ => rfl)
  refine (h.size.add (Bound.lit _ 2)).down ?_
  intro i
  change (f i).first.size ≤ (f i).size+2
  cases f i with
  | n _ => exact Nat.le_add_left 2 _
  | pair x y => simp only [Data.size_pair,Data.first_pair];omega

theorem Build.getSecond (h : Build e f) : Build e (fun i => (f i).second) := by
  apply h.comp
  apply Build.atom .second (fun _ => rfl)
  refine (h.size.add (Bound.lit _ 2)).down ?_
  intro i
  change (f i).second.size ≤ (f i).size+2
  cases f i with
  | n _ => exact Nat.le_add_left 2 _
  | pair x y => simp only [Data.size_pair,Data.second_pair];omega

@[simp] theorem pack_nil : pack [] = .n 0 := rfl
@[simp] theorem pack_cons (d : Data) (l : List Data) :
    pack (d::l) = .pair d (pack l) := rfl

theorem pack_length (l : List Data) : l.length ≤ (pack l).size := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l h =>
    rw [List.length_cons,pack_cons,Data.size_pair]
    omega

theorem pack_drop (l : List Data) (k : ℕ) : (pack (l.drop k)).size ≤ (pack l).size := by
  induction l generalizing k with
  | nil => simp
  | cons x l h =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.drop_succ_cons,pack_cons,Data.size_pair]
      have := h k
      omega

theorem pack_bound {l : List Data} {m : ℕ} (p : ∀ x ∈ l, x.size ≤ m) :
    (pack l).size ≤ l.length*(m+1)+2 := by
  induction l with
  | nil => rw [List.length_nil,zero_mul,zero_add]; exact Nat.le_refl 2
  | cons x l ih =>
    have a := p x List.mem_cons_self
    have b := ih (fun y q => p y (List.mem_cons_of_mem _ q))
    rw [pack_cons,Data.size_pair,List.length_cons,Nat.succ_mul]
    omega

abbrev ListE (e : Env ι) (l : ι → List Data) := Build e (fun i => pack (l i))

namespace ListE
variable {l : ι → List Data}

theorem nil (e : Env ι) : ListE e (fun _ => []) := NatE.lit e 0

theorem cons (x : Build e f) (h : ListE e l) : ListE e (fun i => f i :: l i) := x.pair h

theorem isEmpty (h : ListE e l) : BoolE e (fun i => (l i).isEmpty) :=
  NatE.congr (h.tag.eq (NatE.lit e 0)) (fun i => by dsimp only; cases l i <;> rfl)

theorem tail (h : ListE e l) : ListE e (fun i => (l i).tail) :=
  h.getSecond.congr (fun i => by dsimp only; cases l i <;> rfl)

theorem head (h : ListE e l) (ne : ∀ i, l i ≠ []) :
    Build e (fun i => (l i).head (ne i)) := by
  apply h.getFirst.congr
  intro i
  have aux (w : List Data) (a : w ≠ []) : (pack w).first = w.head a := by
    cases w with
    | nil => exact (a rfl).elim
    | cons => rfl
  exact aux _ (ne i)

theorem length_poly (h : ListE e l) : Poly e.s (fun i => (l i).length) :=
  h.size.down (fun _ => pack_length _)

theorem drop (h : ListE e l) (idx : NatE e u) (hp : Subexp e.s u) :
    ListE e (fun i => (l i).drop (u i)) := by
  let x (i : ι) (j : ℕ) := pack ((l i).drop j)
  have short : ShortStates e u x :=
    (poly_pull h.size row).down (fun _ => pack_drop _ _)
  have seed : Build e (fun i => x i 0) := h.congr (fun _ => by simp [x])
  apply Build.loop idx hp x seed short
  have a : ListE (current short) (fun j => (l (row j)).drop (col j)) := current_state short
  exact a.tail.congr fun _ => by simp only [x,List.tail_drop]

theorem get (h : ListE e l) (idx : NatE e u) (valid : ∀ i, u i < (l i).length) :
    Build e (fun i => (l i)[u i]'(valid i)) := by
  have p : Poly e.s u := h.length_poly.down (g:=u) (fun i => (valid i).le)
  exact (h.drop idx p.time).getFirst.congr fun i => by
    dsimp only
    rw [List.drop_eq_getElem_cons (valid i),pack_cons,Data.first_pair]

end ListE

end ECDLP.RAM

