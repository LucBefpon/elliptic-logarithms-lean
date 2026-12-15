import Review.formal.GroupRAMSearch

/-!
Uniform access and tabulation for lists over a varying represented type.
The first word stores the length, including in intermediate loop states.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth

def seqData {T : Type} (code : T → Data) (xs : List T) : Data :=
  .pair (.n xs.length) (pack (xs.map code))

variable {ι κ : Type} {e : Env ι} {d : Env κ} {r : κ → ι}
  {T U : ι → Type} {code : ∀ i, T i → Data} {out : ∀ i, U i → Data}
  {xs ys : ∀ i, List (T i)}

abbrev SeqE (e : Env ι) {T : ι → Type} (code : ∀ i, T i → Data) (xs : ∀ i, List (T i)) :=
  Build e (fun i => seqData (code i) (xs i))

namespace SeqE

theorem change (a : SeqE e code xs) (h : ∀ i, xs i=ys i) : SeqE e code ys :=
  funext h ▸ a

theorem «over» (a : SeqE e code xs) (w : Over e d r) :
    SeqE d (fun j => code (r j)) (fun j => xs (r j)) := a.lift w

theorem length (a : SeqE e code xs) : NatE e (fun i => (xs i).length) := a.fst

theorem entries (a : SeqE e code xs) : ListE e (fun i => (xs i).map (code i)) := a.snd

theorem count (a : SeqE e code xs) : Poly e.s (fun i => (xs i).length) :=
  a.entries.length_poly.down (fun _ => (List.length_map _).symm.le)

theorem nil (e : Env ι) (code : ∀ i, T i → Data) :
    SeqE e code (fun _ => []) := (NatE.lit e 0).pair (ListE.nil e)

theorem cons (a : SeqE e code xs) {x : ∀ i, T i} (b : Build e (fun i => code i (x i))) :
    SeqE e code (fun i => x i :: xs i) :=
  (a.length.add (NatE.lit e 1)).pair (b.pair a.entries)

theorem read (a : SeqE e code xs) {k : ι → ℕ} (h : NatE e k)
    (valid : ∀ i, k i < (xs i).length) :
    Build e (fun i => code i ((xs i)[k i]'(valid i))) :=
  (a.entries.get h (fun i => by rw [List.length_map]; exact valid i)).congr
    fun _ => List.getElem_map _

theorem table_eq {V : Type} (f : V → Data) (l : List V) :
    table (fun j : Fin l.length => f (l.get j)) = pack (l.map f) := by
  unfold table
  rw [show (fun j : Fin l.length => f (l.get j))=f ∘ l.get from rfl,
    ← List.map_ofFn,List.ofFn_get]

theorem room (p : Poly e.s (fun i => (xs i).length))
    (b : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r →
      ∀ x : ∀ j, T (r j), Poly d.s (fun j => (code (r j) (x j)).size)) :
    Poly e.s (fun i => (seqData (code i) (xs i)).size) := by
  have u := poly_table (F:=fun i j => code i ((xs i).get j)) p
    (b (Over.pull e (row (n:=fun i => (xs i).length))) (fun j => (xs j.1).get j.2))
  simp only [table_eq] at u
  exact polyPair ((poly_bits p).add (Bound.lit _ 1)) u

theorem ofRead (h : NatE e (fun i => (xs i).length)) (p : Poly e.s (fun i => (xs i).length))
    (read : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r → ∀ k : κ → ℕ,
      NatE d k → ∀ valid : ∀ j, k j < (xs (r j)).length,
      Build d (fun j => code (r j) ((xs (r j))[k j]'(valid j)))) :
    SeqE e code xs := by
  have u := Build.tabulate h p (fun i j => code i ((xs i).get j))
    (read (tab_over h) col (tab_index h) col_lt)
  exact h.pair (u.congr fun _ => table_eq _ _)

theorem map (a : SeqE e code xs) (f : ∀ i, T i → U i)
    (b : ∀ {κ : Type} {d : Env κ} {r : κ → ι}, Over e d r →
      ∀ x : ∀ j, T (r j), Build d (fun j => code (r j) (x j)) →
      Build d (fun j => out (r j) (f (r j) (x j)))) :
    SeqE e out (fun i => (xs i).map (f i)) := by
  refine ofRead (a.length.congr fun _ => (List.length_map _).symm)
    (a.count.down fun _ => (List.length_map _).le) ?_
  intro κ d r w k hk valid
  have u (j : κ) : k j < (xs (r j)).length := by simpa only [List.length_map] using valid j
  exact (b w _ ((a.over w).read hk u)).congr fun _ => by rw [List.getElem_map]

theorem append (a : SeqE e code xs) (b : SeqE e code ys) :
    SeqE e code (fun i => xs i ++ ys i) := by
  refine ofRead ((a.length.add b.length).congr fun _ => List.length_append.symm)
    ((a.count.add b.count).down fun _ => List.length_append.le) ?_
  intro κ d r w k hk valid
  let P := fun j => k j < (xs (r j)).length
  refine Build.branch P (hk.lt (a.length.lift w)) ?_ ?_
  · let v := Over.restrict d P
    exact ((a.over (w.trans v)).read (hk.lift v) (fun j => j.property)).congr fun j => by
      rw [List.getElem_append_left j.property]
  · let v := Over.restrict d (fun j => ¬P j)
    have u (j : {j // ¬P j}) : k j.val - (xs (r j.val)).length < (ys (r j.val)).length := by
      have := valid j.val
      rw [List.length_append] at this
      omega
    exact ((b.over (w.trans v)).read ((hk.sub (a.length.lift w)).lift v) u).congr fun j => by
      rw [List.getElem_append_right (Nat.le_of_not_lt j.property)]

end SeqE
end ECDLP.RAM
