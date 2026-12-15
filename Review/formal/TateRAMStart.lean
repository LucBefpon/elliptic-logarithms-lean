import Review.formal.TateRAMRow

/-! # The initial suffix row and its terminal values -/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {I J : ι → Type} {a : ∀ i, Axes (I i)} {b : ∀ i, Axes (J i)}
    {x y : ∀ i, I i} {z : ∀ i, J i} {p : ι → Prime} {n : ι → ℕ}
open ECDLP.Tate.Schedule.Lazy ECDLP.Tate.Suffix
variable {X Y : ∀ i, (p i).K × (p i).K}
    {u v t : ∀ i, Four (p i).K} {E : ∀ i, Clear.Key (I i) → (p i).K}
open ECDLP.Tate.Lattice ECDLP.Parameters
variable [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)]
    {pick : ∀ i, Picker (I i)} {d : ∀ i, I i → ℤ} {k : ι → ℕ}

namespace Seeds
variable (h : Seeds e a E)
include h

omit [∀ i, Fintype (I i)] in
theorem advance {s t : ι → ℤ} {l : ι → Bool} {X Y Z : ∀ i, Four (p i).K}
    (u : IndexE e a x) (v : IndexE e a y) (ne : ∀ i, x i≠y i)
    (left : IntE e s) (right : IntE e t) (blank : BoolE e l)
    (b : FourE e X) (c : FourE e Y) (w : FourE e Z) :
    FourE e (fun i => Suffix.advance (E i) (x i) (y i) (ne i) (s i) (t i) (l i)
      (X i) (Y i) (Z i)) :=
  let together := h.pair u v ne left right
  FourE.ite (fun i => l i=true) (by simpa using blank) together
    (FourE.combine b (h.single u s) (h.single v t) c w together (h.pair u v ne left right.neg))

theorem firstCell (pick : ∀ i, Picker (I i)) (v : Signal e a d)
    (valid : ∀ i, Lattice.Signed (d i)) (u : IndexE e a x) :
    FourE e (fun i => Suffix.row (E i) (pick i) (a i) (d i) (a i).size (rank (a i) (x i))) := by
  refine (FourE.ite _ ((v.get u).eq (IntE.lit e 0)) h.empty
    (h.single u (fun i => d i (x i)))).congr ?_
  intro i
  unfold Suffix.row
  split
  · rename_i z
    rw [omit_zero _ _ _ z, tail_empty, Suffix.zero]
  rename_i nz
  rw [Suffix.start _ _ (valid i) _ nz, Suffix.singleton _ _ _ nz (valid i _)]

theorem start (pick : ∀ i, Picker (I i)) (v : Signal e a d)
    (valid : ∀ i, Lattice.Signed (d i)) :
    RowE e a E pick d (fun i => (a i).size) := by
  refine RowE.generate h.axis ?_
  intro κ f r w j hj _
  let m := h.lift w
  let b := fun i => j i < (a (r i)).size
  refine FourE.branch m.toPrimeE b (hj.lt m.axis.len) ?_ ?_
  · let t := Over.restrict f b
    let z := w.trans t
    let k := fun i : {i // b i} => (⟨j i.val,i.property⟩ : Fin (a (r i.val)).size)
    have u := IndexE.enum (fun i : {i // b i} => a (r i.val)) k (hj.over t)
    refine ((h.lift z).firstCell (fun i => pick (r i.val)) (v.lift z)
      (fun i => valid (r i.val)) u).congr ?_
    intro i
    rw [rank, Equiv.symm_apply_apply]
  have t := Over.restrict f (fun i => ¬b i)
  refine ((m.lift t).empty).congr ?_
  intro i
  have le : (a (r i.val)).size ≤ j i.val := Nat.le_of_not_lt i.property
  rw [Suffix.row, Suffix.drop _ _ le, Suffix.tail_empty,Suffix.zero]

end Seeds
end ECDLP.Tate.Uniform
