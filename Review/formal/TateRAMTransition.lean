import Review.formal.TateRAMStart

/-!
# From the current suffix row to the next

Only a strict earlier index enters the signed pair computation. The
sentinel and any later index are copied from the column of the new
suffix start. Indices with zero entries are handled by copying as well.
-/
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
variable (h : Seeds e a E) (ordered : ∀ i, Ordered (a i) (pick i))
    (s : Signal e a d) (valid : ∀ i, Lattice.Signed (d i))
include h ordered s valid

theorem active (l : IndexE e a x) (r : IndexE e a y)
    (lt : ∀ i, rank (a i) (x i) < rank (a i) (y i))
    (u : RowE e a E pick d (fun i => rank (a i) (y i)+1)) :
    FourE e (fun i => Suffix.row (E i) (pick i) (a i) (d i) (rank (a i) (y i))
      (rank (a i) (x i))) := by
  have ne : ∀ i, x i≠y i := fun i w => (lt i).ne (congrArg _ w)
  have base := u.get h.toPrimeE h.axis.len (fun _ => le_rfl)
  have first := u.get h.toPrimeE l.ord (fun _ => (Fin.isLt _).le)
  have second := u.get h.toPrimeE r.ord (fun _ => (Fin.isLt _).le)
  have z := (s.tail (r.ord.add (NatE.lit _ 1))).isZero h.axis
  have calc' := h.advance l r ne (s.get l) (s.get r) z base first second
  refine (FourE.ite _ ((s.get r).eq (IntE.lit _ 0)) first
    (FourE.ite _ ((s.get l).eq (IntE.lit _ 0)) second calc')).congr ?_
  intro i
  split
  · rename_i y0
    unfold Suffix.row
    rw [Suffix.skip _ _ _ y0]
  rename_i y0
  split
  · rename_i x0
    unfold Suffix.row
    rw [Suffix.copy _ _ _ _ x0]
  rename_i x0
  exact ((ordered i).advance (E i) (valid i) (lt i) x0 y0).symm

theorem update (u : IndexE e a y)
    (z : RowE e a E pick d (fun i => rank (a i) (y i)+1)) :
    RowE e a E pick d (fun i => rank (a i) (y i)) := by
  refine RowE.generate h.axis ?_
  intro κ f r w j hj _
  let m := h.lift w
  let k := u.lift w
  let b := fun i => j i < rank (a (r i)) (y (r i))
  refine FourE.branch m.toPrimeE b (hj.lt k.ord) ?_ ?_
  · let t := Over.restrict f b
    let c := w.trans t
    let x := fun i : {i // b i} =>
      (⟨j i.val,i.property.trans (rank_lt (a (r i.val)) (y (r i.val)))⟩ : Fin (a (r i.val)).size)
    have u' := IndexE.enum (fun i : {i // b i} => a (r i.val)) x (hj.over t)
    have p (i : {i // b i}) : rank (a (r i.val)) ((a (r i.val)).enum (x i)) = j i.val :=
      by rw [rank,Equiv.symm_apply_apply]
    refine ((h.lift c).active (fun i => ordered (r i.val)) (s.lift c)
      (fun i => valid (r i.val)) u' (u.lift c)
      (fun i => (p i).trans_lt i.property) (z.lift c)).congr ?_
    intro i
    rw [p i]
  let t := Over.restrict f (fun i => ¬b i)
  let c := w.trans t
  have v := (z.lift c).get (h.lift c).toPrimeE (u.lift c).ord (fun _ => (Fin.isLt _).le)
  refine v.congr ?_
  intro i
  have dt : rank (a (r i.val)) (y (r i.val)) ≤ j i.val := Nat.le_of_not_lt i.property
  unfold Suffix.row
  rw [Suffix.same _ _ _ dt]
end Seeds
end ECDLP.Tate.Uniform
