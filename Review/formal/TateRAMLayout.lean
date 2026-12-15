import Review.formal.TateRAMRect

/-! # Coordinate access in a variable flattened rectangle -/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {I J : ι → Type} {a : ∀ i, Axes (I i)} {b : ∀ i, Axes (J i)}
    {x y : ∀ i, I i} {z : ∀ i, J i} {p : ι → Prime} {n : ι → ℕ}
open ECDLP.Laurent
variable {m : ι → ℕ} {u : ∀ i, Job (I i) (m i)}
    {l : ι → Gates} {q : ∀ i, Choice (l i)}
open ECDLP.FourierBox
variable {y' : ∀ i, Vec (Fin (m i+(l i).length*4))} {k : ∀ i, Row (l i)}

abbrev slotAxes (g : Gates) : Axes (Row g × Fin 4) :=
  ⟨g.length*4,finProdFinEquiv.symm⟩

abbrev layoutAxes (n : ℕ) (g : Gates) : Axes (Ax (Fin n) g) :=
  (Axes.fin n).combine (slotAxes g)

structure LayoutE (e : Env ι) (m : ι → ℕ) (l : ι → Gates) : Prop extends GatesE e l where
  base : NatE e m
  init : SmallDim e.s m

namespace LayoutE
variable (h : LayoutE e m l)
include h

theorem lift (w : Over e f r) : LayoutE f (fun i => m (r i)) (fun i => l (r i)) :=
  ⟨h.toGatesE.lift w,h.base.over w,w.smallDim h.init⟩

theorem size : NatE e (fun i => m i+(l i).length*4) :=
  h.base.add (h.len.mul (NatE.lit _ 4))

theorem small : SmallDim e.s (fun i => m i+(l i).length*4) :=
  (h.init.add (h.dim.scale 4)).down (fun _ => by omega)

theorem rest (v : ZVecE e y') :
    ZVecE e (fun i => Laurent.rest (pull (layout (m i) (l i)) (y' i))) := by
  refine VecE.generate h.base h.init.poly _ ?_
  intro κ f r w j hj
  exact VecE.get (VecE.lift v w) (fun i => layout (m (r i)) (l (r i)) (.inl (j i))) hj

theorem slots (v : ZVecE e y') (j : NatE e (fun i => (k i).val)) :
    SlotsE e (fun i => Laurent.slots (pull (layout (m i) (l i)) (y' i)) (k i)) := by
  constructor
  intro t
  exact VecE.get v (fun i => layout (m i) (l i) (.inr (k i,t)))
    (h.base.add ((NatE.lit _ t.val).add ((NatE.lit _ 4).mul j)))

theorem merge {z : ∀ i, Vec (Fin (m i))} (g : ZVecE e z) (s : ∀ i, Row (l i) → Slots)
    (v : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ j : ∀ i, Row (l (r i)), NatE f (fun i => (j i).val) →
        SlotsE f (fun i => s (r i) (j i))) :
    ZVecE e (fun i => Laurent.merge (z i) (s i) ∘ (layout (m i) (l i)).symm) := by
  refine VecE.generate h.size h.small.poly _ ?_
  intro κ f r w j hj
  let A := fun i => layoutAxes (m (r i)) (l (r i))
  have idx := IndexE.enum A j hj
  let F := fun i x => encI (Laurent.merge (z (r i)) (s (r i)) x)
  refine IndexE.select (a:=fun i => Axes.fin (m (r i))) (b:=fun i => slotAxes (l (r i)))
    idx (h.base.over w) F ?_ ?_
  · intro μ d u t y hy
    exact VecE.get (VecE.lift g (w.trans t)) y hy.ord
  intro μ d u t y hy
  have x : NatE d (fun i => (y i).1.val) :=
    (hy.ord.div (NatE.lit _ 4)).congr fun i =>
      congrArg (fun j => (j.1 : Row (l (r (u i)))).val)
        (finProdFinEquiv.symm_apply_apply (y i))
  have b : NatE d (fun i => (y i).2.val) :=
    (hy.ord.mod (NatE.lit _ 4)).congr fun i =>
      congrArg (fun j => (j.2 : Fin 4).val) (finProdFinEquiv.symm_apply_apply (y i))
  exact (v (w.trans t) (fun i => (y i).1) x).index (t:=fun i => (y i).2) b

theorem lower {lo : ∀ i, Vec (Fin (m i))} (g : ZVecE e lo) (d : NatE e n)
    (b : IndexE e (fun i => Axes.choices (l i)) q) :
    ZVecE e (fun i => Laurent.lower (n i) (l i) (q i) (lo i) ∘ (layout (m i) (l i)).symm) := by
  refine h.merge g (fun i j => (sheets (n i) (l i) (q i) j).lo) ?_
  intro κ f r w j hj
  have u := h.toGatesE.lift w
  exact (u.get j hj).lo (d.over w) ((b.lift w).choice u j hj)

theorem length {B : ∀ i, Vec (Fin (m i))} (g : ZVecE e B) (d : NatE e n)
    (b : IndexE e (fun i => Axes.choices (l i)) q) :
    ZVecE e (fun i => Laurent.length (n i) (l i) (q i) (B i) ∘ (layout (m i) (l i)).symm) := by
  refine h.merge g (fun i j => (sheets (n i) (l i) (q i) j).len) ?_
  intro κ f r w j hj
  have u := h.toGatesE.lift w
  exact (u.get j hj).len (d.over w) ((b.lift w).choice u j hj)
end LayoutE
end ECDLP.Tate.Uniform
