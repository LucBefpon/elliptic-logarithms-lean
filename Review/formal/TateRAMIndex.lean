import Review.formal.TateRAMPoint

/-!
# Uniform ordinal arithmetic for varying finite sets

Objects are accessed via ordinals of explicit bijections. None of these
closures materializes the full set of choices, keys or signs.
-/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {I J : ι → Type} {a : ∀ i, Axes (I i)} {b : ∀ i, Axes (J i)}
    {x y : ∀ i, I i} {z : ∀ i, J i} {p : ι → Prime} {n : ι → ℕ}

structure Extent (e : Env ι) {I : ι → Type} (a : ∀ i, Axes (I i)) : Prop where
  len : NatE e (fun i => (a i).size)
  time : Subexp e.s (fun i => (a i).size)

structure AxisE (e : Env ι) {I : ι → Type} (a : ∀ i, Axes (I i)) : Prop where
  len : NatE e (fun i => (a i).size)
  dim : SmallDim e.s (fun i => (a i).size)

structure IndexE (e : Env ι) {I : ι → Type} (a : ∀ i, Axes (I i)) (x : ∀ i, I i) : Prop where
  ord : NatE e (fun i => ((a i).enum.symm (x i)).val)

abbrev rank {U : Type} (a : Axes U) := fun j => (a.enum.symm j).val

namespace IndexE
theorem lift (h : IndexE e a x) (w : Over e f r) :
    IndexE f (fun j => a (r j)) (fun j => x (r j)) := ⟨h.ord.lift w⟩

theorem eq [∀ i, DecidableEq (I i)] (h : IndexE e a x) (k : IndexE e a y) :
    BoolE e (fun i => decide (x i=y i)) :=
  BoolE.congr (h.ord.eq k.ord) fun i => by
    simp only [Fin.val_inj, Equiv.apply_eq_iff_eq]

theorem enum (a : ∀ i, Axes (I i)) (j : ∀ i, Fin (a i).size)
    (h : NatE e (fun i => (j i).val)) : IndexE e a (fun i => (a i).enum (j i)) :=
  ⟨h.congr fun i => by simp⟩

theorem pair (h : IndexE e a x) (k : IndexE e a y)
    (v : NatE e (fun i => (a i).size)) :
    IndexE e (fun i => (a i).pair) (fun i => (x i,y i)) :=
  ⟨k.ord.add (v.mul h.ord)⟩

theorem fst {t : ∀ i, I i × I i} (h : IndexE e (fun i => (a i).pair) t)
    (v : NatE e (fun i => (a i).size)) : IndexE e a (fun i => (t i).1) := by
  refine ⟨(h.ord.div v).congr ?_⟩
  intro i
  have u := congrArg (fun x => (x.1 : Fin (a i).size).val)
    (finProdFinEquiv.symm_apply_apply
      (((a i).enum.symm (t i).1),((a i).enum.symm (t i).2)))
  exact u

theorem snd {t : ∀ i, I i × I i} (h : IndexE e (fun i => (a i).pair) t)
    (v : NatE e (fun i => (a i).size)) : IndexE e a (fun i => (t i).2) := by
  refine ⟨(h.ord.mod v).congr ?_⟩
  intro i
  exact congrArg (fun x => (x.2 : Fin (a i).size).val)
    (finProdFinEquiv.symm_apply_apply
      (((a i).enum.symm (t i).1),((a i).enum.symm (t i).2)))

theorem inl (h : IndexE e a x) (b : ∀ i, Axes (J i)) :
    IndexE e (fun i => (a i).combine (b i)) (fun i => Sum.inl (x i)) :=
  ⟨h.ord⟩

theorem inr (h : IndexE e b z) (a : ∀ i, Axes (I i))
    (v : NatE e (fun i => (a i).size)) :
    IndexE e (fun i => (a i).combine (b i)) (fun i => Sum.inr (z i)) :=
  ⟨v.add h.ord⟩
end IndexE

namespace Extent
theorem lift (h : Extent e a) (w : Over e f r) :
    Extent f (fun j => a (r j)) := ⟨h.len.lift w,w.subexp h.time⟩

theorem fin (h : NatE e n) (t : Subexp e.s n) :
    Extent e (fun i => Axes.fin (n i)) := ⟨h,t⟩

theorem combine (h : Extent e a) (k : Extent e b) :
    Extent e (fun i => (a i).combine (b i)) := ⟨h.len.add k.len,h.time.add k.time⟩

theorem pair (h : Extent e a) : Extent e (fun i => (a i).pair) :=
  ⟨h.len.mul h.len,h.time.mul h.time⟩

theorem prod (h : Extent e a) (d : PrimeE e p) (u : ∀ i, I i → Code (p i).K)
    (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ j : ∀ v, I (r v), IndexE f (fun v => a (r v)) j →
        CodeE f (fun v => u (r v) (j v))) :
    CodeE e (fun i => (a i).loop true (u i)) :=
  CodeE.prod d h.len h.time (fun i j => u i ((a i).enum j))
    (fun w j hj => body w _ (IndexE.enum _ j hj))

theorem sum (h : Extent e a) (d : PrimeE e p) (u : ∀ i, I i → Code (p i).K)
    (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ j : ∀ v, I (r v), IndexE f (fun v => a (r v)) j →
        CodeE f (fun v => u (r v) (j v))) :
    CodeE e (fun i => (a i).loop false (u i)) :=
  CodeE.sum d h.len h.time (fun i j => u i ((a i).enum j))
    (fun w j hj => body w _ (IndexE.enum _ j hj))
end Extent

namespace AxisE
theorem lift (h : AxisE e a) (w : Over e f r) :
    AxisE f (fun j => a (r j)) := ⟨h.len.lift w,w.smallDim h.dim⟩

theorem extent (h : AxisE e a) : Extent e a := ⟨h.len,h.dim.poly.time⟩

theorem keys (h : AxisE e a) : Extent e (fun i => (a i).keys) :=
  (show Extent e (fun _ => Axes.mk 2 finTwoEquiv) from ⟨NatE.lit _ 2,Bound.lit _ 2⟩).combine
    (h.extent.combine h.extent.pair)

theorem signs (h : AxisE e a) : Extent e (fun i => (a i).signs) :=
  ⟨(NatE.lit _ 2).pow h.len h.dim.poly,Poly.raise (Bound.lit _ 2) h.dim⟩

theorem powers (h : AxisE e a) (m : ℕ) : Extent e (fun i => (a i).powers m) :=
  ⟨(NatE.lit _ m).pow h.len h.dim.poly,Poly.raise (Bound.lit _ m) h.dim⟩

theorem places (h : AxisE e a) : Extent e (fun i => (a i).places) :=
  (h.powers 3).combine h.extent.pair
end AxisE

end ECDLP.Tate.Uniform
