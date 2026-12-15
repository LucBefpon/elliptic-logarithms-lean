import Review.formal.TateRAMSuffix

/-!
# Common denominator by streaming all signed patterns and cross gaps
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

omit [∀ i, DecidableEq (I i)] in
theorem Extent.elemProd (h : Extent e a) (m : PrimeE e p)
    (g : ∀ i, I i → (p i).K)
    (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ j : ∀ v, I (r v), IndexE f (fun v => a (r v)) j →
        Elem f (fun v => g (r v) (j v))) :
    Elem e (fun i => ∏ j, g i j) :=
  (m.prod h.len h.time (fun i j => g i ((a i).enum j))
    (fun w j hj => body w _ (IndexE.enum _ j hj))).congr (fun i =>
      Fintype.prod_equiv (a i).enum _ _ (fun _ => rfl))

omit [∀ i, DecidableEq (I i)] in
theorem Extent.elemSum (h : Extent e a) (m : PrimeE e p)
    (g : ∀ i, I i → (p i).K)
    (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ j : ∀ v, I (r v), IndexE f (fun v => a (r v)) j →
        Elem f (fun v => g (r v) (j v))) :
    Elem e (fun i => ∑ j, g i j) :=
  (m.sum h.len h.time (fun i j => g i ((a i).enum j))
    (fun w j hj => body w _ (IndexE.enum _ j hj))).congr (fun i =>
      Fintype.sum_equiv (a i).enum _ _ (fun _ => rfl))

namespace Seeds
variable (h : Seeds e a E) (ordered : ∀ i, Ordered (a i) (pick i))
include h ordered

theorem pattern {u : ∀ i, I i → Fin 3}
    (z : IndexE e (fun i => (a i).powers 3) u) :
    Elem e (fun i => Lazy.one (E i) (pick i) (.inl (u i))) := by
  have v : Signal e a (fun i => Clear.decode (u i)) := by
    constructor
    intro κ f r w j hj
    exact (IntE.natCast ((z.lift w).power (h.axis.lift w) hj)).sub (IntE.lit f 1)
  have t := (h.signed ordered v (fun _ => Clear.signed_decode _)).x.fst
  exact Elem.ite _ (v.isZero h.axis) h.one t

theorem place {u : ∀ i, Clear.Places (I i)}
    (z : IndexE e (fun i => (a i).places) u) :
    Elem e (fun i => Lazy.one (E i) (pick i) (u i)) := by
  refine ⟨h.toPrimeE,?_⟩
  refine z.select (a:=fun i => (a i).powers 3) (b:=fun i => (a i).pair)
    (h.axis.powers 3).len (fun i j => .n (Lazy.one (E i) (pick i) j).val) ?_ ?_
  · intro κ f r w j hj
    exact ((h.lift w).pattern (fun i => ordered (r i)) hj).val
  intro κ f r w j hj
  let x := h.readX w _ (hj.fst (h.axis.len.over w))
  let y := h.readX w _ (hj.snd (h.axis.len.over w))
  have t := (hj.fst (h.axis.len.over w)).eq (hj.snd (h.axis.len.over w))
  exact (Elem.ite _ t (h.one.lift w) ((x.sub y).powNat 2)).val

theorem common :
    Elem e (fun i => Clear.Stream.run (E i) (pick i)) := by
  refine (h.axis.places.elemProd h.toPrimeE (fun i => Lazy.one (E i) (pick i))
    (fun w _ hj => (h.lift w).place (fun _ => ordered _) hj)).congr ?_
  intro i
  exact (Lazy.total_eq (E i) (pick i)).trans (Clear.Stream.run_eq _ _).symm
end Seeds
end ECDLP.Tate.Uniform
