import Review.formal.TateRAMCommon
import Review.formal.TateRAMProgram

/-! # Uniform interpolation and signed-branch scalar access -/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
open WeierstrassCurve
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {p : ι → Prime} {H : ι → ℕ} {W : ∀ i, Affine (p i).K} {g : ∀ i, (p i).K}
    {I : ι → Type} {a : ∀ i, Axes (I i)} {d : ∀ i, Curve.Data (I i) (p i).K}
    {s : ∀ i, I i → Bool} {x y : ∀ i, I i}
variable {t : ∀ i, (p i).K} {j : ι → ℕ}

theorem PrimeE.recover (m : PrimeE e p) (idx : NatE e j)
    (u : ∀ i, (p i).K → (p i).K)
    (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ z : ∀ v, (p (r v)).K, Elem f z → Elem f (fun v => u (r v) (z v))) :
    Elem e (fun i => Interpolation.recover (j i) (u i)) := by
  apply Elem.neg
  refine m.scan (fun i z => (z.val: (p i).K)^(Fintype.card (p i).K - 1-j i)*u i z.val) ?_
  intro κ f r w z hz
  have q : NatE f (fun i => Fintype.card (p (r i)).K) :=
    (m.q.over w).congr (fun _ => (ZMod.card _).symm)
  have k := (q.sub (NatE.lit f 1)).sub (idx.over w)
  have lim : Subexp f.s (fun i => Fintype.card (p (r i)).K - 1-j (r i)) :=
    (w.subexp m.time).down (fun _ => by rw [ZMod.card];omega)
  exact (hz.pow k lim).mul (body w _ hz)

theorem Precision.label (m : Precision e p H) (v : Elem e t)
    (u : ∀ i, ℕ → (p i).K)
    (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ {k : κ → ℕ}, NatE f k → (∀ i, k i≤H (r i)) →
      Elem f (fun i => u (r i) (k i))) :
    Elem e (fun i => Inversion.atLabel (H i) (u i) (t i)) := by
  refine m.sumRange m.next m.limit _ ?_
  intro κ f r w j hj lt
  have le := fun i => Nat.le_of_lt_succ (lt i)
  exact (body w hj le).mul ((v.lift w).pow hj ((w.subexp m.size).down le))

namespace SheetE
variable (h : SheetE e p H W g a d s) (u : Elem e t)
include h u

theorem seeds :
    Seeds e a (fun i k => ((branch p H W g a d s i).env (t i) k).run) where
  toPrimeE := h.toPrimeE
  axis := h.axis
  w₁ := (h.a₁.value h.toPrecision u).run
  w₂ := (h.a₂.value h.toPrecision u).run
  w₃ := (h.a₃.value h.toPrecision u).run
  w₄ := (h.a₄.value h.toPrecision u).run
  w₆ := (h.a₆.value h.toPrecision u).run
  readX w _ hj := (((h.lift w).inputX hj).value (h.toPrecision.lift w) (u.lift w)).run
  readY w _ hj := (((h.lift w).inputY hj).value (h.toPrecision.lift w) (u.lift w)).run
  readC w _ hj := (((h.lift w).inputC hj).value (h.toPrecision.lift w) (u.lift w)).run
  readCP w _ hj _ hk := (((h.lift w).inputCP hj hk).value (h.toPrecision.lift w) (u.lift w)).run

theorem weights [∀ i, Fintype (I i)] :
    Elem e (fun i => ∏ j, ((branch p H W g a d s i).w (t i) j).run) :=
  h.axis.extent.elemProd h.toPrimeE _ (fun w _ hj =>
    (((h.lift w).weight hj).value (h.toPrecision.lift w) (u.lift w)).run)
end SheetE
end ECDLP.Tate.Uniform
