import Review.formal.TateRAMMatrix
import Review.formal.TateRAMExpression

/-! # Finite evaluation of each unit stream and restoration of negative powers -/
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
variable {v : ∀ i, Readings (I i) (p i).K} {s : ∀ i, (p i).K} {j : ∀ i, Key (I i)}

structure ReadingsE (e : Env ι) {p : ι → Prime} {I : ι → Type}
    (a : ∀ i, Axes (I i)) (v : ∀ i, Readings (I i) (p i).K) : Prop
    extends Precision e p (fun i => (v i).H) where
  axis : AxisE e a
  card : ∀ i, (v i).q=(p i).q
  units : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
    ∀ j : ∀ x, Key (I (r x)), IndexE f (fun x => (a (r x)).keys) j →
      Line f (fun x => (v (r x)).units (j x))
  c : Line e (fun i => (v i).c)
  r : Line e (fun i => (v i).r)

theorem SheetE.readings {H : ι → ℕ} {W : ∀ i, WeierstrassCurve.Affine (p i).K}
    {g : ∀ i, (p i).K} {d : ∀ i, Curve.Data (I i) (p i).K} {s : ∀ i, I i → Bool}
    [∀ i, DecidableEq (I i)] (h : SheetE e p H W g a d s) :
    ReadingsE e a (fun i => (branch p H W g a d s i).readings (rank (a i))) :=
  ⟨h.toPrecision,h.axis,fun _ => rfl,fun w _ u => (h.lift w).unit u,
    h.simple.c h.nome,h.reciprocal⟩

namespace ReadingsE
variable (h : ReadingsE e a v)
include h

theorem lift (w : Over e f r) : ReadingsE f (fun i => a (r i)) (fun i => v (r i)) :=
  ⟨h.toPrecision.lift w,h.axis.lift w,fun i => h.card (r i),
    fun z => h.units (w.trans z),h.c.lift w,h.r.lift w⟩

theorem cap : NatE e (fun i => Laurent.cap (v i).H) :=
  ((h.len.add (NatE.lit e 4)).pow (NatE.lit e 11) (Bound.lit _ 11)).add (NatE.lit e 1)

theorem capTime : Subexp e.s (fun i => Laurent.cap (v i).H) :=
  ((h.size.add (Bound.lit _ 4)).pow 11).add (Bound.lit _ 1)

theorem pos (t : Elem e s) (u : IndexE e (fun i => (a i).keys) j) :
    CodeE e (fun i => (v i).pos (s i) (j i)) := (h.units (Over.refl _) _ u).value h.toPrecision t

theorem neg (t : Elem e s) (u : IndexE e (fun i => (a i).keys) j) :
    CodeE e (fun i => (v i).neg (s i) (j i)) :=
  (((h.units (Over.refl _) _ u).inv h.toPrecision).value h.toPrecision t).congr
    (fun i => by rw [Readings.neg,h.card]; rfl)

theorem cAt (t : Elem e s) : CodeE e (fun i => (v i).cAt (s i)) := h.c.value h.toPrecision t
theorem rAt (t : Elem e s) : CodeE e (fun i => (v i).rAt (s i)) := h.r.value h.toPrecision t
theorem scale (t : Elem e s) : CodeE e (fun i => (v i).scale (s i)) :=
  ((h.rAt t).powNat 2).mul ((h.cAt t).powNat 4)

theorem restore (t : Elem e s) : CodeE e (fun i => (v i).restore (a i) (s i)) := by
  refine h.axis.keys.prod h.toPrimeE _ ?_
  intro κ f r w j hj
  have m := h.lift w
  exact (m.neg (t.lift w) hj).pow m.cap m.capTime

theorem scalar {z : ι → Marker.Gate} {b : ι → Fin 4}
    (t : Elem e s) (g : GateE e z) (l : NatE e (fun i => (b i).val)) :
    CodeE e (fun i => (v i).scalar (s i) (z i) (b i)) := by
  have cond (k : Fin 4) : BoolE e (fun i => decide (b i=k)) :=
    BoolE.congr (l.eq (NatE.lit e k.val)) (fun _ => by simp only [Fin.val_inj])
  have x := CodeE.ite _ (cond 3) (h.cAt t).neg (h.cAt t)
  have y := CodeE.ite _ (cond 0) (h.scale t).neg (CodeE.read h.zero)
  have z' := CodeE.ite _ (cond 0) (h.scale t) (CodeE.read h.zero)
  exact (CodeE.ite _ (g.kind.eq (NatE.lit e 0)) x
    (CodeE.ite _ (g.kind.eq (NatE.lit e 3)) y z')).congr (fun i => by cases z i <;> rfl)

theorem factor (t : Elem e s) (u : GatesE e l)
    (b : IndexE e (fun i => Axes.choices (l i)) q) :
    CodeE e (fun i => (v i).factor (s i) (l i) (q i)) := by
  refine CodeE.prod h.toPrimeE u.len u.dim.poly.time _ ?_
  intro κ f r w j hj
  have m := u.lift w
  exact (h.lift w).scalar (t.lift w) (m.get j hj) ((b.lift w).choice m j hj)

theorem atPoint {z : ∀ i, (p i).K} (t : Elem e s) (u : GatesE e l)
    (b : IndexE e (fun i => Axes.choices (l i)) q) (x : Elem e z) :
    CodeE e (fun i => (v i).atPoint (a i) (s i) (l i) (q i) (z i)) :=
  (h.factor t u b).mul ((h.restore t).mul (CodeE.read x))
end ReadingsE
end ECDLP.Tate.Uniform
