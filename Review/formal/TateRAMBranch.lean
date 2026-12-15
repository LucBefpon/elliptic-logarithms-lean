import Review.formal.TateRAMChoice

/-! # Uniform path access at a varying axis of a signed branch -/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
open WeierstrassCurve
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {p : ι → Prime} {H : ι → ℕ} {W : ∀ i, Affine (p i).K} {g : ∀ i, (p i).K}
    {I : ι → Type} {a : ∀ i, Axes (I i)} {d : ∀ i, Curve.Data (I i) (p i).K}
    {s : ∀ i, I i → Bool} {x y : ∀ i, I i}

structure SheetE (e : Env ι) (p : ι → Prime) (H : ι → ℕ)
    (W : ∀ i, Affine (p i).K) (g : ∀ i, (p i).K)
    {I : ι → Type} (a : ∀ i, Axes (I i)) (d : ∀ i, Curve.Data (I i) (p i).K)
    (s : ∀ i, I i → Bool) : Prop extends PathE e p H W g where
  axis : AxisE e a
  signs : IndexE e (fun i => (a i).signs) s
  readX : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
    ∀ j : ∀ v, I (r v), IndexE f (fun v => a (r v)) j →
      Elem f (fun v => (d (r v)).X (j v))
  readY : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
    ∀ j : ∀ v, I (r v), IndexE f (fun v => a (r v)) j →
      Elem f (fun v => (d (r v)).Y (j v))
  readC : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
    ∀ j : ∀ v, I (r v), IndexE f (fun v => a (r v)) j →
      Elem f (fun v => (d (r v)).c (j v))
  readCP : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
    ∀ j : ∀ v, I (r v), IndexE f (fun v => a (r v)) j →
    ∀ k : ∀ v, I (r v), IndexE f (fun v => a (r v)) k →
      Elem f (fun v => (d (r v)).cp (j v) (k v))

abbrev branch (p : ι → Prime) (H : ι → ℕ) (W : ∀ i, Affine (p i).K)
    (g : ∀ i, (p i).K) {I : ι → Type} (a : ∀ i, Axes (I i))
    (d : ∀ i, Curve.Data (I i) (p i).K) (s : ∀ i, I i → Bool) (i : ι) :=
  sheet (p i).q (H i) (W i) (g i) (rank (a i)) (d i) (s i)

namespace SheetE
variable (h : SheetE e p H W g a d s)
include h

theorem lift (w : Over e f r) :
    SheetE f (fun j => p (r j)) (fun j => H (r j)) (fun j => W (r j)) (fun j => g (r j))
      (fun j => a (r j)) (fun j => d (r j)) (fun j => s (r j)) :=
  ⟨h.toPathE.lift w,h.axis.lift w,h.signs.lift w,
    fun z => h.readX (w.trans z),fun z => h.readY (w.trans z),
    fun z => h.readC (w.trans z),fun z => h.readCP (w.trans z)⟩

theorem initial (u : IndexE e a x) :
    CodeE e (fun i => (branch p H W g a d s i).initial (x i)) :=
  let k := h.axis.dim.down (g:=fun i => ((a i).enum.symm (x i)).val) (fun _ => (Fin.isLt _).le)
  (CodeE.read h.root).pow ((NatE.lit _ 2).pow u.ord k.poly) (Poly.raise (Bound.lit _ 2) k)

theorem weightPath {z : ∀ i, (p i).K} (b : Elem e z) :
    Line e (fun i => (origin p H W i).weightPath (z i)) :=
  let u := h.simple
  u.add (u.lit 1) (u.mul (Line.X h.toPrecision) (u.sub (Line.lit h.toPrecision b) (u.lit 1)))

theorem argument (u : IndexE e a x) :
    Line e (fun i => (branch p H W g a d s i).argument (x i)) :=
  h.arg (h.initial u) (h.readX (Over.refl _) _ u) (h.signs.sign h.axis u)

theorem weight (u : IndexE e a x) :
    Line e (fun i => (branch p H W g a d s i).weight (x i)) :=
  let l := h.simple
  let w := h.initial u
  let b := h.readX (Over.refl _) _ u
  let c := Line.lit h.toPrecision (h.readY (Over.refl _) _ u)
  let t := l.inv (h.T w b (BoolE.lit _ true))
  Line.ite (fun i => s i (x i) = true) (by simpa using h.signs.sign h.axis u)
    (l.mul (l.sub c (h.Y w b (BoolE.lit _ false))) t)
    (l.mul (l.sub (h.Y w b (BoolE.lit _ true)) c) t)

theorem inputX (u : IndexE e a x) :
    Line e (fun i => (branch p H W g a d s i).input (.X (x i))) :=
  h.X (h.initial u) (h.readX (Over.refl _) _ u)
theorem inputY (u : IndexE e a x) :
    Line e (fun i => (branch p H W g a d s i).input (.Y (x i))) :=
  h.Y (h.initial u) (h.readX (Over.refl _) _ u) (h.signs.sign h.axis u)
theorem inputC (u : IndexE e a x) :
    Line e (fun i => (branch p H W g a d s i).input (.c (x i))) :=
  h.weightPath (h.readC (Over.refl _) _ u)
theorem inputCP (u : IndexE e a x) (v : IndexE e a y) :
    Line e (fun i => (branch p H W g a d s i).input (.cp (x i) (y i))) :=
  h.weightPath (h.readCP (Over.refl _) _ u _ v)

end SheetE
end ECDLP.Tate.Uniform
