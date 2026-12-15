import Review.formal.TateRAMStage
import Review.formal.TateExecPoint
import Review.formal.RAMInt

/-! # Point deformation with both finite sign choices -/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
open WeierstrassCurve
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {p : ι → Prime} {H : ι → ℕ} {W : ∀ i, Affine (p i).K} {g : ∀ i, (p i).K}

namespace PathE
variable (h : PathE e p H W g) {u : ∀ i, Code (p i).K} {x : ∀ i, (p i).K}
    {b : ι → Bool}
include h

theorem inner : FrameE (fun a => GridE e (p:=p) a) (fun i => (route p H W g i).inner) :=
  let d := h.toPrecision
  ⟨GridE.C d h.chart.z, GridE.C d h.chart.l, GridE.C d h.chart.r, GridE.C d h.chart.ia,
    GridE.C d h.chart.ib, GridE.C d h.chart.id⟩

theorem start (w : CodeE e u) :
    Line e (fun i => (origin p H W i).start (u i)) :=
  let v := Line.C h.toPrecision w
  let a := h.simple
  a.add h.inv12 (a.inv (a.sq (a.sub v (a.inv v))))

theorem X (w : CodeE e u) (s : Elem e x) :
    Line e (fun i => (origin p H W i).X (u i) (x i)) :=
  let r := h.start w
  let a := h.simple
  a.add r (a.mul (Line.X h.toPrecision) (a.sub (Line.lit h.toPrecision s) r))

theorem perturb (w : CodeE e u) :
    GridE e (fun i => (origin p H W i).perturb (u i)) :=
  h.nested.add (GridE.C h.toPrecision (Line.C h.toPrecision w)) (GridE.X h.toPrecision)

theorem pointEquation (w : CodeE e u) (s : Elem e x) :
    GridE e (fun i => (route p H W g i).pointEquation (u i) (x i)) :=
  let a := h.nested
  let v := h.perturb w
  let z := a.sub (GridE.C h.toPrecision h.z) (GridE.C h.toPrecision (h.X w s))
  a.add (a.h h.inner v)
    (a.mul (a.mul z (GridE.C h.toPrecision h.reciprocal)) (a.E2 h.inner.z v))

theorem U (w : CodeE e u) (s : Elem e x) :
    Line e (fun i => (route p H W g i).U (u i) (x i)) :=
  h.simple.add (Line.C h.toPrecision w) ((h.pointEquation w s).argument h.toPrecision)

theorem arg (w : CodeE e u) (s : Elem e x) (t : BoolE e b) :
    Line e (fun i => (route p H W g i).arg (u i) (x i) (b i)) :=
  let a := h.U w s
  Line.ite (fun i => b i = true) (by simpa using t) a (h.simple.inv a)

theorem invE2 (w : CodeE e u) (s : Elem e x) :
    Line e (fun i => (route p H W g i).invE2 (u i) (x i)) :=
  h.simple.inv (h.simple.E2 h.nome (h.U w s))

theorem T (w : CodeE e u) (s : Elem e x) (t : BoolE e b) :
    Line e (fun i => (route p H W g i).T (u i) (x i) (b i)) :=
  let a := h.simple
  let y := h.arg w s t
  let l := a.neg (a.half h.nome (a.mul y y))
  a.mul h.k (a.mul l (a.sq (h.invE2 w s)))

theorem Y (w : CodeE e u) (s : Elem e x) (t : BoolE e b) :
    Line e (fun i => (route p H W g i).Y (u i) (x i) (b i)) :=
  let a := h.simple
  let y := a.mul h.a₁ (h.X w s)
  a.mul (a.mul (a.lit 6) h.inv12) (a.sub (a.sub (h.T w s t) y) h.a₃)

end PathE
end ECDLP.Tate.Uniform
