import Review.formal.TateRAMTarget
import Review.formal.TateExecStage

/-! # Nested uniform inversion at the two stages of the curve deformation -/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
open WeierstrassCurve
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {p : ι → Prime} {H : ι → ℕ} {W : ∀ i, Affine (p i).K} {g : ∀ i, (p i).K}

abbrev route (p : ι → Prime) (H : ι → ℕ) (W : ∀ i, Affine (p i).K)
    (g : ∀ i, (p i).K) (i : ι) := seed (p i).q (H i) (W i) (g i)

namespace PathE
variable (h : PathE e p H W g)
include h

theorem left : Line e (fun i => (route p H W g i).left) := Line.lit h.toPrecision h.root
theorem right : Line e (fun i => (route p H W g i).right) := h.simple.sq h.left

theorem anchors :
    FrameE (fun a => GridE e (p:=p) a) (fun i => (route p H W g i).anchors) :=
  h.nested.prepare (GridE.X h.toPrecision)
    (GridE.C h.toPrecision h.left) (GridE.C h.toPrecision h.right)

theorem equation : GridE e (fun i => (route p H W g i).equation) :=
  let a := h.nested
  let b := a.profile h.anchors
  let c := h.simple
  a.sub (a.mul (a.cube (a.invariantA b)) (a.sq (GridE.C h.toPrecision (c.invariantB h.target))))
    (a.mul (a.sq (a.invariantB b)) (a.cube (GridE.C h.toPrecision (c.invariantA h.target))))

theorem nome : Line e (fun i => (route p H W g i).nome) := h.equation.argument h.toPrecision

theorem chart :
    FrameE (fun a => Line e (p:=p) a) (fun i => (route p H W g i).chart) :=
  h.simple.prepare h.nome h.left h.right

theorem invariants :
    CoeffsE (fun a => Line e (p:=p) a) (fun i => (route p H W g i).invariants) :=
  h.simple.profile h.chart

theorem denominator : Line e (fun i => (route p H W g i).denominator) :=
  h.simple.mul (h.simple.invariantA h.target) (h.simple.invariantB h.invariants)
theorem s : Line e (fun i => (route p H W g i).s) :=
  let a := h.simple
  a.mul (a.mul (a.invariantB h.target) (a.invariantA h.invariants)) (a.inv h.denominator)
theorem reciprocal : Line e (fun i => (route p H W g i).reciprocal) :=
  h.simple.inv h.s
theorem z : Line e (fun i => (route p H W g i).z) :=
  let a := h.simple
  a.mul h.inv12 (a.sub h.target.lam (a.mul h.s h.invariants.lam))
theorem squareEquation : GridE e (fun i => (route p H W g i).squareEquation) :=
  let a := h.nested
  a.sub (a.sq (a.add (a.lit 1) (GridE.X h.toPrecision))) (GridE.C h.toPrecision (h.simple.cube h.s))
theorem k : Line e (fun i => (route p H W g i).k) :=
  h.simple.add (h.simple.lit 1) (h.squareEquation.argument h.toPrecision)

end PathE
end ECDLP.Tate.Uniform
