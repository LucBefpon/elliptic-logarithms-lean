import Review.formal.TateRAMChart
import Review.formal.TateExecTarget

/-! # Uniform generation of the quadratic target path -/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
open WeierstrassCurve
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {p : ι → Prime} {H : ι → ℕ} {W : ∀ i, Affine (p i).K} {g : ∀ i, (p i).K}

structure PathE (e : Env ι) (p : ι → Prime) (H : ι → ℕ)
    (W : ∀ i, Affine (p i).K) (g : ∀ i, (p i).K) : Prop extends Precision e p H where
  root : Elem e g
  w₁ : Elem e (fun i => (W i).a₁)
  w₂ : Elem e (fun i => (W i).a₂)
  w₃ : Elem e (fun i => (W i).a₃)
  w₄ : Elem e (fun i => (W i).a₄)
  w₆ : Elem e (fun i => (W i).a₆)

abbrev origin (p : ι → Prime) (H : ι → ℕ) (W : ∀ i, Affine (p i).K) (i : ι) :
    Params (p i).K := ⟨(p i).q,H i,W i⟩

namespace PathE
variable (h : PathE e p H W g)
include h

theorem lift (w : Over e f r) :
    PathE f (fun j => p (r j)) (fun j => H (r j)) (fun j => W (r j)) (fun j => g (r j)) :=
  ⟨h.toPrecision.lift w,h.root.lift w,h.w₁.lift w,h.w₂.lift w,h.w₃.lift w,
    h.w₄.lift w,h.w₆.lift w⟩

theorem inv12 : Line e (fun i => (origin p H W i).inv12) :=
  h.simple.inv (h.simple.lit 12)

theorem node {x : ∀ i, (p i).K} (v : Elem e x) :
    Line e (fun i => (origin p H W i).node (x i)) :=
  h.simple.mul (Line.lit h.toPrecision v) (h.simple.sq (Line.X h.toPrecision))

theorem quad {x y : ∀ i, Stream (p i).K} {z : ∀ i, (p i).K}
    (l : Line e x) (m : Line e y) (v : Elem e z) :
    Line e (fun i => (origin p H W i).quad (x i) (y i) (z i)) :=
  let a := h.simple
  let t := Line.X h.toPrecision
  a.add (a.add l (a.mul m t))
    (a.mul (a.sub (a.sub (Line.lit h.toPrecision v) l) m) (a.sq t))

theorem a₁ : Line e (fun i => (origin p H W i).a₁) := h.node h.w₁
theorem a₂ : Line e (fun i => (origin p H W i).a₂) := h.node h.w₂
theorem a₃ : Line e (fun i => (origin p H W i).a₃) := h.node h.w₃
theorem a₄ : Line e (fun i => (origin p H W i).a₄) :=
  let a := h.simple
  h.quad (a.mul (a.neg (a.lit 3)) (a.sq h.inv12)) (a.neg (a.lit 5)) h.w₄
theorem a₆ : Line e (fun i => (origin p H W i).a₆) :=
  let a := h.simple
  h.quad (a.mul (a.lit 2) (a.cube h.inv12)) (a.mul (a.neg (a.lit 7)) h.inv12) h.w₆

theorem target :
    CoeffsE (fun a => Line e (p:=p) a) (fun i => (origin p H W i).target) :=
  let a := h.simple
  ⟨a.neg (a.add (a.sq h.a₁) (a.mul (a.lit 4) h.a₂)),
    a.neg (a.add (a.mul (a.lit 2) h.a₄) (a.mul h.a₁ h.a₃)),
    a.neg (a.add (a.sq h.a₃) (a.mul (a.lit 4) h.a₆))⟩

end PathE
end ECDLP.Tate.Uniform
