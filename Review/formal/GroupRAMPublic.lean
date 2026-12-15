import Review.formal.GroupRAMField
import Review.formal.TateExecIndex

/-!
Public inputs for the deformed Tate calculation. A coefficient is
regenerated from its axis number by a uniform program in each
extension of the current context.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open Tate Tate.Schedule.Exec
variable {ι κ : Type} {I : ι → Type} {F : ι → Extension}

structure PublicE (e : Env ι) (axis : ∀ i, Axes (I i))
    (d : ∀ i, Curve.Data (I i) (F i).K) : Prop where
  X : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
    ∀ a : ∀ j, I (r j), NatE f (fun j => ((axis (r j)).enum.symm (a j)).val) →
    FieldE f (F:=fun j => F (r j)) (fun j => (d (r j)).X (a j))
  Y : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
    ∀ a : ∀ j, I (r j), NatE f (fun j => ((axis (r j)).enum.symm (a j)).val) →
    FieldE f (F:=fun j => F (r j)) (fun j => (d (r j)).Y (a j))
  c : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
    ∀ a : ∀ j, I (r j), NatE f (fun j => ((axis (r j)).enum.symm (a j)).val) →
    FieldE f (F:=fun j => F (r j)) (fun j => (d (r j)).c (a j))
  cp : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
    ∀ a : ∀ j, I (r j), NatE f (fun j => ((axis (r j)).enum.symm (a j)).val) →
    ∀ b : ∀ j, I (r j), NatE f (fun j => ((axis (r j)).enum.symm (b j)).val) →
    FieldE f (F:=fun j => F (r j)) (fun j => (d (r j)).cp (a j) (b j))

theorem PublicE.lift {e : Env ι} {f : Env κ} {r : κ → ι} {axis : ∀ i, Axes (I i)}
    {d : ∀ i, Curve.Data (I i) (F i).K} (h : PublicE e (F:=F) axis d) (w : Over e f r) :
    PublicE f (I:=fun j => I (r j)) (F:=fun j => F (r j))
      (fun j => axis (r j)) (fun j => d (r j)) where
  X v := h.X (w.trans v)
  Y v := h.Y (w.trans v)
  c v := h.c (w.trans v)
  cp v := h.cp (w.trans v)

end ECDLP.RAM

