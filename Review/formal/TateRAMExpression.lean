import Review.formal.TateRAMLayout

/-! # Every polarized frequency probe has a uniform integer evaluation program -/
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

namespace JobE
variable (h : JobE e a u)
include h

theorem layoutE (t : GatesE e l) : LayoutE e m l := ⟨t,h.len,h.dim⟩

theorem shift : Signal e a (fun i => (u i).g) := ⟨h.g⟩

theorem linear {v : ∀ i, Vec (Fin (m i))} (y : ZVecE e v) (j : NatE e n) :
    Signal e a (fun i t => affine ((u i).x (n i) t) (v i)) := by
  constructor
  intro κ f r w x hx
  have b := h.form w (j.over w) x hx
  refine b.1.add (intSum (h.len.over w) (w.subexp h.dim.poly.time) _ ?_)
  intro μ d t z k hk
  have coeff : IntE d (fun i => ((u (r (t i))).x (n (r (t i))) (x (t i))).coeff (k i)) :=
    VecE.get (VecE.lift b.2 z) k hk
  exact coeff.mul (VecE.get (VecE.lift y (w.trans z)) k hk)

theorem expression (t : GatesE e l) (b : IndexE e (fun i => Axes.choices (l i)) q)
    (axis : AxisE e a) (y : ZVecE e y') :
    WordE e a (fun i => Exec.expression (u i) (l i) (q i)
      (pull (layout (m i) (l i)) (y' i))) := by
  constructor
  intro κ f r w x hx
  refine intSum (t.len.over w) (w.subexp t.dim.poly.time) _ ?_
  intro μ d k z j hj
  let c := w.trans z
  let h' := h.lift c
  let t' := t.lift c
  let p := h'.layoutE t'
  let v := VecE.lift y c
  let g := t'.get j hj
  let s := p.slots (k:=j) v hj
  let l' := fun i (n : ℕ) x => affine ((u (r (k i))).x n x)
    (Laurent.rest (pull (layout (m (r (k i))) (l (r (k i)))) (y' (r (k i)))))
  have x' := g.gate (v:=l') (axis.lift c) h'.shift
    (fun l => h'.linear (p.rest v) l) ((b.lift c).choice t' j hj) s
  exact x'.get (hx.lift z)
end JobE
end ECDLP.Tate.Uniform
