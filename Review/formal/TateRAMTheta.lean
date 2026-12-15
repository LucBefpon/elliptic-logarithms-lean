import Review.formal.TateRAMRevert

/-!
# First-order uniformity of the finite theta expression at either jet level

Every primitive below has a fixed RAM implementation. The only products
of varying length in this interface are the finite Euler factors.
-/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
variable {ι : Type} {e : Env ι} {p : ι → Prime} {H : ι → ℕ}
    {A : ι → Type} {u : ∀ i, Ops (A i)} {P : (∀ i, A i) → Prop}

structure AlgebraE {A : ι → Type} (u : ∀ i, Ops (A i)) (H : ι → ℕ)
    (P : (∀ i, A i) → Prop) : Prop where
  lit : ∀ k : Fin 1025, P (fun i => (u i).lit k)
  neg : ∀ {x}, P x → P (fun i => (u i).neg (x i))
  add : ∀ {x y}, P x → P y → P (fun i => (u i).add (x i) (y i))
  sub : ∀ {x y}, P x → P y → P (fun i => (u i).sub (x i) (y i))
  mul : ∀ {x y}, P x → P y → P (fun i => (u i).mul (x i) (y i))
  inv : ∀ {x}, P x → P (fun i => (u i).inv (x i))
  pow : ∀ {x}, P x → ∀ n : ℕ, P (fun i => (u i).pow (x i) n)
  product : ∀ {z x}, P z → P x → P (fun i => (u i).product (H i) (z i) (x i))

theorem Precision.simple (d : Precision e p H) :
    AlgebraE (fun i => Exec.simple (K:=(p i).K) (p i).q (H i)) H (fun a => Line e a) where
  lit k := Line.lit d (d.toPrimeE.lit k.val)
  neg h := h.neg d
  add h g := h.add g d
  sub h g := h.sub g d
  mul h g := h.mul g d
  inv h := h.inv d
  pow h n := h.pow d (NatE.lit e n) (Bound.lit _ n)
  product h g := by
    refine Line.prod d d.len d.size _ ?_
    intro κ f r w j hj
    let t := d.lift w
    have b := (w.subexp d.size).down (fun v => (j v).isLt)
    have r := (h.lift w).pow t (hj.add (NatE.lit f 1)) b
    exact (Line.lit t (t.toPrimeE.lit 1)).sub (r.mul (g.lift w) t) t

theorem Precision.nested (d : Precision e p H) :
    AlgebraE (fun i => Exec.nested (K:=(p i).K) (p i).q (H i)) H (fun a => GridE e a) where
  lit k := GridE.lit d (d.toPrimeE.lit k.val)
  neg h := h.neg d
  add h g := h.add g d
  sub h g := h.sub g d
  mul h g := h.mul g d
  inv h := h.inv d
  pow h n := h.pow d (NatE.lit e n) (Bound.lit _ n)
  product h g := by
    refine GridE.prod d d.len d.size _ ?_
    intro κ f r w j hj
    let t := d.lift w
    have b := (w.subexp d.size).down (fun v => (j v).isLt)
    have r := (h.lift w).pow t (hj.add (NatE.lit f 1)) b
    exact (GridE.lit t (t.toPrimeE.lit 1)).sub (r.mul (g.lift w) t) t

namespace AlgebraE
variable (a : AlgebraE u H P) {z x y w : ∀ i, A i}
include a

theorem sq (h : P x) : P (fun i => (u i).sq (x i)) := a.pow h 2

theorem cube (h : P x) : P (fun i => (u i).cube (x i)) := a.pow h 3

theorem eulerInv (h : P z) : P (fun i => (u i).eulerInv (H i) (z i)) :=
  a.inv (a.product h (a.lit 1))

theorem c (h : P z) : P (fun i => (u i).c (H i) (z i)) := a.cube (a.eulerInv h)

theorem half (h : P z) (s : P x) : P (fun i => (u i).half (H i) (z i) (x i)) :=
  let b := a.sq s
  let l := a.product h (a.inv b)
  let r := a.product h b
  a.mul (a.sub s (a.inv s)) (a.mul (a.mul l r) (a.sq (a.eulerInv h)))

theorem E2 (h : P z) (s : P x) : P (fun i => (u i).E2 (H i) (z i) (x i)) :=
  a.sq (a.half h s)

theorem D (h : P z) (s : P x) (t : P y) :
    P (fun i => (u i).D (H i) (z i) (x i) (y i)) :=
  a.mul (a.half h (a.mul s t)) (a.half h (a.mul s (a.inv t)))

theorem four (h : P z) (s : P x) (t : P y) (v : P w) :
    P (fun i => (u i).four (H i) (z i) (x i) (y i) (w i)) :=
  a.mul (a.D h (a.mul s t) v) (a.D h (a.mul s (a.inv t)) v)

end AlgebraE
end ECDLP.Tate.Uniform
