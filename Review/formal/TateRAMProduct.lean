import Review.formal.TateRAMLine

/-!
# Interpolated finite products, powers and inversion in one variable
-/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
variable {ι : Type} {e : Env ι} {p : ι → Prime} {H n : ι → ℕ}
    {a : ∀ i, Stream (p i).K}

namespace Line

theorem value (h : Line e a) (d : Precision e p H) {z : ∀ i, (p i).K} (u : Elem e z) :
    CodeE e (fun i => Stream.value (H i) (a i) (z i)) := by
  refine CodeE.sum d.toPrimeE d.next d.limit _ ?_
  intro κ f r w k hk
  have s := (w.subexp d.limit).down (fun v => (k v).isLt.le)
  exact (h.coeff w hk).mul ((CodeE.read (u.lift w)).pow hk s)

theorem prod (d : Precision e p H) (len : NatE e n) (time : Subexp e.s n)
    (x : ∀ i, Fin (n i) → Stream (p i).K)
    (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ j : ∀ v, Fin (n (r v)), NatE f (fun v => (j v).val) →
        Line f (fun v => x (r v) (j v))) :
    Line e (fun i => Stream.prod (p i).q (H i) (n i) (x i)) := by
  apply low d
  intro κ f r w j hj _
  refine CodeE.extract (d.lift w).toPrimeE hj _ ?_
  intro μ m u z s hs
  have h := w.trans z
  refine CodeE.prod (d.lift h).toPrimeE (len.lift h) (h.subexp time) _ ?_
  intro τ g l t k hk
  exact (body (h.trans t) k hk).value (d.lift (h.trans t)) (hs.lift t)

theorem pow (h : Line e a) (d : Precision e p H) (len : NatE e n) (time : Subexp e.s n) :
    Line e (fun i => Stream.pow (p i).q (H i) (a i) (n i)) :=
  prod d len time (fun i _ => a i) (fun w _ _ => h.lift w)

theorem geometric (h : Line e a) (d : Precision e p H) :
    Line e (fun i => Stream.geometric (p i).q (H i) (a i)) := by
  refine sum d d.next d.limit _ ?_
  intro κ f r w k hk
  exact (h.lift w).pow (d.lift w) hk ((w.subexp d.limit).down (fun i => (k i).isLt.le))

theorem inv (h : Line e a) (d : Precision e p H) :
    Line e (fun i => Stream.inv (p i).q (H i) (a i)) := by
  have b := C d (h.atIndex (NatE.lit e 0)).inv
  exact b.mul (((lit d d.one).sub (b.mul h d) d).geometric d) d

end Line
end ECDLP.Tate.Uniform
