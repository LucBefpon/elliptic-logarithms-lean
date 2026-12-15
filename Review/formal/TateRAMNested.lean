import Review.formal.TateRAMGrid

/-!
# Interpolated finite products and inversion in two variables
-/
namespace ECDLP.Tate.Uniform.GridE
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
variable {ι : Type} {e : Env ι} {p : ι → Prime} {H n : ι → ℕ}
    {a : ∀ i, Grid (p i).K}

theorem value (h : GridE e a) (d : Precision e p H) {z : ∀ i, (p i).K} (u : Elem e z) :
    Line e (fun i => Grid.value (H i) (a i) (z i)) := by
  refine Line.sum d d.next d.limit _ ?_
  intro κ f r w k hk
  have s := (w.subexp d.limit).down (fun v => (k v).isLt.le)
  exact (h.coeff w hk).mul (Line.C (d.lift w) ((CodeE.read (u.lift w)).pow hk s)) (d.lift w)

theorem recover (d : Precision e p H) (idx : NatE e n)
    (x : ∀ i, (p i).K → Stream (p i).K)
    (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ z : ∀ v, (p (r v)).K, Elem f z → Line f (fun v => x (r v) (z v))) :
    Line e (fun i => Grid.recover (p i).q (H i) (x i) (n i)) := by
  refine Line.neg (Line.scan d _ ?_) d
  intro κ f r w z hz
  let t := d.lift w
  have k := (t.q.sub (NatE.lit f 1)).sub (idx.lift w)
  have g := (CodeE.read hz).pow k (t.time.down (fun _ => (Nat.sub_le ..).trans (Nat.sub_le ..)))
  exact (Line.C t g).mul (body w _ hz) t

theorem prod (d : Precision e p H) (len : NatE e n) (time : Subexp e.s n)
    (x : ∀ i, Fin (n i) → Grid (p i).K)
    (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ j : ∀ v, Fin (n (r v)), NatE f (fun v => (j v).val) →
        GridE f (fun v => x (r v) (j v))) :
    GridE e (fun i => Grid.prod (p i).q (H i) (n i) (x i)) := by
  apply low d
  intro κ f r w j hj _
  refine recover (d.lift w) hj _ ?_
  intro μ m u z s hs
  have h := w.trans z
  refine Line.prod (d.lift h) (len.lift h) (h.subexp time) _ ?_
  intro τ g l t k hk
  exact (body (h.trans t) k hk).value (d.lift (h.trans t)) (hs.lift t)

theorem pow (h : GridE e a) (d : Precision e p H) (len : NatE e n) (time : Subexp e.s n) :
    GridE e (fun i => Grid.pow (p i).q (H i) (a i) (n i)) :=
  prod d len time (fun i _ => a i) (fun w _ _ => h.lift w)

theorem geometric (h : GridE e a) (d : Precision e p H) :
    GridE e (fun i => Grid.geometric (p i).q (H i) (a i)) := by
  refine sum d d.next d.limit _ ?_
  intro κ f r w k hk
  exact (h.lift w).pow (d.lift w) hk ((w.subexp d.limit).down (fun i => (k i).isLt.le))

theorem inv (h : GridE e a) (d : Precision e p H) :
    GridE e (fun i => Grid.inv (p i).q (H i) (a i)) := by
  have b := C d ((h.atIndex (NatE.lit e 0)).inv d)
  exact b.mul (((lit d d.one).sub (b.mul h d) d).geometric d) d

end ECDLP.Tate.Uniform.GridE
