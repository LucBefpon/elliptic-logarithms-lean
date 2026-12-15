import Review.formal.TateRAMCode

/-!
# Uniform first-order access to a jet stream

A line allows a requested coefficient in any larger call frame. The
degree cutoff is performed before entering a convolution. In particular
a large out-of-range index cannot cause a long unbudgeted loop.
-/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {p : ι → Prime} {H n : ι → ℕ}

structure Precision (e : Env ι) (p : ι → Prime) (H : ι → ℕ) : Prop extends PrimeE e p where
  len : NatE e H
  size : Subexp e.s H

namespace Precision
variable (d : Precision e p H)
include d

theorem lift (w : Over e f r) :
    Precision f (fun j => p (r j)) (fun j => H (r j)) :=
  ⟨d.toPrimeE.lift w,d.len.lift w,w.subexp d.size⟩

theorem next : NatE e (fun i => H i+1) := d.len.add (NatE.lit e 1)
theorem limit : Subexp e.s (fun i => H i+1) := d.size.add (Bound.lit _ 1)
end Precision

structure Line (e : Env ι) {p : ι → Prime} (a : ∀ i, Stream (p i).K) : Prop where
  coeff : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
    ∀ {j : κ → ℕ}, NatE f j → CodeE f (fun v => a (r v) (j v))

namespace Line
variable {a b : ∀ i, Stream (p i).K}

theorem lift (h : Line e a) (w : Over e f r) : Line f (fun j => a (r j)) :=
  ⟨by intro μ m u z j hj; exact h.coeff (w.trans z) hj⟩

theorem atIndex (h : Line e a) (idx : NatE e n) : CodeE e (fun i => a i (n i)) :=
  h.coeff (Over.refl _) idx

theorem congr (h : Line e a) (m : ∀ i, a i=b i) : Line e b := funext m ▸ h

theorem ite (c : ι → Prop) [DecidablePred c] (t : BoolE e (fun i => decide (c i)))
    (h : Line e a) (g : Line e b) : Line e (fun i => if c i then a i else b i) := by
  constructor
  intro κ f r w j hj
  refine CodeE.congr (CodeE.ite (fun v => c (r v)) (t.lift w) (h.coeff w hj) (g.coeff w hj)) ?_
  intro v
  split <;> rfl

theorem low (d : Precision e p H) (a : ∀ i, Stream (p i).K)
    (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ {j : κ → ℕ}, NatE f j → (∀ v, j v ≤ H (r v)) →
      CodeE f (fun v => a (r v) (j v))) :
    Line e (fun i => Stream.low (H i) (a i)) := by
  constructor
  intro κ f r w j hj
  let c := fun v => j v ≤ H (r v)
  let t := d.lift w
  apply CodeE.branch t.toPrimeE c (hj.le t.len)
  · let k := Over.restrict f c
    exact (body (w.trans k) (hj.lift k) (fun v => v.property)).congr
      (fun v => by simp only [Stream.low,ite_eq_left (show j v.val ≤ H (r v.val) from v.property)])
  let k := Over.restrict f (fun v => ¬ c v)
  exact (CodeE.read (t.zero.lift k)).congr
    (fun v => by simp only [Stream.low,ite_eq_right (show ¬j v.val ≤ H (r v.val) from v.property)])

theorem C (d : Precision e p H) {x : ∀ i, Code (p i).K} (h : CodeE e x) :
    Line e (fun i => Stream.C (H i) (x i)) := by
  apply low d
  intro κ f r w j hj _
  exact CodeE.ite (fun i => j i=0) (hj.eq (NatE.lit f 0)) (h.lift w) (CodeE.read (d.zero.lift w))

theorem lit (d : Precision e p H) {x : ∀ i, (p i).K} (h : Elem e x) :
    Line e (fun i => Stream.lit (H i) (x i)) := C d (CodeE.read h)

theorem X (d : Precision e p H) :
    Line e (fun i => Stream.X (K:=(p i).K) (H i)) := by
  apply low d
  intro κ f r w j hj _
  exact CodeE.ite (fun i => 1=j i) ((NatE.lit f 1).eq hj)
    (CodeE.read (d.one.lift w)) (CodeE.read (d.zero.lift w))

theorem tail (h : Line e a) (d : Precision e p H) :
    Line e (fun i => Stream.tail (H i) (a i)) := by
  apply low d
  intro κ f r w j hj _
  exact h.coeff w (hj.add (NatE.lit f 1))

theorem neg (h : Line e a) (d : Precision e p H) :
    Line e (fun i => Stream.neg (H i) (a i)) := by
  apply low d
  intro κ f r w j hj _
  exact (h.coeff w hj).neg

theorem add (h : Line e a) (g : Line e b) (d : Precision e p H) :
    Line e (fun i => Stream.add (H i) (a i) (b i)) := by
  apply low d
  intro κ f r w j hj _
  exact (h.coeff w hj).add (g.coeff w hj)

theorem sub (h : Line e a) (g : Line e b) (d : Precision e p H) :
    Line e (fun i => Stream.sub (H i) (a i) (b i)) := by
  apply low d
  intro κ f r w j hj _
  exact (h.coeff w hj).sub (g.coeff w hj)

theorem mul (h : Line e a) (g : Line e b) (d : Precision e p H) :
    Line e (fun i => Stream.mul (H i) (a i) (b i)) := by
  apply low d
  intro κ f r w j hj lt
  refine CodeE.sum (d.lift w).toPrimeE (hj.add (NatE.lit _ 1))
    ((d.lift w).limit.down (fun i => Nat.succ_le_succ (lt i))) _ ?_
  intro μ m u z k hk
  have ix : NatE m (fun t => j (u t)) := hj.lift z
  exact (h.coeff (w.trans z) hk).mul (g.coeff (w.trans z) (ix.sub hk))

theorem sum (d : Precision e p H) (len : NatE e n) (time : Subexp e.s n)
    (x : ∀ i, Fin (n i) → Stream (p i).K)
    (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ j : ∀ v, Fin (n (r v)), NatE f (fun v => (j v).val) →
        Line f (fun v => x (r v) (j v))) :
    Line e (fun i => Stream.sum (H i) (n i) (x i)) := by
  apply low d
  intro κ f r w j hj _
  refine CodeE.sum (d.lift w).toPrimeE (len.lift w) (w.subexp time) _ ?_
  intro μ m u z k hk
  exact (body (w.trans z) k hk).atIndex (hj.lift z)

theorem scan (d : Precision e p H) (x : ∀ i, (p i).Kˣ → Stream (p i).K)
    (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ z : ∀ v, (p (r v)).Kˣ, Elem f (fun v => (z v).val) →
        Line f (fun v => x (r v) (z v))) :
    Line e (fun i => Stream.scan (H i) (x i)) := by
  apply low d
  intro κ f r w j hj _
  refine CodeE.scan (d.lift w).toPrimeE _ ?_
  intro μ m u z k hk
  exact (body (w.trans z) k hk).atIndex (hj.lift z)

end Line
end ECDLP.Tate.Uniform
