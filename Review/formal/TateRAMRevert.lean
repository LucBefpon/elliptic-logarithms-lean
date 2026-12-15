import Review.formal.TateRAMNested

/-!
# First-order uniformity of the finite implicit solve

The univariate geometric sums and the two moment calls are composed in
constant nesting depth. The varying indices are scalar RAM registers.
-/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
variable {ι : Type} {e : Env ι} {p : ι → Prime} {H n : ι → ℕ}
    {a : ∀ i, Stream (p i).K} {b : ∀ i, Code (p i).K}

theorem CodeE.geometric (h : CodeE e b) (d : Precision e p H) :
    CodeE e (fun i => Grid.geometricAt (H i) (b i)) := by
  refine CodeE.sum d.toPrimeE d.next d.limit _ ?_
  intro κ f r w k hk
  exact (h.lift w).pow hk ((w.subexp d.limit).down (fun i => (k i).isLt.le))

theorem Line.shift (h : Line e a) : Line e (fun i j => a i (j+1)) := by
  constructor
  intro κ f r w j hj
  exact h.coeff w (hj.add (NatE.lit f 1))

theorem Line.reciprocal (h : Line e a) (d : Precision e p H) (v : CodeE e b)
    {z : ∀ i, (p i).K} (u : Elem e z) :
    CodeE e (fun i => Grid.reciprocalAt (H i) (a i) (b i) (z i)) :=
  v.mul (((CodeE.read d.one).sub (v.mul (h.shift.value d u))).geometric d)

theorem Line.moment (h : Line e a) (d : Precision e p H) (v : CodeE e b)
    (g : ∀ i, (p i).K → Code (p i).K)
    (body : ∀ {κ : Type} {f : Env κ} {r : κ → ι}, Over e f r →
      ∀ z : ∀ j, (p (r j)).K, Elem f z → CodeE f (fun j => g (r j) (z j))) :
    CodeE e (fun i => Grid.moment (p i).q (H i) (a i) (b i) (g i)) := by
  refine CodeE.sum d.toPrimeE d.next d.limit _ ?_
  intro κ f r w k hk
  have bound := (w.subexp d.limit).down (fun i => (k i).isLt.le)
  have l := (h.coeff w (NatE.lit f 0)).neg.pow hk bound
  refine l.mul (CodeE.extract (d.lift w).toPrimeE hk _ ?_)
  intro μ m u p' z hz
  have t := w.trans p'
  have r := (h.lift t).reciprocal (d.lift t) (v.lift t) hz
  exact (body t z hz).mul (r.pow (hk.lift p') (p'.subexp bound))

theorem Line.sampled (h : Line e a) (d : Precision e p H) (v : CodeE e b) :
    CodeE e (fun i => Grid.sampled (p i).q (H i) (a i) (b i)) := by
  have l := h.moment d v (fun _ x => Code.read x) (fun _ _ t => CodeE.read t)
  have r := h.moment d v (fun _ _ => Code.read 1) (fun w _ _ => CodeE.read (d.one.lift w))
  exact l.mul (((CodeE.read d.one).sub r).geometric d)

namespace GridE
variable {X : ∀ i, Grid (p i).K}

theorem valueStream (h : GridE e X) (d : Precision e p H)
    {z : ∀ i, (p i).K} (u : Elem e z) :
    Line e (fun i k => Stream.value (H i) (X i k) (z i)) := by
  constructor
  intro κ f r w j hj
  exact (h.coeff w hj).value (d.lift w) (u.lift w)

theorem revert (h : GridE e X) (v : Line e a) (d : Precision e p H) :
    Line e (fun i => Grid.revert (p i).q (H i) (X i) (a i)) := by
  apply Line.low d
  intro κ f r w j hj _
  refine CodeE.extract (d.lift w).toPrimeE hj _ ?_
  intro μ m u s z hz
  have t := w.trans s
  exact ((h.lift t).valueStream (d.lift t) hz).sampled (d.lift t) ((v.lift t).value (d.lift t) hz)

theorem argument (h : GridE e X) (d : Precision e p H) :
    Line e (fun i => Grid.argument (p i).q (H i) (X i)) :=
  h.revert ((h.atIndex (NatE.lit e 1)).inv d) d

end GridE
end ECDLP.Tate.Uniform
