import Review.formal.TateLaurentGrowth
import Review.formal.TateRAMContext
import Review.formal.TateRAMTargetField
import Review.formal.RAMPowers

/-!
# Generation of jet orders and auxiliary sample ranges

The bit lengths of the exponents are not a substitute for bounding the
exponents in a full-power operation. All intermediate powers below use
polynomial exponents. The output scan bound is proved separately.
-/
namespace ECDLP.Tate.Uniform
set_option autoImplicit false
open ECDLP.RAM ECDLP.Gauss.Growth ECDLP.Tate.Schedule ECDLP.Tate.Schedule.Exec
open ECDLP.Laurent ECDLP.FourierBox ECDLP.Tate.Schedule.LaurentReader ECDLP.Clear
variable {ι κ : Type} {e : Env ι} {f : Env κ} {r : κ → ι}
    {I : ι → Type} [∀ i, Fintype (I i)] {a : ∀ i, Axes (I i)}
    {P : ∀ i, Plan (I i)} {m b : ι → ℕ}

theorem rateE (h : NatE e m) (v : NatE e b) :
    NatE e (fun i => Measure.rate (b i) (m i)) := by
  let n := NatE.lit e
  exact (n 4).add (((n 4).mul v).add (((n 2).mul
    (((n 2).mul ((n 8).mul (v.add (n 1)))).add (n 1))).mul h))

theorem outerE (h : NatE e m) :
    NatE e (fun i => Inversion.outerBound (m i)) := by
  have i := (h.mul h).add (h.mul (h.add (h.mul (h.add h))))
  exact i.add (h.mul i)

theorem allowanceE (a : NatE e m) (h : NatE e b) :
    NatE e (fun i => Laurent.allowance (m i) (b i)) := by
  let n := NatE.lit e
  have k := (n 2).add (a.add (a.mul a))
  have c := ((h.add (n 4)).pow_lit 11).add (n 1)
  exact (((h.mul ((n 6).mul h)).add
    ((k.mul (c.mul h)).add (c.add (k.mul (((n 2).mul c).mul h))))).add h).add (n 1)

structure LimitsE (e : Env ι) {I : ι → Type} [∀ i, Fintype (I i)]
    (P : ∀ i, Plan (I i)) : Prop where
  precision : NatE e (fun i => (P i).H)
  exponent : NatE e (fun i => (P i).power)
  bits : NatE e (fun i => (P i).bits)
  cut : NatE e (fun i => (P i).cut)
  time : Subexp e.s (fun i => (P i).scans)

namespace LimitsE

theorem lift (h : LimitsE e P) (w : Over e f r) :
    LimitsE f (fun j => P (r j)) :=
  ⟨h.precision.over w,h.exponent.over w,h.bits.over w,h.cut.over w,w.subexp h.time⟩

theorem room {I : Type} [Fintype I] (p : Plan I) :
    p.H ≤ p.scans ∧ p.power ≤ p.scans ∧ p.bits ≤ p.scans := by
  have t := Nat.le_mul_of_pos_right (p.cut+p.bits+4) (by omega : 0<p.cut+p.bits+4)
  have s : p.cut+p.bits+4 ≤ p.scans := by
    unfold Plan.scans SignedCRT.span SignedCRT.bound
    rw [sq]
    omega
  have m : p.power ≤ p.H := by
    have u : p.power ≤ p.B := Nat.pow_le_pow_right (by decide)
      (by unfold Model.height; omega : Model.bill I p.k p.l p.d ≤ Model.height I p.k p.l p.d)
    exact u.trans ((Nat.le_mul_of_pos_left _ (by unfold Measure.rate; omega)).trans (Nat.le_succ _))
  unfold Plan.cut Plan.raw at s
  omega

theorem height (h : LimitsE e P) : Subexp e.s (fun i => (P i).H) :=
  h.time.down (fun i => (room (P i)).1)

theorem power (h : LimitsE e P) : Subexp e.s (fun i => (P i).power) :=
  h.time.down (fun i => (room (P i)).2.1)

theorem width (h : LimitsE e P) : Subexp e.s (fun i => (P i).bits) :=
  h.time.down (fun i => (room (P i)).2.2)

theorem generate (axis : AxisE e a)
    (k : NatE e (fun i => (P i).k)) (pk : Poly e.s (fun i => (P i).k))
    (l : NatE e (fun i => (P i).l)) (pl : Poly e.s (fun i => (P i).l))
    (d : NatE e (fun i => (P i).d)) (pd : Poly e.s (fun i => (P i).d))
    (c : NatE e (fun i => (P i).c)) (n : NatE e (fun i => (P i).n))
    (extra : ∀ i, (P i).extra (P i).H = Laurent.allowance (Fintype.card (I i)) (P i).H)
    (time : Subexp e.s (fun i => (P i).scans)) : LimitsE e P := by
  let z := NatE.lit e
  let v := Bound.lit e.s.poly
  have card (i : ι) : (a i).size = Fintype.card (I i) :=
    (Fintype.card_fin _).symm.trans (Fintype.card_congr (a i).enum)
  have m : NatE e (fun i => Fintype.card (I i)) := axis.len.congr card
  have pm : Poly e.s (fun i => Fintype.card (I i)) :=
    axis.dim.poly.down (fun i => (card i).symm.le)
  let bill := (((((z 8).add ((z 9).mul ((m.add (z 2)).add k))).add
    ((z 9).mul l)).add (z 3)).add ((z 3).mul d)).add ((z 2).mul d)
  let pbill := (((((v 8).add ((v 9).mul ((pm.add (v 2)).add pk))).add
    ((v 9).mul pl)).add (v 3)).add ((v 3).mul pd)).add ((v 2).mul pd)
  have power : NatE e (fun i => (P i).power) := (z 2).pow bill pbill
  have mass : NatE e (fun i => (P i).B) :=
    (z 2).pow ((((z 20).mul m).add (z 55)).add ((z 2).mul bill))
      ((((v 20).mul pm).add (v 55)).add ((v 2).mul pbill))
  have H : NatE e (fun i => (P i).H) := ((rateE m (z 2)).mul mass).add (z 1)
  have b : NatE e (fun i => (P i).bits) := c.add ((rateE m n).mul mass)
  have raw : NatE e (fun i => (P i).raw) :=
    (((((z 16).add ((z 8).mul ((z 2).pow m pm))).add H).add
      ((H.add (z 4)).mul H)).add (H.mul (H.mul H))).add (outerE H)
  have sc := (z 2).pow (((z 20).mul m).add (z 54)) (((v 20).mul pm).add (v 54))
  have branch := ((m.mul H).add (power.mul (sc.mul H))).add H
  have x : NatE e (fun i => (P i).extra (P i).H) :=
    (allowanceE m H).congr (fun i => (extra i).symm)
  exact ⟨H,power,b,((((raw.add b).add branch).add x).add (z 4)),time⟩

end LimitsE
end ECDLP.Tate.Uniform
