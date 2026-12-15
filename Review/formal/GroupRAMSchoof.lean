import Review.formal.GroupRAMRelation
import Review.formal.GroupRAMController
import Review.formal.TateRAMCRT

/-!
Uniform implementation of the dense annihilator by streamed signed CRT.
All auxiliary rings have polynomial dimension. Only the input field,
the long Weierstrass equation and the ordinary size parameter are used.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction WeierstrassCurve

namespace Tower
variable {ι : Type} {e : Env ι} {F : ι → Extension} {W : ∀ i, Affine (F i).K}
  {l q b : ι → ℕ}

theorem scan_le (f : ℕ → Bool) (n : ℕ) : Trace.scan f n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Trace.scan]
    split <;> omega

theorem residue (B : BankE e F) (w : CurveE e (F:=F) W) (h : NatE e l)
    (p : Poly e.s l) (a : NatE e q) :
    NatE e (fun i => Trace.scan (Trace.Dense.trial (W i) (q i) (l i)) (l i)) := by
  refine NatE.boundedFold h p.time
    (fun i j => Trace.scan (Trace.Dense.trial (W i) (q i) (l i)) j)
    (NatE.lit _ 0) h.width (fun _ _ lt => (scan_le ..).trans lt.le) ?_
  intro κ d r v k hk _ old
  have t := trial (B.lift v) (w.over v) (h.lift v) (v.poly p) (a.lift v) hk
  exact (NatE.ite _ t.asTest hk old).congr fun j => (Trace.scan.eq_2 ..).symm

theorem spanPoly (p : Poly e.s b) : Poly e.s (fun i => SignedCRT.span 2 (b i+b i)) :=
  let t := (((Bound.lit _ 2).add (p.add p)).add (Bound.lit _ 4)).pow 2
  ((Bound.lit _ 2).mul ((Bound.lit _ 8).mul t)).add (Bound.lit _ 1)

theorem scaled (B : BankE e F) (w : CurveE e (F:=F) W) (h : NatE e b)
    (p : Poly e.s b) : IntE e (fun i =>
      Trace.scaled (b i) (F i).p (Trace.Dense.trial (W i) (F i).q)) := by
  have m : IntE e (fun i => (2:ℤ)^(b i+b i)+1) :=
    (IntE.natCast (((NatE.lit _ 2).pow (h.add h) (p.add p)).add (NatE.lit _ 1))).congr
      fun _ => by push_cast; rfl
  unfold Trace.scaled
  refine Tate.Uniform.fromPrimes m (fun _ => by positivity) (NatE.lit _ 2)
    (h.add h) (spanPoly p).time ?_
  intro κ d r v j hj ok
  have u := (v.poly (spanPoly p)).down (g:=j) fun i => (ok i).2.1.le
  have t := residue (B.lift v) (w.over v) hj u ((B.lift v).q)
  have a := (B.lift v).p
  exact IntE.ite _ (hj.eq a) (IntE.lit _ 0) ((IntE.natCast a).mul (IntE.natCast t))

theorem schoof (B : BankE e F) (w : CurveE e (F:=F) W) (h : NatE e b)
    (p : Poly e.s b) : NatE e (fun i =>
      Trace.Dense.schoof (W i) (F i).p (F i).q (b i)) :=
  (scaled B w h p).toNat.div B.p

end Tower

theorem Problem.annihilator :
    NatE Problem.env (fun i => Trace.Dense.schoof i.W i.F.p i.F.q i.bits) :=
  Tower.schoof Problem.bank Problem.curve Problem.size Problem.scale.input

theorem BoxPlan.solve {B : Boxes} (plan : BoxPlan B) :
    AnswerE Problem.env (fun i => RadixBox.solve i.F.p i.F.q PolynomialField.decode
      (B i) i.P i.Q) :=
  plan.withAnnihilator Problem.annihilator

end ECDLP.RAM
