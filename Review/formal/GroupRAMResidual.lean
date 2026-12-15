import Review.formal.GroupRAMMixed

/-!
Uniform residual order and membership computation. Correctness conditions
on the oracle are unnecessary to establish the resource bound.
-/
namespace ECDLP.RAM
set_option autoImplicit false
open Gauss.Growth GroupReduction GroupReduction.Signed Parameters

variable {ι : Type} {e : Env ι} {r : ι → Problem} {n D : ι → ℕ}
    {P Q : ∀ j, (r j).W.Point}

abbrev InstancePoint (e : Env ι) (r : ι → Problem) (P : ∀ i, (r i).W.Point) :=
  PointE e (F:=fun j => (r j).F) (W:=fun j => (r j).W) P

abbrev Problem.bound (i : Problem) := Signed.threshold i.bits (horizon i.bits)

namespace Over
variable (w : Over Problem.env e r)
include w

theorem horizonCode : NatE e (fun i => horizon (r i).bits) :=
  (NatE.lit _ 2).mul w.size.digitCount

theorem horizonSize : SmallDim e.s (fun i => horizon (r i).bits) := w.digits.scale 2

theorem boundCode : NatE e (fun i => (r i).bound) :=
  thresholdE w.size w.horizonCode w.horizonSize

theorem boundTime : Subexp e.s (fun i => (r i).bound) := thresholdTime w.length w.horizonSize

theorem seedCode : NatE e (fun i => 2^width (r i).bits+1) :=
  ((NatE.lit _ 2).pow w.size.digitWidth
    ((w.length.add (Bound.lit _ 1)).down fun _ => width_le (Nat.succ_pos _))).add
    (NatE.lit _ 1)

end Over

namespace BoxPlan
variable {B : Boxes} (plan : BoxPlan B) (w : Over Problem.env e r)
include plan w

theorem orderPlan (p : InstancePoint e r P) (a : NatE e n) (b : NatE e D)
    (rad : ∀ i, RadixData (r i).bits (r i).F.p (n i) (D i)) :
    QueryE e (fun i => (B (r i)).queries.orderQuery (n i) (D i) (P i)) := by
  constructor
  intro κ d u g t ht
  exact plan.orderQuery (w.trans g) (p.over g) (a.lift g) (b.lift g) ht (fun j => rad (u j))

theorem log (p : InstancePoint e r P) (q : InstancePoint e r Q)
    (a : NatE e n) (b : NatE e D) (rad : ∀ i, RadixData (r i).bits (r i).F.p (n i) (D i)) :
    QueryE e (fun i => (B (r i)).queries.logQuery (n i) (D i) (P i) (Q i)) := by
  constructor
  intro κ d u g t ht
  exact plan.logQuery (w.trans g) (p.over g) (q.over g) (a.lift g) (b.lift g) ht
    (fun j => rad (u j))

theorem finish (p : InstancePoint e r P) (q : InstancePoint e r Q)
    (a : NatE e n) (b : NatE e D) (rad : ∀ i, RadixData (r i).bits (r i).F.p (n i) (D i)) :
    AnswerE e (fun i => Guarded.finish (r i).bits (n i) (D i) (B (r i)).queries (P i) (Q i)) := by
  have o := (plan.orderPlan w p a b rad).read w.size w.length a
  have g := (plan.log w p q a b rad).capped w.size w.length a
  have checked := w.bank.check w.curve p q o g
  have mixed := w.bank.mixedSearch w.curve p q w.horizonCode w.horizonSize a o b
    (fun i => (rad i).positive)
  have v := OptionE.ite (fun i => Q i=0) q.isZero (OptionE.present (NatE.lit e 0))
    (mixed.prefer checked)
  refine (AnswerE.make o v).change ?_
  intro i
  dsimp only [Guarded.finish]
  cases mixedSearch (horizon (r i).bits) (n i)
    (readOrder (r i).bits (n i) ((B (r i)).queries.orderQuery (n i) (D i) (P i)))
    (D i) (P i) (Q i) <;> rfl

theorem residual (p : InstancePoint e r P) (q : InstancePoint e r Q)
    (a : NatE e n) (pos : ∀ i, 0<n i) (size : ∀ i, n i ≤ 2^(r i).bits)
    (away : ∀ i, ¬ (r i).F.p ∣ n i) (rough : ∀ i, Rough (r i).bound (n i)) :
    AnswerE e (fun i => Guarded.residual (r i).bits (B (r i)).queries (n i) (P i) (Q i)) := by
  let z := fun i => Signed.choose (r i).bits (horizon (r i).bits) (2^width (r i).bits+1) (n i)
  let D := fun i => (z i).getD 0
  have select : OptionE e z :=
    chooseE w.size w.length w.horizonCode w.horizonSize w.seedCode a
  have valid (i : ι) : z i=some (D i) ∧ RadixData (r i).bits (r i).F.p (n i) (D i) := by
    obtain ⟨j,u,v,_⟩ := choose_data (Nat.succ_pos _) (pos i) (size i) (away i) (rough i)
    have eq : D i=j := congrArg (fun t => t.getD 0) u
    exact eq.symm ▸ ⟨u,v⟩
  have main := plan.finish w p q a select.get (fun i => (valid i).2)
  have zero := AnswerE.make (NatE.lit e 1) (OptionE.ite (fun i => Q i=0) q.isZero
    (OptionE.present (NatE.lit _ 0)) (OptionE.absent _))
  refine (AnswerE.ite (fun i => P i=0) p.isZero zero main).change ?_
  intro i
  rw [Guarded.residual,show Signed.choose (r i).bits (horizon (r i).bits)
    (2^width (r i).bits+1) (n i)=some (D i) from (valid i).1]

end BoxPlan
end ECDLP.RAM

