import Review.formal.GaussRAMKernelSize

/-!
# First three Kannan cases and the loop handler
-/
namespace ECDLP.RAM
open ECDLP.Gauss.Growth
open Matrix
open scoped Matrix
variable {ι κ : Type} {e : Env ι} {f : Env κ} {ρ : κ → ι}
variable {α β : Type} {c : α → Data} {d : β → Data} {n m l r : ι → ℕ}
variable {x y : ∀ i, Fin (n i) → α} {M T : ∀ i, Matrix (Fin (n i)) (Fin (m i)) α}

open ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.RationalGeometry (QMat QV)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
variable {G : ∀ i, QMat (n i)} {s : Scale ι}
variable {b h N a u : ι → ℕ}

local macro "psize" : tactic =>
  `(tactic| (repeat' with_reducible first
    | assumption
    | exact Bound.lit _ _
    | apply Bound.add
    | apply Bound.mul
    | apply Bound.max
    | apply Bound.pow
    | apply Bound.log))

open DLog.Kannan (Step save save_matrix onTail project reduce onTail_unit)
open DLog.FastMatrix (tabulate tabulate_eq)
open DLog.GramShortest (first search)
open DLog.ReductionSpec (shorten)
open DLog.GramMatrix (onPrefix onPrefix_eq)
open ECDLP.Gauss.Stack
open ECDLP.Gauss.Quotient.Recursion.KernelStack
variable {B D : ι → ℕ}

namespace KernelCode


abbrev Positive (n : ℕ) := {G : QMat n // DLog.GramMatrix.Valid G}

theorem beginThree {G : ∀ i, QMat (n i+3)}
    (v : QMatE e G) (h : NatE e n) (p : Poly e.s n) (q : ∀ i, DLog.GramMatrix.Valid (G i)) :
    ActionE e (fun i => enter (.begin (n i+3) (G i))) := by
  have b := h.next.next.next
  have m := v.lll b (p.add (Bound.lit _ 3)) q
  have k := ((NatE.lit e 4).mul b).add (NatE.lit e 4)
  have y := loopE h v (StepE.save m (BoolE.lit e true)) k
  exact ((NatE.lit e 0).pair y).pair (NatE.lit e 0)

theorem beginTwo {G : ∀ i, QMat (n i+2)}
    (v : QMatE e G) (h : NatE e n) (p : Poly e.s n) (q : ∀ i, DLog.GramMatrix.Valid (G i)) :
    ActionE e (fun i => enter (.begin (n i+2) (G i))) := by
  apply Build.rankCases (A:=fun n => Positive (n+2)) (fun i => ⟨G i,q i⟩)
    (fun _ s => matrixData encQ s.val) (fun m s => code.action (enter (.begin (m+2) s.val))) v h p
  · intro κ f x w
    have m := QMatE.gauss (G:=fun j => (x j).val) w (fun i => (x i).property)
    have y := StepE.save m (BoolE.lit f true)
    exact ((NatE.lit f 1).pair ((NatE.lit f 2).pair y)).pair (NatE.lit f 0)
  · intro κ f m x w j t
    exact beginThree (G:=fun i => (x i).val) w j t (fun i => (x i).property)

theorem beginOne {G : ∀ i, QMat (n i+1)}
    (v : QMatE e G) (h : NatE e n) (p : Poly e.s n) (q : ∀ i, DLog.GramMatrix.Valid (G i)) :
    ActionE e (fun i => enter (.begin (n i+1) (G i))) := by
  apply Build.rankCases (A:=fun n => Positive (n+1)) (fun i => ⟨G i,q i⟩)
    (fun _ s => matrixData encQ s.val) (fun m s => code.action (enter (.begin (m+1) s.val))) v h p
  · intro κ f x _
    have m := ZMatE.one (NatE.lit f 1) (Bound.lit _ 1)
    have y := StepE.save m (BoolE.lit f true)
    exact ((NatE.lit f 1).pair ((NatE.lit f 1).pair y)).pair (NatE.lit f 0)
  · intro κ f m x w j t
    exact beginTwo (G:=fun i => (x i).val) w j t (fun i => (x i).property)

theorem beginAll (v : QMatE e G) (h : NatE e n) (p : Poly e.s n)
    (q : ∀ i, DLog.GramMatrix.Valid (G i)) : ActionE e (fun i => enter (.begin (n i) (G i))) := by
  apply Build.rankCases (A:=Positive) (fun i => ⟨G i,q i⟩)
    (fun _ s => matrixData encQ s.val) (fun m s => code.action (enter (.begin m s.val))) v h p
  · intro κ f x _
    have m := ZMatE.one (NatE.lit f 0) (Bound.lit _ 0)
    have y := StepE.save m (BoolE.lit f true)
    exact ((NatE.lit f 1).pair ((NatE.lit f 0).pair y)).pair (NatE.lit f 0)
  · intro κ f m x w j t
    exact beginOne (G:=fun i => (x i).val) w j t (fun i => (x i).property)

theorem loop_eq {n : ℕ} (G : QMat (n+3)) (x : Step (n+3)) (k : ℕ) :
    code.action (enter (.loop n G k x)) =
      if k=0 then code.action (.jump (.last n G {x with finished:=false}))
      else code.action (ask G x (some (k-1))) := by
  cases k <;> rfl

theorem loopAll {x : ι → Counted} (v : CountedE e x) (p : Poly e.s (fun i => (x i).1.n)) :
    ActionE e (fun i => enter (.loop (x i).1.n (x i).1.G (x i).2 (x i).1.x)) := by
  have l := v.level
  have y := lastE l.rank l.gram l.step.reset
  have z := ((NatE.lit e 0).pair y).pair (NatE.lit e 0)
  have k := v.count.sub (NatE.lit e 1)
  have a := askE (r:=fun i => some ((x i).2-1)) l.rank p l.gram l.step (k.pair (NatE.lit e 0))
  exact (Build.ite _ (v.count.eq (NatE.lit e 0)) z a).congr (fun _ => (loop_eq _ _ _).symm)

end KernelCode
end ECDLP.RAM
