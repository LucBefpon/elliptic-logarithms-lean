import Review.formal.GaussRAMKernelBegin

/-!
# Uniform failed-pair handling, minimum test and projection return

The minimum test is run with the public node allowance. A clock
shortfall is ruled out by the active-state invariant of the trace.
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


theorem testAll {x : ι → Counted} (v : CountedE e x) (p : Poly e.s (fun i => (x i).1.n))
    (r : ∀ i, DLog.GramMatrix.Valid (x i).1.G) (u : ∀ i, IsUnit (x i).1.x.matrix) :
    ActionE e (fun i => enter (.test (x i).1.n (x i).1.G (x i).2 (x i).1.x)) := by
  have l := v.level
  have h := l.rank.next.next.next
  have t := p.add (Bound.lit _ 3)
  have M := l.gram.change l.step.matrix h t
  have z := NatE.lit e 0
  have a := RatE.mul (RatE.lit e 3) (M.get (fun _ => 0) (fun _ => 0) z z)
  have b := RatE.mul (RatE.lit e 4) (M.get (fun _ => 1) (fun _ => 1) z.next z.next)
  have y := lastE l.rank l.gram l.step
  have d := l.step.shorten l.gram h t r u
  have g := loopE l.rank l.gram d v.count
  apply (Build.ite _ (a.le b) ((z.pair y).pair z) ((z.pair g).pair z)).congr
  intro i
  simp only [enter]
  split <;> rfl

theorem lastAll {x : ι → Level} (v : LevelE e x) (p : Poly e.s (fun i => (x i).n))
    (r : ∀ i, DLog.GramMatrix.Valid (x i).G) (u : ∀ i, IsUnit (x i).x.matrix)
    (y : NatE e N) (z : SmallDim e.s N)
    (k : ∀ i, DLog.QuasiNodes.nodes (change (x i).G (x i).x.matrix) ≤ quota (N i)) :
    ActionE e (fun i => enter (.last (x i).n (x i).G (x i).x)) := by
  have h := v.rank.next.next.next
  have t := p.add (Bound.lit _ 3)
  have M := v.gram.change v.step.matrix h t
  have q := M.search h t (fun i => (r i).change (u i)) (y.quota z.poly) (quota_time z) k
  have b := q.eq (ZVecE.first h t) h t
  have d := doneE (fun _ => code) (fun i => ⟨(x i).n+3,(x i).x⟩) (h.pair v.step)
  have a := v.step.restart q v.gram v.rank p r u
  have s := askE (r:=fun _ => none) v.rank p v.gram a (NatE.lit e 0)
  apply (Build.ite _ b d s).congr
  intro i
  simp only [enter]
  split <;> rfl

theorem resumeAll {s : ι → Suspended} {y : ι → Reply}
    (v : Build e (fun i => savedData (s i))) (w : ReplyE e y) (p : Poly e.s (fun i => (s i).n))
    (r : ∀ i, DLog.GramMatrix.Valid (s i).G) (u : ∀ i, IsUnit (s i).x.matrix)
    (t : ∀ i, IsUnit (y i).step.matrix) :
    JobE e (fun i => resume (s i) (y i)) := by
  have a : LevelE e (fun i => ⟨(s i).n,(s i).G,(s i).x⟩) := v.fst
  have b : GaussOptionE e (fun _ => Data.n) (fun i => (s i).remaining) := v.snd
  have z := w.atRank a.rank.next.next (p.add (Bound.lit _ 2))
  have q := a.step.finishTail z a.gram a.rank p r u (fun i => atRank_unit _ _ (t i))
  apply GaussOptionE.cases b
  · intro κ f ρ g l
    apply ((answerE a.rank.next.next.next q).lift g).congr
    intro i
    simp only [resume,l]
  · intro κ f ρ g m l k
    apply (testE (a.rank.lift g) (a.gram.lift g) (q.lift g) k).congr
    intro i
    simp only [resume,l]

end KernelCode
end ECDLP.RAM
