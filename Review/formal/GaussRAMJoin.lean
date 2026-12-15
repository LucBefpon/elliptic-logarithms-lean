import Review.formal.GaussRAMStep

/-!
# Insertion, projected continuation and rank-safe return records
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


def replyData (r : Reply) := Data.pair (.n r.rank) (stepData r.step)
abbrev ReplyE (e : Env ι) (r : ι → Reply) := Build e (fun i => replyData (r i))

theorem atRank_data (r : Reply) (m : ℕ) :
    stepData (r.atRank m) =
      if r.rank=m then stepData r.step else stepData (save (1 : ZMat m) false) := by
  rcases r with ⟨n,x⟩
  by_cases q : n=m
  · subst m
    simp [atRank_mk]
  · simp [Reply.atRank,q]

theorem atRank_unit (r : Reply) (m : ℕ) (p : IsUnit r.step.matrix) :
    IsUnit (r.atRank m).matrix := by
  rcases r with ⟨n,x⟩
  by_cases q : n=m
  · subst m
    rw [atRank_mk]
    exact p
  · simp [Reply.atRank,q,save_matrix]

theorem ReplyE.atRank {x : ι → Reply} (v : ReplyE e x) (h : NatE e n) (p : Poly e.s n) :
    StepE e (fun i => (x i).atRank (n i)) := by
  have q : NatE e (fun i => (x i).rank) := v.fst
  have t : StepE e (fun i => (x i).step) := v.snd
  have y := StepE.save (ZMatE.one h p) (BoolE.lit e false)
  exact (Build.ite _ (q.eq h) t y).congr (fun i => (atRank_data _ _).symm)

variable {G : ∀ i, QMat (n i+3)} {x : ∀ i, Step (n i+3)}

theorem StepE.child (v : StepE e x) (y : QMatE e G)
    (h : NatE e n) (p : Poly e.s n) :
    QMatE e (fun i => KernelStack.child (G i) (x i)) := by
  have a := p.add (Bound.lit _ 3)
  exact (y.change v.matrix h.next.next.next a).project h.next.next (p.add (Bound.lit _ 2))

theorem StepE.finishTail {r : ∀ i, Step (n i+2)}
    (v : StepE e x) (w : StepE e r) (y : QMatE e G) (h : NatE e n) (p : Poly e.s n)
    (valid : ∀ i, DLog.GramMatrix.Valid (G i)) (u : ∀ i, IsUnit (x i).matrix)
    (t : ∀ i, IsUnit (r i).matrix) :
    StepE e (fun i => KernelStack.finishTail (G i) (x i) (r i)) := by
  have a := p.add (Bound.lit _ 3)
  have b := h.next.next.next
  have z := w.matrix.onTail h.next.next (p.add (Bound.lit _ 2))
  have m := v.matrix.mul z b b b a a a
  have q := (y.change m b a).sizeReduce b a (fun i => (valid i).change
    ((u i).mul (onTail_unit (t i))))
  apply Build.congr (StepE.save (m.mul q b b b a a a) (v.finished.and w.finished))
  intro i
  simp only [KernelStack.finishTail,tabulate_eq]

theorem StepE.restart {z : ∀ i, Fin (n i+3) → ℤ}
    (v : StepE e x) (w : ZVecE e z) (y : QMatE e G) (h : NatE e n) (p : Poly e.s n)
    (valid : ∀ i, DLog.GramMatrix.Valid (G i)) (u : ∀ i, IsUnit (x i).matrix) :
    StepE e (fun i => KernelStack.restart (G i) (x i) (z i)) := by
  have a := p.add (Bound.lit _ 3)
  have b := h.next.next.next
  have m := v.matrix.mul (w.extend b a) b b b a a a
  have q := (y.change m b a).lll b a (fun i => (valid i).change
    ((u i).mul (DLog.PrimitiveColumn.extend_unit _)))
  apply Build.congr (StepE.save (m.mul q b b b a a a) v.finished)
  intro i
  simp only [KernelStack.restart,tabulate_eq]

end ECDLP.RAM
