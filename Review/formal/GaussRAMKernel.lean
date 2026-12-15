import Review.formal.GaussRAMKernelReturn

/-!
# Uniform recursive Kannan reduction under the field-size schedule

The size certificates for the clearing factor and Gram bounds are
used only in the proof. The program reads the dimension and matrix,
constructs all recursive arguments and computes its clock from the rank.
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


theorem dispatch (h : NatE e N) (p : SmallDim e.s N) (B D k : ι → ℕ) :
    Implements e requestData (fun i x => active (N i) (B i) (D i) (k i) (request x))
      (fun _ x => code.action (enter (request x))) := by
  unfold requestData
  apply Implements.sum
  · intro κ f ρ t x r v
    change ∀ i, Call (x i).2 (N (ρ i)) (B (ρ i)) (D (ρ i)) at r
    exact beginAll (G:=fun i => (x i).2) v.snd v.fst
      ((t.poly p.poly).down (fun i => (r i).rank)) (fun i => (r i).valid)
  apply Implements.sum
  · intro κ f ρ t x r v
    change ∀ i, Call (x i).1.G (N (ρ i)) (B (ρ i)) (D (ρ i)) ∧
      Held (x i).1.G (N (ρ i)) (B (ρ i)) (x i).1.x ∧ _ at r
    exact loopAll v ((t.poly p.poly).down (fun i => Nat.le_of_succ_le
      (Nat.le_of_succ_le (Nat.le_of_succ_le (r i).1.rank))))
  apply Implements.sum
  · intro κ f ρ t x r v
    change ∀ i, Call (x i).1.G (N (ρ i)) (B (ρ i)) (D (ρ i)) ∧
      Held (x i).1.G (N (ρ i)) (B (ρ i)) (x i).1.x ∧ _ at r
    exact testAll v ((t.poly p.poly).down (fun i => (Nat.le_add_right _ 3).trans (r i).1.rank))
      (fun i => (r i).1.valid) (fun i => (r i).2.1.unit)
  apply Implements.sum
  · intro κ f ρ t x r v
    change ∀ i, Call (x i).G (N (ρ i)) (B (ρ i)) (D (ρ i)) ∧
      Held (x i).G (N (ρ i)) (B (ρ i)) (x i).x ∧
      DLog.QuasiNodes.nodes (change (x i).G (x i).x.matrix) ≤ quota (N (ρ i)) at r
    exact lastAll v ((t.poly p.poly).down (fun i => (Nat.le_add_right _ 3).trans (r i).1.rank))
      (fun i => (r i).1.valid) (fun i => (r i).2.1.unit)
      (h.lift t) (t.smallDim p) (fun i => (r i).2.2)
  · intro κ f ρ t x _ v
    exact doneE (fun _ => code) x v

theorem handlers (h : NatE e N) (p : SmallDim e.s N) (B D k : ι → ℕ) :
    Handlers e (fun _ => program)
      (fun i => KernelStack.guard (N i) (B i) (D i) (k i)) (fun _ => code) := by
  constructor
  · intro κ f ρ t x r v
    have d := dispatch h p B D k t (fun i => fields (x i))
      (fun i => by dsimp only; rw [request_fields]; exact r i) v
    exact d.congr fun i => by dsimp only; rw [request_fields]; rfl
  · intro κ f ρ t j y r u v w
    change ∀ i, Stored (N (ρ i)) (B (ρ i)) (D (ρ i)) (j i) at r
    change ∀ i, GoodReply (N (ρ i)) (k (ρ i)) (y i) at u
    exact resumeAll v w
      ((t.poly p.poly).down (fun i => (Nat.le_add_right _ 3).trans (r i).call.rank))
      (fun i => (r i).call.valid) (fun i => (r i).held.unit) (fun i => (u i).unit)

end KernelCode

theorem QMatE.reduce (v : QMatE e G) (h : NatE e n) (p : SmallDim e.s n)
    (r : ∀ i, DLog.GramMatrix.Valid (G i)) :
    StepE e (fun i => DLog.Kannan.reduce (n i) (G i)) := by
  obtain ⟨a,u,y,z,w⟩ := v.window h p.poly r
  choose D d q g using (fun i => (w i).common)
  let B := fun i => 2^(a i)
  have b (i : ι) : Fits (B i) (a i) := le_rfl
  have c (i : ι) : Call (G i) (n i) (B i) (D i) :=
    Call.start le_rfl (d i) (r i) (w i).gram (g i)
  have j := KernelCode.handlers h p B D (fun i => replyBits (n i) (a i) (u i))
  have t := j.run (x:=fun i => .begin (n i) (G i)) (y:=fun i => answer (G i))
    (KernelCode.beginE h v) (h.kernelClock p.poly) (kernelClock_time p) p.poly
    (KernelCode.field_poly p.poly y z) (fun i => KernelCode.sizes _ (b i) (q i))
    (fun i => KernelStack.within (c i) (b i) (q i))
  exact t.snd

theorem QMatE.basis (v : QMatE e G) (h : NatE e n) (p : SmallDim e.s n)
    (r : ∀ i, DLog.GramMatrix.Valid (G i)) : ZMatE e (fun i => ECDLP.Gauss.SVP.basis (G i)) :=
  (v.reduce h p r).matrix

end ECDLP.RAM
