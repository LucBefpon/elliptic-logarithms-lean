import Review.formal.GaussRAMCompletion

/-!
# Encoding Kannan steps and leading-pair reduction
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


def leadingEntry {n k : ℕ} (M : ZMat k) (i j : Fin n) :=
  if q : i.val<k ∧ j.val<k then M ⟨i.val,q.1⟩ ⟨j.val,q.2⟩ else if i.val=j.val then 1 else 0

theorem leading_entry {n k : ℕ} (M : ZMat k) (q : k ≤ n) (i j : Fin n) :
    onPrefix n M i j = leadingEntry M i j := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le q
  rw [onPrefix_eq]
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp [DLog.Realization.extend,DLog.Realization.pack,leadingEntry,Matrix.one_apply,
      Fin.ext_iff] <;> omega

theorem ZMatE.onPrefix {T : ∀ i, ZMat (m i)} (v : ZMatE e T)
    (h : NatE e n) (p : Poly e.s n) (w : NatE e m) (l : ∀ i, m i ≤ n i) :
    ZMatE e (fun i => DLog.GramMatrix.onPrefix (n i) (T i)) := by
  apply MatE.generate h h p p
  intro κ f ρ t i j a b
  let q := fun k => (i k).val < m (ρ k) ∧ (j k).val < m (ρ k)
  have z : BoolE f (fun k => decide (q k)) :=
    ((a.lt (w.lift t)).and (b.lt (w.lift t))).congr (fun _ => by simp [q])
  apply Build.branch q z
  · have g := Over.restrict f q
    have y := (v.lift (t.trans g)).get (fun k => ⟨(i k.val).val,k.property.1⟩)
      (fun k => ⟨(j k.val).val,k.property.2⟩) (a.lift g) (b.lift g)
    apply Build.congr y
    intro k
    have z := k.property
    unfold q at z
    simp only [leading_entry _ (l _),leadingEntry,dite_eq_left z]
  · have g := Over.restrict f (fun k => ¬q k)
    have y := IntE.ite _ ((a.eq b).lift g) (IntE.lit _ 1) (IntE.lit _ 0)
    apply Build.congr y
    intro k
    have z := k.property
    unfold q at z
    simp only [leading_entry _ (l _),leadingEntry,dite_eq_right z]

theorem QMatE.pairMove {G : ∀ i, QMat (n i+3)}
    (v : QMatE e G) (h : NatE e (fun i => n i+3)) (p : Poly e.s (fun i => n i+3))
    (r : ∀ i, DLog.GramMatrix.Valid (G i)) :
    ZMatE e (fun i => DLog.ReductionSpec.pair (G i)) := by
  have q : ∀ i, 2 ≤ n i+3 := fun _ => by omega
  have t := NatE.lit e 2
  have z := v.front t (Bound.lit _ 2) q
  exact ZMatE.onPrefix (QMatE.gauss z (fun i => leading_valid (r i) (q i))) h p t q

def stepData {n : ℕ} (x : Step n) :=
  Data.pair (matrixData encI x.matrix) (.n x.finished.toNat)
abbrev StepE (e : Env ι) {n : ι → ℕ} (x : ∀ i, Step (n i)) :=
  Build e (fun i => stepData (x i))

variable {x : ∀ i, Step (n i)}

theorem StepE.matrix (v : StepE e x) : ZMatE e (fun i => (x i).matrix) := v.fst

theorem StepE.finished (v : StepE e x) : BoolE e (fun i => (x i).finished) := v.snd

theorem StepE.save {T : ∀ i, ZMat (n i)} {b : ι → Bool}
    (v : ZMatE e T) (q : BoolE e b) :
    StepE e (fun i => DLog.Kannan.save (T i) (b i)) := by
  apply (v.pair q).congr
  intro i
  simp only [stepData,save_matrix]
  rfl

theorem StepE.reset (v : StepE e x) : StepE e (fun i => {(x i) with finished:=false}) :=
  v.matrix.pair (BoolE.lit e false)

theorem StepE.shorten {G : ∀ i, QMat (n i+3)} {x : ∀ i, Step (n i+3)}
    (v : StepE e x) (z : QMatE e G)
    (h : NatE e (fun i => n i+3)) (p : Poly e.s (fun i => n i+3))
    (r : ∀ i, DLog.GramMatrix.Valid (G i)) (u : ∀ i, IsUnit (x i).matrix) :
    StepE e (fun i => DLog.ReductionSpec.shorten (G i) (x i)) := by
  have H := z.change v.matrix h p
  have U := H.pairMove h p (fun i => (r i).change (u i))
  exact StepE.save (v.matrix.mul U h h h p p p) v.finished

end ECDLP.RAM
