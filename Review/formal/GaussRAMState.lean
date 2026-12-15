import Review.formal.GaussRAMKernel

/-!
# Uniform programs for one alternating quotient step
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

open DLog.Kannan (onTail project)
open DLog.FastMatrix (tabulate tabulate_eq)
open ECDLP.Gauss (Frame SVP.basis)
variable {d D : ι → ℕ} {S : ∀ i, State (n i)}


theorem NatE.rank (v : NatE e n) : NatE e (fun i => ECDLP.Gauss.Quotient.rank (n i)) :=
  ((NatE.lit e 2).mul v).congr (fun _ => (rank_eq _).symm)

theorem rank_small (p : SmallDim s n) : SmallDim s (fun i => rank (n i)) :=
  (p.scale 2).down (fun _ => (rank_eq _).le)

theorem MatE.tail {M : ∀ i, Matrix (Fin (n i+1)) (Fin (n i+1)) α}
    (v : MatE e c M) (h : NatE e n) (p : Poly e.s n) :
    MatE e c (fun i => (M i).submatrix Fin.succ Fin.succ) := by
  apply MatE.generate h h p p
  intro κ f ρ t i j a b
  exact (v.lift t).get (fun k => (i k).succ) (fun k => (j k).succ) a.next b.next

theorem ZMatE.unitInv {M : ∀ i, ZMat (n i)}
    (v : ZMatE e M) (h : NatE e n) (p : Poly e.s n) :
    ZMatE e (fun i => ECDLP.Gauss.Quotient.unitInv (M i)) :=
  MatE.congr (v.detAdj h p) (fun _ => by simp only [ECDLP.Gauss.Quotient.unitInv,tabulate_eq,
    DLog.FastMatrix.integerDet_eq,DLog.FastMatrix.integerAdjugate_eq])

def stateData {n : ℕ} (s : State n) := Data.pair (matrixData encQ s.G) (matrixData encI s.J)
abbrev GaussStateE (e : Env ι) {n : ι → ℕ} (s : ∀ i, State (n i)) :=
  Build e (fun i => stateData (s i))

theorem GaussStateE.gram (v : GaussStateE e S) : QMatE e (fun i => (S i).G) := v.fst
theorem GaussStateE.skew (v : GaussStateE e S) : ZMatE e (fun i => (S i).J) := v.snd

theorem GaussStateE.turn {M : ∀ i, ZMat (n i)}
    (v : GaussStateE e S) (t : ZMatE e M) (h : NatE e n) (p : Poly e.s n) :
    GaussStateE e (fun i => (S i).turn (M i)) := by
  have q := v.gram.change t h p
  have w := ZMatE.mul (t.transpose h h p p) v.skew h h h p p p
  have z := w.mul t h h h p p p
  apply (q.pair z).congr
  intro i
  simp only [stateData,State.turn,tabulate_eq]

theorem GaussStateE.adjust {S : ∀ i, State (n i+1)}
    (v : GaussStateE e S) (h : NatE e n) (p : Poly e.s n) :
    ZMatE e (fun i => (S i).adjust) := by
  have y : ZVecE e (fun i => (S i).row) := by
    apply VecE.generate h p
    intro κ f ρ t i a
    exact (v.skew.lift t).get (fun _ => 0) (fun k => (i k).succ) (NatE.lit f 0) a.next
  exact ((y.extend h p).unitInv h p).transpose h h p p

theorem GaussStateE.prepare {S : ∀ i, State (n i+2)}
    (v : GaussStateE e S) (h : NatE e n) (p : SmallDim e.s n)
    (r : ∀ i, Regular (S i)) : ZMatE e (fun i => (S i).prepare) := by
  have a := p.add (SmallDim.lit _ 2)
  have y := v.gram.basis h.next.next a (fun i => (r i).valid)
  have b := a.poly
  have c := p.poly.add (Bound.lit _ 1)
  have t := (v.turn y h.next.next b).adjust h.next c
  apply MatE.congr (y.mul (t.onTail h.next c) h.next.next h.next.next h.next.next b b b)
  intro i
  rw [State.prepare,tabulate_eq]

theorem GaussStateE.child {S : ∀ i, State (n i+2)}
    (v : GaussStateE e S) (h : NatE e n) (p : Poly e.s n) :
    GaussStateE e (fun i => (S i).child) := by
  have t := p.add (Bound.lit _ 1)
  have m := (v.gram.project h.next t).tail h p
  have z := (v.skew.tail h.next t).tail h p
  apply (m.pair z).congr
  intro i
  simp only [stateData,State.child_G,State.child_J]
  rfl

theorem GaussStateE.next {S : ∀ i, State (n i+2)}
    (v : GaussStateE e S) (h : NatE e n) (p : SmallDim e.s n) (r : ∀ i, Regular (S i)) :
    GaussStateE e (fun i => nextState (S i)) :=
  (v.turn (v.prepare h p r) h.next.next (p.poly.add (Bound.lit _ 2))).child h p.poly

end ECDLP.RAM
