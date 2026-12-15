import Review.formal.GaussRAMState

/-!
# Reconstructing full-rank integral columns from a quotient frame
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


theorem VecE.withHead {a : ι → α} (v : VecE e c x) (w : Build e (fun i => c (a i))) :
    VecE e c (fun i => head (a i) (x i)) := by
  apply (w.pair v).congr
  intro i
  simp only [vectorData,table,List.ofFn_succ,head_zero,head_succ,pack_cons]

theorem ZVecE.e₀ (h : NatE e n) (p : Poly e.s n) :
    ZVecE e (fun i => (Pi.single (0 : Fin (n i+1)) (1:ℤ))) := by
  apply VecE.congr (ZVecE.first h.next (p.add (Bound.lit _ 1)))
  intro i
  funext j
  simp only [DLog.GramShortest.first,Pi.single_apply,Fin.val_eq_zero_iff]

theorem QMatE.offset {G : ∀ i, QMat (n i+2)} {x : ∀ i, Fin (n i) → ℤ}
    (v : QMatE e G) (w : ZVecE e x) (h : NatE e n) (p : Poly e.s n) :
    IntE e (fun i => ECDLP.Gauss.Quotient.offset (G i) (x i)) := by
  have t := p.add (Bound.lit _ 1)
  have u : QVecE e (fun i => ECDLP.Gauss.Quotient.row (G i)) := by
    apply VecE.generate h.next t
    intro κ f ρ y j s
    exact (v.lift y).get (fun _ => 0) (fun i => (j i).succ) (NatE.lit _ 0) s.next
  have y : QVecE e (fun i => head 0 (ratVec (x i))) :=
    (w.toQ h p).withHead (a:=fun _ => 0) (RatE.lit e 0)
  have d : RatE e (fun i => G i 0 0) :=
    v.get (fun _ => 0) (fun _ => 0) (NatE.lit _ 0) (NatE.lit _ 0)
  exact ((u.dot y h.next t).neg.div d).floor

theorem QMatE.raised {G : ∀ i, QMat (n i+2)} {x : ∀ i, Fin (n i) → ℤ}
    (v : QMatE e G) (w : ZVecE e x) (h : NatE e n) (p : Poly e.s n) :
    ZVecE e (fun i => ECDLP.Gauss.Quotient.raised (G i) (x i)) :=
  (w.withHead (a:=fun _ => 0) (IntE.lit e 0)).withHead
    (a:=fun i => ECDLP.Gauss.Quotient.offset (G i) (x i)) (v.offset w h p)

theorem complete_data {n d : ℕ} (G : QMat (n+2)) (X : Columns n d) :
    matrixData encI (complete G X)ᵀ =
    .pair (vectorData encI (Pi.single (0 : Fin (n+2)) (1:ℤ)))
      (table fun j => vectorData encI (raised G (X.col j))) := by
  simp only [complete,transpose_transpose,matrixData,table,List.ofFn_succ,pack_cons]
  rfl

theorem QMatE.complete {G : ∀ i, QMat (n i+2)} {X : ∀ i, Columns (n i) (d i)}
    (v : QMatE e G) (w : ZMatE e X) (h : NatE e n) (j : NatE e d)
    (p : Poly e.s n) (q : Poly e.s d) :
    ZMatE e (fun i => ECDLP.Gauss.Quotient.complete (G i) (X i)) := by
  have t := tab_over j
  have m := (w.lift t).colAt (h.lift t) (t.poly p) (fun i => i.2) (tab_index j)
  have b := QMatE.raised (v.lift t) m (h.lift t) (t.poly p)
  have l := Build.tabulate j q (fun i k => vectorData encI
    (ECDLP.Gauss.Quotient.raised (G i) ((X i).col k))) b
  have z := ZVecE.e₀ h.next (p.add (Bound.lit _ 1))
  have y : ZMatE e (fun i => (ECDLP.Gauss.Quotient.complete (G i) (X i))ᵀ) :=
    (z.pair l).congr fun _ => (complete_data _ _).symm
  exact y.transpose j.next h.next.next (q.add (Bound.lit _ 1)) (p.add (Bound.lit _ 2))

theorem GaussStateE.assemble {S : ∀ i, State (n i+2)} {X : ∀ i, Columns (n i) (d i)}
    (v : GaussStateE e S) (w : ZMatE e X) (h : NatE e n) (j : NatE e d)
    (p : SmallDim e.s n) (q : Poly e.s d) (r : ∀ i, Regular (S i)) :
    ZMatE e (fun i => (S i).prepare * complete ((S i).turn (S i).prepare).G (X i)) := by
  have y := v.prepare h p r
  have l := p.poly.add (Bound.lit _ 2)
  have z := (v.turn y h.next.next l).gram.complete w h j p.poly q
  exact y.mul z h.next.next h.next.next j.next l l (q.add (Bound.lit _ 1))

end ECDLP.RAM
