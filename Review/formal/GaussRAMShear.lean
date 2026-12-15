import Review.formal.GaussRAMProbe

/-!
# Exact nearest-integer shears, including the singular fallback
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

open ECDLP.Gauss (Move)
open ECDLP.Gauss.ProbeStack
open DLog.FastMatrix (integerDet integerDet_eq)
variable {F : ∀ i, Frame (Fin (d i))} {L : ∀ i, Path (d i)} {t B : ι → ℕ}

theorem ZMatE.eq {X Y : ∀ i, ZMat (d i)} (v : ZMatE e X) (w : ZMatE e Y)
    (h : NatE e d) (p : Poly e.s d) :
    BoolE e (fun i => decide (X i = Y i)) := by
  have t := tab_over h
  have l := ZVecE.eq ((v.lift t).rowAt (fun i => i.2) (tab_index h))
    ((w.lift t).rowAt (fun i => i.2) (tab_index h)) (h.lift t) (t.poly p)
  have r := NatE.sum h p.time (fun i j => (!decide (X i j = Y i j)).toNat) l.not
  apply (r.eq (NatE.lit e 0)).congr
  intro i
  by_cases z : X i = Y i
  · simp [z]
  · have a : ¬∀ j, X i j = Y i j := fun c => z (Matrix.ext fun j k => congrFun (c j) k)
    simp [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le _),a,z]

theorem GaussFrameE.correction (v : GaussFrameE e F) (h : NatE e d) (p : Poly e.s d) :
    ZMatE e (fun i => (F i).correction) := by
  have l := v.q.det h p
  have u := v.p.mul (v.q.adj h p) h h h p p p
  apply MatE.generate h h p p
  intro κ f ρ y j k a w
  have x : IntE f (fun i => (F (ρ i)).num (j i) (k i)) := (u.lift y).get j k a w
  have z : IntE f (fun i => (F (ρ i)).q.det) := l.lift y
  have t := IntE.lit f 2
  exact ((t.mul x).add z.magnitude).div (t.mul z)

theorem GaussFrameE.shear (v : GaussFrameE e F) (h : NatE e d) (p : Poly e.s d) :
    Build e (fun i => .pair (moveData (F i).shearMove)
      (gaussFrameData ((F i).move (F i).shearMove))) := by
  have g := v.correction h p
  have r := ZMatE.eq (g.transpose h h p p) g h p
  have z : ZMatE e (fun i => (0 : ZMat (d i))) :=
    MatE.constant (a:=fun _ => 0) h p (IntE.lit e 0)
  have x : ZMatE e (fun i => if (F i).correctionᵀ = (F i).correction
      then (F i).correction else 0) := by
    apply (Build.ite _ r g z).congr
    intro i
    dsimp only
    split <;> rfl
  have u := v.p.sub (x.mul v.q h h h p p p) h h p p
  apply (((NatE.lit e 1).pair x).pair (u.pair v.q)).congr
  intro i
  simp only [Frame.shearMove,Frame.fastCorrection_eq]
  split <;> rfl

theorem NatE.factorial (h : NatE e d) (p : Poly e.s d) :
    NatE e (fun i => (d i).factorial) := by
  have r : Poly (scaleAt e.s (row (n:=d))) (fun j => ECDLP.Parameters.bits (col j).factorial) :=
    (poly_pull ((p.mul p).add (Bound.lit _ 1)) row).down (fun j =>
      (bits_upper (Fits.factorial (col j))).trans
        (Nat.add_le_add_right (Nat.mul_le_mul (col_lt j).le (col_lt j).le) _))
  apply NatE.fold h p.time (fun _ k => k.factorial) (NatE.lit _ 1) r
  have x := visit_index h (x:=fun _ k => .n k.factorial) (r.add (Bound.lit _ 1))
  have y : NatE _ (fun j : Rows d => (col j).factorial) :=
    visit_state h (x:=fun _ k => .n k.factorial) (r.add (Bound.lit _ 1))
  exact (x.next.mul y).congr fun _ => (Nat.factorial_succ _).symm

theorem NatE.maxDet (h : NatE e d) (p : Poly e.s d) (v : NatE e B) :
    NatE e (fun i => Frame.maxDet (d i) (B i)) :=
  (h.factorial p).mul (v.pow h p)

theorem NatE.selectionFuel (h : NatE e d) (p : Poly e.s d) (v : NatE e B) :
    NatE e (fun i => Frame.fuel (d i) (B i)) :=
  (h.maxDet p v).bitLength

end ECDLP.RAM
