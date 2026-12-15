import Review.formal.GaussRAMDet

/-!
# Uniform rational inverses and integral determinant-adjugate products

The rational formula uses Lean's total inverse, including the singular
case. The integral product acts as an inverse only under unimodularity.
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


theorem NatE.succAbove {i : ∀ t, Fin (n t+1)} {j : ∀ t, Fin (n t)}
    (a : NatE e (fun t => (i t).val)) (b : NatE e (fun t => (j t).val)) :
    NatE e (fun t => ((i t).succAbove (j t)).val) := by
  apply NatE.congr (NatE.ite _ (b.lt a) b b.next)
  intro t
  by_cases h : (j t).val < (i t).val
  · rw [ite_eq_left h,Fin.succAbove_of_castSucc_lt _ _ h]
    rfl
  · rw [ite_eq_right h,Fin.succAbove,ite_eq_right (show ¬(j t).castSucc < i t from h)]
    rfl

theorem QMatE.minor {G : ∀ i, QMat (n i+1)} (v : QMatE e G)
    (h : NatE e n) (p : Poly e.s n) (j k : ∀ i, Fin (n i+1))
    (w : NatE e (fun i => (j i).val)) (z : NatE e (fun i => (k i).val)) :
    QMatE e (fun i => (G i).submatrix (j i).succAbove (k i).succAbove) := by
  apply MatE.generate h h p p
  intro κ f ρ y r c t u
  exact (v.lift y).get (fun i => (j (ρ i)).succAbove (r i))
    (fun i => (k (ρ i)).succAbove (c i))
    (NatE.succAbove (i:=fun i => j (ρ i)) (j:=r) (w.lift y) t)
    (NatE.succAbove (i:=fun i => k (ρ i)) (j:=c) (z.lift y) u)

theorem QMatE.adjSucc {G : ∀ i, QMat (n i+1)} (v : QMatE e G) (h : NatE e n) (p : Poly e.s n) :
    QMatE e (fun i => (G i).adjugate) := by
  have t := p.add (Bound.lit _ 1)
  apply MatE.generate h.next h.next t t
  intro κ f ρ y j k w z
  have m := QMatE.minor (v.lift y) (h.lift y) (y.poly p) k j z w
  have a := QMatE.det m (h.lift y) (y.poly p)
  have c := (RatE.lit f (-1)).pow (z.add w) (((y.poly t).add (y.poly t)).down
    (fun i => Nat.add_le_add (k i).isLt.le (j i).isLt.le))
  exact (c.mul a).congr (fun _ => (Matrix.adjugate_fin_succ_eq_det_submatrix _ _ _).symm)

theorem QMatE.adj (v : QMatE e G) (h : NatE e n) (p : Poly e.s n) :
    QMatE e (fun i => (G i).adjugate) := by
  apply Build.rankCases (A:=QMat) G (fun _ G => matrixData encQ G)
    (fun _ G => matrixData encQ G.adjugate) v h p
  · intro κ f y _
    exact NatE.lit f 0
  · intro κ f m y w q u
    exact adjSucc w q u

theorem QMatE.inverse (v : QMatE e G) (h : NatE e n) (p : Poly e.s n) :
    QMatE e (fun i => (G i)⁻¹) := by
  have t := v.adj h p
  have a := (v.det h p).inv
  apply MatE.generate h h p p
  intro κ f ρ y j k w z
  apply RatE.congr (RatE.mul (a.lift y) ((t.lift y).get j k w z))
  intro i
  rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]

theorem QMatE.fastInverse (v : QMatE e G) (h : NatE e n) (p : Poly e.s n) :
    QMatE e (fun i => DLog.RationalGeometry.inverse (G i)) :=
  MatE.congr (v.inverse h p) (fun _ => (DLog.RationalGeometry.inverse_eq _).symm)

variable {T : ∀ i, ZMat (n i)}

theorem ZMatE.det (v : ZMatE e T) (h : NatE e n) (p : Poly e.s n) :
    IntE e (fun i => (T i).det) := by
  have l : QMatE e (fun i => liftQ (T i)) := v.toQ h h p p
  apply (l.det h p).num.congr
  intro i
  rw [show (liftQ (T i)).det = ((T i).det : ℚ) from ((Int.castRingHom ℚ).map_det _).symm,
    Rat.num_intCast]

theorem ZMatE.adj (v : ZMatE e T) (h : NatE e n) (p : Poly e.s n) :
    ZMatE e (fun i => (T i).adjugate) := by
  have l : QMatE e (fun i => liftQ (T i)) := v.toQ h h p p
  have a := l.adj h p
  apply MatE.generate h h p p
  intro κ f ρ y j k w z
  have b : RatE f (fun t => (liftQ (T (ρ t))).adjugate (j t) (k t)) := (a.lift y).get j k w z
  apply b.num.congr
  intro i
  rw [← show liftQ (T (ρ i)).adjugate = (liftQ (T (ρ i))).adjugate from
    (Int.castRingHom ℚ).map_adjugate _]
  exact Rat.num_intCast _

theorem ZMatE.detAdj (v : ZMatE e T) (h : NatE e n) (p : Poly e.s n) :
    ZMatE e (fun i => (T i).det • (T i).adjugate) := by
  have d := v.det h p
  have a := v.adj h p
  apply MatE.generate h h p p
  intro κ f ρ y j k w z
  apply IntE.congr (IntE.mul (d.lift y) ((a.lift y).get j k w z))
  intro i
  rw [Matrix.smul_apply,smul_eq_mul]

end ECDLP.RAM
