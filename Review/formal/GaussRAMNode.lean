import Review.formal.GaussRAMCenter

/-!
# Uniform arithmetic in a single enumeration node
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

open DLog.GramShortest (first normSq vector consider bounds search)
open DLog.RationalCenters (blockCenter blockSq minor update)
open DLog.RationalGeometry (inverse)
open ECDLP.Gauss.Stack

variable {x y : ∀ i, Fin (n i) → ℤ}

theorem ZVecE.eq (v : ZVecE e x) (w : ZVecE e y) (h : NatE e n) (p : Poly e.s n) :
    BoolE e (fun i => decide (x i = y i)) := by
  have t := tab_over h
  have d := IntE.sub ((v.lift t).get (fun j => j.2) (tab_index h))
    ((w.lift t).get (fun j => j.2) (tab_index h))
  have r := NatE.sum h p.time (fun i j => (x i j-y i j).natAbs) d.natAbs
  apply (r.eq (NatE.lit e 0)).congr
  intro i
  simp [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le _),funext_iff,sub_eq_zero]

theorem ZVecE.zeroVector (h : NatE e n) (p : Poly e.s n) :
    ZVecE e (fun i => (0 : Fin (n i) → ℤ)) := by
  apply VecE.generate h p
  intro κ f _ _ _ _
  exact IntE.lit f 0

theorem ZVecE.first (h : NatE e n) (p : Poly e.s n) :
    ZVecE e (fun i => DLog.GramShortest.first (n i)) := by
  apply VecE.generate h p
  intro κ f _ _ _ w
  exact IntE.ite _ (w.eq (NatE.lit _ 0)) (IntE.lit f 1) (IntE.lit f 0)

theorem QMatE.norm (v : QMatE e G) (w : ZVecE e x) (h : NatE e n) (p : Poly e.s n) :
    RatE e (fun i => normSq (G i) (x i)) := by
  have r := w.toQ h p
  exact r.dot (v.mulVec r h h p p) h p

theorem QMatE.radius (v : QMatE e G) (h : NatE e n) (p : Poly e.s n) :
    RatE e (fun i => Recursion.radius (G i)) := v.norm (ZVecE.first h p) h p

theorem QMatE.consider {z y : ι → List ℤ}
    (v : QMatE e G) (h : NatE e n) (p : Poly e.s n) (w : CoeffE e z) (t : CoeffE e y)
    (wz : ∀ i, (z i).length = n i) (ty : ∀ i, (y i).length = n i) :
    CoeffE e (fun i => DLog.GramShortest.consider (G i) (z i) (y i)) := by
  have b := w.vec wz
  have m := t.vec ty
  have k := (b.eq (ZVecE.zeroVector h p) h p).not
  have d := (v.norm b h p).lt (v.norm m h p)
  let P := fun i => vector (n i) (z i) ≠ 0 ∧
    normSq (G i) (vector (n i) (z i)) < normSq (G i) (vector (n i) (y i))
  have l : BoolE e (fun i => decide (P i)) := (k.and d).congr (fun _ => by simp [P])
  apply (Build.ite P l w t).congr
  intro i
  dsimp only [DLog.GramShortest.consider,P]
  split <;> rfl

variable {c q E : ι → ℚ} {z : ι → List ℤ} {j : ι → ℕ}

def intervalData (b : ℤ × ℕ) := Data.pair (encI b.1) (.n b.2)
abbrev IntervalE (e : Env ι) (b : ι → ℤ × ℕ) := Build e (fun i => intervalData (b i))

theorem RatE.bounds (v : RatE e c) (w : RatE e q) (t : RatE e E) :
    IntervalE e (fun i => DLog.GramShortest.bounds (c i) (q i) (E i)) := by
  have d := IntE.natCast v.den
  have m := IntE.natCast ((t.div w).mul ((RatE.natCast v.den).pow (NatE.lit _ 2)
    (Bound.lit _ 2))).floorNat.sqrt
  have lo := ((m.sub v.num).div d).neg
  have hi := (m.add v.num).div d
  have y := (IntE.lit e 0).pair (NatE.lit e 0)
  have x := lo.pair ((hi.add (IntE.lit e 1)).sub lo).toNat
  apply (Build.ite _ (t.lt (RatE.lit e 0)) y x).congr
  intro i
  dsimp only [DLog.GramShortest.bounds]
  split <;> rfl

theorem QMatE.options (v : QMatE e G) (h : NatE e n) (p : Poly e.s n)
    (w : CoeffE e z) (r : ∀ i, (z i).length < n i) (a : RatE e q) (b : RatE e E) :
    IntervalE e (fun i => Recursion.options (G i) (z i) (q i) (E i)) :=
  (v.center h p w r).bounds a b

theorem QMatE.candidate (v : QMatE e G) (h : NatE e n) (p : Poly e.s n)
    (w : CoeffE e z) (r : ∀ i, (z i).length < n i) (a : RatE e q) (b : RatE e E) (k : NatE e j) :
    IntE e (fun i => Recursion.candidate (G i) (z i) (q i) (E i) (j i)) :=
  IntE.add (v.options h p w r a b).fst (IntE.natCast k)

theorem QMatE.residual (v : QMatE e G) (h : NatE e n) (p : Poly e.s n)
    (w : CoeffE e z) (r : ∀ i, (z i).length < n i) (a : RatE e q) (b : RatE e E) (k : NatE e j) :
    RatE e (fun i => Recursion.residual (G i) (z i) (q i) (E i) (j i)) := by
  have y := (RatE.intCast (v.candidate h p w r a b k)).sub (v.center h p w r)
  exact b.sub (a.mul (y.pow (NatE.lit e 2) (Bound.lit _ 2)))

end ECDLP.RAM
