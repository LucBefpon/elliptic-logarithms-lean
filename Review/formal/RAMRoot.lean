import Review.formal.RAMPair
import Review.formal.NumericalSeries

/-!
# Nested radical approximations as first-order programs
-/
namespace ECDLP.RAM
set_option autoImplicit false
open ECDLP.Gauss.Growth ECDLP.Parameters
variable {ι κ : Type}
variable {e : Env ι} {f g : ι → Data} {u v : ι → ℕ}
variable {x y : ι → ℤ}
variable {p q : ι → ℚ}
open Finset ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
variable {n : ι → ℕ}
open ECDLP.Gauss ECDLP.Numerics ECDLP.Numerics.Cost
open DLog.Exponentials DLog.Constants
variable {a b : ι → Pair} {w : ι → Radical} {m d : ι → ℕ}

theorem RatE.sqrtIndex (h : RatE e p) (t : NatE e n) (k : Poly e.s n) :
    NatE e (fun i => DLog.Constants.sqrtIndex (p i) (n i)) :=
  (h.mul (((RatE.lit e 2).pow t k).pow_lit 2)).floorNat.sqrt

theorem RatE.radical (h : RatE e p) (t : NatE e n) (k : Poly e.s n) :
    RatE e (fun i => Numerics.radical (p i) (n i)) :=
  (RatE.natCast (h.sqrtIndex t k)).div ((RatE.lit e 2).pow t k)

theorem RatE.invSqrt (h : RatE e p) (t : NatE e n) (k : Poly e.s n) :
    RatE e (fun i => invSqrtApprox (p i) (n i)) :=
  ((RatE.natCast (h.inv.sqrtIndex t k)).add (RatE.lit e 1)).div ((RatE.lit e 2).pow t k)

theorem RatE.nested (h : RatE e p) (r : RatE e q) (t : NatE e n) (k : Poly e.s n) :
    RatE e (fun i => Numerics.nested (p i) (q i) (n i)) := by
  have s := h.radical ((NatE.lit e 2).mul t) ((Bound.lit _ 2).mul k)
  exact ((s.add r).div (RatE.lit e 2)).radical t k

theorem PairE.root (h : PairE e a) (t : NatE e n) (k : Poly e.s n) :
    PairE e (fun i => squareRoot (a i) (n i)) := by
  have Q := (h.re.pow_lit 2).add (h.im.pow_lit 2)
  have u := t.add (NatE.lit e 2)
  have b : Poly e.s (fun i => n i+2) := k.add (Bound.lit _ 2)
  have y := Q.nested h.re.neg u b
  exact make (Q.nested h.re u b) (RatE.ite _ (h.im.lt (RatE.lit _ 0)) y.neg y)

theorem RadicalE.root (h : RadicalE e w) (t : NatE e n) (k : Poly e.s n) :
    PairE e (fun i => approxRoot (w i) (n i)) :=
  PairE.ite _ h.flag.test (h.arg.root t k).neg (h.arg.root t k)

theorem seriesGrowth {s : Scale ι} (a : Poly s m) (l : Poly s n) :
    Poly s (fun i => seriesBits (m i) (n i)) :=
  l.mul ((l.mul ((a.add l).add (Bound.lit _ 1))).add (Bound.lit _ 1))

theorem PairE.series (h : PairE e a) (t : NatE e n) (k : Poly e.s n) :
    PairE e (fun i => (DLog.Exponentials.series (a i) (n i)).1) := by
  let z := fun i j => DLog.Exponentials.series (a i) j
  let x := fun i j => Data.pair (pairData (z i j).1) (pairData (z i j).2)
  obtain ⟨l,p,u⟩ := h.joint
  have r : ShortStates e n x := by
    have v := poly_pull (seriesGrowth p k) (row (n:=n))
    have j := fun i : Rows n => state_envelope (u (row i)) (col_lt i).le
    exact ((poly_joint v (a:=fun i => (z (row i) (col i)).1) (fun i => (j i).1)).add
      (poly_joint v (a:=fun i => (z (row i) (col i)).2) (fun i => (j i).2))).add
      (Bound.lit _ 1)
  have start : Build e (fun i => x i 0) :=
    (PairE.lit e (0,0)).pair (PairE.lit e (1,0))
  have step : Build (visit t r) (fun j => x (row j) (col j+1)) := by
    have s : PairE (visit t r) (fun j => (z (row j) (col j)).1) := (visit_state t r).fst
    have o : PairE (visit t r) (fun j => (z (row j) (col j)).2) := (visit_state t r).snd
    have v := h.lift (visit_over t r)
    have A := (o.mul v).divNat ((visit_index t r).add (NatE.lit _ 1))
    apply Build.congr ((s.add o).pair A)
    intro j
    simp only [x,z,series_step]
  exact (Build.fold t k.time x start r step).fst

theorem PairE.taylor (h : PairE e a) (l : NatE e m) (p : Poly e.s m)
    (t : NatE e n) (k : Poly e.s n) :
    PairE e (fun i => DLog.Exponentials.taylor (a i) (m i) (n i)) :=
  h.series (((NatE.lit _ 4).mul l).add (t.add (NatE.lit _ 2)))
    (((Bound.lit _ 4).mul p).add (k.add (Bound.lit _ 2)))

end ECDLP.RAM

