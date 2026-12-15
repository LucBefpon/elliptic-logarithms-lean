import Review.formal.RAMRoot
import Mathlib.Data.Nat.Log

/-!
# First-order approximations of the analytic functions
The unbounded-width Gaussian branch tests the input before using
the ceiling as a Taylor loop bound. A large value on the other branch
can never inflate that loop.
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

theorem NatE.clog (h : NatE e n) : NatE e (fun i => Nat.clog 2 (n i)) := by
  have l := (h.sub (NatE.lit e 1)).bitLength
  apply (NatE.ite _ (h.le (NatE.lit e 1)) (NatE.lit _ 0) l).congr
  intro i
  by_cases a : n i ≤ 1
  · rw [ite_eq_left a,Nat.clog_of_right_le_one a]
  rw [ite_eq_right a]
  have u : n i-1≠0 := by omega
  apply Nat.le_antisymm
  · apply Nat.succ_le_iff.mpr
    apply (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr
    exact (Nat.log2_self_le u).trans_lt (by omega)
  · exact Nat.clog_le_of_le_pow (by have := Parameters.floor (n i-1);omega)

theorem RatE.ceilNat (a : RatE e p) : NatE e (fun i => ⌈p i⌉₊) :=
  a.ceil.toNat.congr fun _ => Int.ceil_toNat _

theorem RatE.fract (a : RatE e p) : RatE e (fun i => Int.fract (p i)) :=
  a.sub (RatE.intCast a.floor)

theorem RatE.arc (a : RatE e p) (t : NatE e n) (k : Poly e.s n) :
    RatE e (fun i => atanPartial (p i) (n i)) := by
  apply RatE.sumRange t k (fun i j => (-1:ℚ)^j*(p i)^(2*j+1)/(↑(2*j+1:ℕ):ℚ))
  have w := tab_over t
  have j := tab_index t
  have z := ((NatE.lit _ 2).mul j).add (NatE.lit _ 1)
  have pc : Poly (tab t).s col := (w.poly k).down (fun j => (col_lt j).le)
  have q := ((Bound.lit _ 2).mul pc).add (Bound.lit _ 1)
  have v : RatE (tab t) (fun i => p (row i)) := a.lift w
  exact (((RatE.lit _ (-1)).pow j pc).mul (v.pow z q)).div (RatE.natCast z)

theorem RatE.pi (t : NatE e n) (k : Poly e.s n) : RatE e (fun i => piApprox (n i)) := by
  have l := (t.add (NatE.lit _ 6)).div (NatE.lit _ 2)
  have q : Poly e.s (fun i => piTerms (n i)) :=
    (k.add (Bound.lit _ 6)).down (fun i => Nat.div_le_self _ _)
  exact (RatE.lit _ 4).mul
    (((RatE.lit _ (1/2)).arc l q).add ((RatE.lit _ (1/3)).arc l q))

theorem RatE.gaussianBounded (a : RatE e p) (h : NatE e m) (pm : Poly e.s m)
    (t : NatE e n) (k : Poly e.s n) :
    RatE e (fun i => DLog.Exponentials.gaussianBounded (p i) (m i) (n i)) := by
  have hc : Poly e.s (fun i => Nat.clog 2 (m i)) :=
    pm.down (fun _ => Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)
  have z := PairE.make ((RatE.pi (h.clog.add t) (hc.add k)).neg.mul a) (RatE.lit e 0)
  exact (z.taylor ((NatE.lit _ 4).mul h) ((Bound.lit _ 4).mul pm) t k).re

theorem RatE.gaussian (a : RatE e p) (t : NatE e n) (k : Poly e.s n) :
    RatE e (fun i => DLog.Exponentials.gaussian (p i) (n i)) := by
  let P := fun i => p i ≤ (n i:ℚ)
  apply Build.branch P (a.le (RatE.natCast t))
  · have w := Over.restrict e P
    have A : RatE (e.pull (Subtype.val : {i // P i} → ι)) (fun i => p i.val) := a.lift w
    have cp : Poly (e.pull (Subtype.val : {i // P i} → ι)).s (fun i => ⌈p i.val⌉₊) :=
      (w.poly k).down (fun i => Nat.ceil_le.mpr i.property)
    apply Build.congr (A.gaussianBounded A.ceilNat cp (t.lift w) (w.poly k))
    intro i
    have z : p i.val ≤ (n i.val:ℚ) := i.property
    simp only [DLog.Exponentials.gaussian,ite_eq_left z]
  · apply Build.congr (RatE.lit _ 0)
    intro i
    have z : ¬ p i.val ≤ (n i.val:ℚ) := i.property
    simp only [DLog.Exponentials.gaussian,ite_eq_right z]

theorem RatE.unitRoot (a : RatE e p) (t : NatE e n) (k : Poly e.s n) :
    PairE e (fun i => DLog.Exponentials.unitRoot (p i) (n i)) :=
  let u := RatE.pi (t.add (NatE.lit _ 1)) (k.add (Bound.lit _ 1))
  let z := PairE.make (RatE.lit _ 0) (((RatE.lit _ 2).mul u).mul a.fract)
  z.taylor (NatE.lit _ 8) (Bound.lit _ 8) t k

end ECDLP.RAM

