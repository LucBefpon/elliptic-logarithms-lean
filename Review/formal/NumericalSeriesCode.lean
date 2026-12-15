import Review.formal.NumericalPairCode
import Review.formal.NumericalTranscendentals

/-!
# Executed Taylor state
Every iteration reuses both coordinates of the preceding term, with
ten rational instructions charged per iteration. Recursive calls occur
only before the fixed sequence of operations.
-/
namespace ECDLP.Numerics.Cost
set_option autoImplicit false
open ECDLP.Gauss ECDLP.Gauss.Quotient ECDLP.Gauss.Quotient.Recursion
open DLog.Exponentials DLog.Constants
variable {a b k m n t : ℕ} {u v : ℚ} {z w : Pair}
open Binary
variable {α β : Type} {y : α} {r : β} {s j h : ℕ}
open Prog
namespace Scalar

def seriesRun (z : Pair) : ℕ → Prog (Pair × Pair)
  | 0 => pure ((0,0),(1,0))
  | n+1 => do
    let r ← seriesRun z n
    let s ← add r.1 r.2
    let p ← times r.2 z
    let q ← divide p (n+1)
    pure (s,q)

def chainWord (a m : ℕ) := 2*seriesBits a m+a+m+1

theorem series_ok (h : Joint z a) (l : n ≤ m) :
    Check (seriesRun z n) (series z n) (10*n) (chainWord a m) := by
  induction n with
  | zero => rw [seriesRun];exact Check.pure rfl
  | succ n ih =>
    obtain ⟨s,t⟩ := state_envelope h (Nat.le_of_succ_le l)
    have k := (Fits.self m).down l
    rw [seriesRun,series_step]
    refine Check.seq (ih (by omega)) (s:=10) ?_ (by omega)
    unfold chainWord
    refine Check.seq ((add_ok s t).up le_rfl (by omega)) (s:=8) ?_ (by decide)
    refine Check.seq ((times_ok t h).up le_rfl (by omega)) (s:=2) ?_ (by decide)
    refine Check.seq ((divide_ok (t.times h) k).up le_rfl (by omega)) (s:=0) ?_ (by decide)
    exact Check.pure rfl

def taylorRun (z : Pair) (M t : ℕ) : Prog Pair := do
  let w ← seriesRun z (terms M t)
  pure w.1

theorem taylor_ok (h : Joint z a) (l : terms n t ≤ m) :
    Check (taylorRun z n t) (taylor z n t) (10*m) (chainWord a m) := by
  unfold taylorRun
  refine Check.seq (series_ok h l) (s:=0) ?_ (Nat.mul_le_mul_left _ l)
  exact Check.pure rfl

def arcRun (q : ℚ) : ℕ → Prog ℚ
  | 0 => pure 0
  | n+1 => do
    let s ← arcRun q n
    let r ← power (-1) n
    let p ← power q (2*n+1)
    let t ← read .mul r p
    let c ← read .div t (↑(2*n+1:ℕ):ℚ)
    read .add s c

def arcWord (m : ℕ) := arcBits m+6*(2*m+1)+4
def arcTime (m : ℕ) := m*(3*m+4)

theorem arc_ok (h : Short u 4) (l : n ≤ m) :
    Check (arcRun u n) (atanPartial u n) (n*(3*m+4)) (arcWord m) := by
  induction n with
  | zero =>
    rw [arcRun,atanPartial,Finset.range_zero,Finset.sum_empty]
    exact Check.pure rfl
  | succ n ih =>
    have v : atanPartial u (n+1) =
        atanPartial u n + (-1)^n*u^(2*n+1)/((2*n+1:ℕ):ℚ) := Finset.sum_range_succ _ _
    have b := Nat.le_of_succ_le l
    have t := arc_term h l
    have p := Short.unit.neg.power n
    have q := h.power (2*n+1)
    rw [arcRun,v,Nat.succ_mul n (3*m+4)]
    refine Check.bind (t:=n*(3*m+4)) (s:=3*m+4) (ih b) ?_
    unfold arcWord
    refine Check.seq ((power_ok Short.unit.neg n).up le_rfl (by omega)) (s:=2*n+4) ?_ (by omega)
    refine Check.seq ((power_ok h (2*n+1)).up le_rfl (by omega)) (s:=3) ?_ (by omega)
    refine first (p.up (by omega)) (q.up (by omega)) ?_ (by decide)
    refine first ((p.times q).up (by omega))
      ((Short.nat (Fits.self (2*n+1))).up (by omega)) ?_ (by decide)
    exact command .add ((arc_size h b).up (by omega)) (t.up (by omega))

end Scalar
end ECDLP.Numerics.Cost
