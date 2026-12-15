import Review.formal.NumericalSeriesCode

/-!
# Scalar codes for the bounded exponential and unit phase
All precision choices depend on bounded integers. The Gaussian branch
never evaluates a Taylor series at an exponentially large argument.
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

def piRun (n : ℕ) : Prog ℚ := do
  let x ← arcRun (1/2) (piTerms n)
  let y ← arcRun (1/3) (piTerms n)
  let s ← read .add x y
  read .mul 4 s

def piTime (t : ℕ) := 2*arcTime (2*t+8)+2
def piWord (t : ℕ) := arcWord (2*t+8)+piBits t+2

theorem pi_ok (l : n ≤ 2*t+2) : Check (piRun n) (piApprox n) (piTime t) (piWord t) := by
  have p : piTerms n ≤ 2*t+8 := by
    have := piTerms_bounds n
    omega
  have a : Short (1/2) 4 := (Short.unit.divide Short.two).up (by decide)
  have b : Short (1/3) 4 :=
    Short.unit.divide (show Short 3 2 from ⟨by norm_num,by norm_num [Fits]⟩)
  have c : Short 4 2 := ⟨by norm_num,by norm_num [Fits]⟩
  have ht := Nat.mul_le_mul_right (3*(2*t+8)+4) p
  unfold piRun piWord piTime arcTime
  refine Check.seq ((arc_ok a p).up ht (by omega)) (s:=(2*t+8)*(3*(2*t+8)+4)+2) ?_ (by omega)
  refine Check.seq ((arc_ok b p).up ht (by omega)) (s:=2) ?_ le_rfl
  have x := arc_size a p
  have y := arc_size b p
  unfold piBits
  refine first (x.up (by omega)) (y.up (by omega)) ?_ (by decide)
  exact command .mul (c.up (by omega)) ((x.plus y).up (by omega))

def circleRun (u : ℚ) (t : ℕ) : Prog Pair := do
  let p ← piRun (t+1)
  let m ← read .floor u 0
  let r ← read .sub u m
  let q ← read .mul 2 p
  let l ← read .mul q r
  taylorRun (0,l) 8 t

def gaussRun (u : ℚ) (t : ℕ) : Prog ℚ := do
  let z ← read .lt t u
  if z = 1 then pure 0 else
    let v ← read .sub 0 u
    let r ← read .floor v 0
    let m := (-r.num).toNat
    let p ← piRun (Nat.clog 2 m+t)
    let q ← read .sub 0 p
    let l ← read .mul q u
    let w ← taylorRun (l,0) (4*m) t
    pure w.1

def expTime (t : ℕ) := piTime t+10*chainLength t+5
def expWord (a t : ℕ) :=
  piWord t+chainWord (argumentBits a t) (chainLength t)+piBits t+2*a+t+3

theorem circle_ok (h : Short u a) (t : ℕ) :
    Check (circleRun u t) (unitRoot u t) (expTime t) (expWord a t) := by
  have l : t+1 ≤ 2*t+2 := by omega
  have p := pi_size l
  unfold circleRun expTime expWord
  refine Check.seq ((pi_ok l).up le_rfl (by omega)) (s:=10*chainLength t+4) ?_ (by omega)
  refine first (h.up (by omega)) (Short.zero _) ?_ (by omega)
  refine first (h.up (by omega)) ((Short.integer h.floor).up (by omega)) ?_ (by omega)
  refine first (Short.two.up (by omega)) (p.up (by omega)) ?_ (by omega)
  refine first ((Short.two.times p).up (by omega)) (h.fract.up (by omega)) ?_ (by omega)
  exact (taylor_ok (circle_arg h t) (circle_steps t)).up (by omega) (by omega)

theorem gauss_ok (h : Short u a) (t : ℕ) :
    Check (gaussRun u t) (gaussian u t) (expTime t) (expWord a t) := by
  unfold gaussRun expTime expWord
  refine first ((Short.nat (Fits.self t)).up (by omega)) (h.up (by omega)) ?_ (by omega)
  by_cases e : u ≤ (t:ℚ)
  · have g := Nat.ceil_le.mpr e
    have l : Nat.clog 2 ⌈u⌉₊ + t ≤ 2*t+2 := by
      have : Nat.clog 2 ⌈u⌉₊ ≤ t := Nat.clog_le_of_le_pow ((Fits.self t).down g)
      omega
    simp only [Instr.eval,ite_eq_right (not_lt.mpr e),zero_ne_one,ite_false,gaussian,ite_eq_left e]
    refine first (Short.zero _) (h.up (by omega)) ?_ (by omega)
    simp only [Instr.eval,zero_sub]
    refine first (h.neg.up (by omega)) (Short.zero _) ?_ (by omega)
    simp only [Instr.eval,Int.floor_neg,Rat.num_intCast,neg_neg,Int.ceil_toNat]
    refine Check.seq ((pi_ok l).up le_rfl (by omega)) (s:=10*chainLength t+2) ?_ (by omega)
    have p := pi_size l
    refine first (Short.zero _) (p.up (by omega)) ?_ (by omega)
    simp only [Instr.eval,zero_sub]
    refine first (p.neg.up (by omega)) (h.up (by omega)) ?_ (by omega)
    simp only [Instr.eval]
    refine Check.seq ((taylor_ok (gauss_arg h g) (gauss_steps g)).up le_rfl
      (by omega)) (s:=0) ?_ (by omega)
    exact Check.pure rfl
  · simp only [Instr.eval,ite_eq_left (lt_of_not_ge e),ite_true,gaussian,ite_eq_right e]
    exact Check.pure rfl

end Scalar
end ECDLP.Numerics.Cost
