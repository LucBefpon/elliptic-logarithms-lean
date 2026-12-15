import Review.formal.NumericalCheck

/-!
# Register schedules for rational complex arithmetic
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

def add (z w : Pair) : Prog Pair := do
  let r ← read .add z.1 w.1
  let i ← read .add z.2 w.2
  pure (r,i)

def times (z w : Pair) : Prog Pair := do
  let a ← read .mul z.1 w.1
  let b ← read .mul z.2 w.2
  let c ← read .mul z.1 w.2
  let d ← read .mul z.2 w.1
  let r ← read .sub a b
  let i ← read .add c d
  pure (r,i)

def divide (z : Pair) (n : ℕ) : Prog Pair := do
  let r ← read .div z.1 n
  let i ← read .div z.2 n
  pure (r,i)

theorem add_ok (e : Joint z a) (l : Joint w b) : Check (add z w) (z+w) 2 (a+b) := by
  unfold add
  refine first (e.fst.up (by omega)) (l.fst.up (by omega)) ?_ (by decide)
  refine first (e.snd.up (by omega)) (l.snd.up (by omega)) ?_ (by decide)
  exact Check.pure rfl

theorem times_ok (e : Joint z a) (l : Joint w b) :
    Check (times z w) (DLog.Exponentials.mul z w) 6 (a+b) := by
  unfold times
  refine first (e.fst.up (by omega)) (l.fst.up (by omega)) ?_ (by decide)
  refine first (e.snd.up (by omega)) (l.snd.up (by omega)) ?_ (by decide)
  refine first (e.fst.up (by omega)) (l.snd.up (by omega)) ?_ (by decide)
  refine first (e.snd.up (by omega)) (l.fst.up (by omega)) ?_ (by decide)
  refine first (e.fst.times l.fst) (e.snd.times l.snd) ?_ (by decide)
  refine first (e.fst.times l.snd) (e.snd.times l.fst) ?_ (by decide)
  exact Check.pure rfl

theorem divide_ok (e : Joint z a) (l : Fits n b) :
    Check (divide z n) (divNat z n) 2 (a+b) := by
  unfold divide
  refine first (e.fst.up (by omega)) ((Short.nat l).up (by omega)) ?_ (by decide)
  refine first (e.snd.up (by omega)) ((Short.nat l).up (by omega)) ?_ (by decide)
  exact Check.pure rfl

def power (q : ℚ) : ℕ → Prog ℚ
  | 0 => pure 1
  | k+1 => do
    let r ← power q k
    read .mul r q

theorem power_ok (h : Short u a) (n : ℕ) : Check (power u n) (u^n) n (a*n) := by
  induction n with
  | zero => rw [pow_zero,power];exact Check.pure rfl
  | succ n ih =>
    rw [power,pow_succ,Nat.mul_succ]
    apply Check.bind (t:=n) (s:=1) (ih.up le_rfl (by omega))
    exact command .mul ((h.power n).up (by omega)) (h.up (by omega))

end Scalar
end ECDLP.Numerics.Cost
