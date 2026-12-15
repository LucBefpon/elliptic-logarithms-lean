import Review.formal.NumericalTableCode

/-!
# One partial Fourier transform as a rational program
Compute the reciprocal pivot once, retain it, then construct the new
matrix and the two centers. Intermediate bit growth is charged locally.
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
open Matrix Finset
open scoped Matrix
variable {d s₀ : ℕ} {P : QPacket (Fin d)} {X : Fin d → ℤ}

open QPacket

def reciprocal (z : Pair) : Prog Pair := do
  let a ← read .mul z.1 z.1
  let b ← read .mul z.2 z.2
  let c ← read .add a b
  let d ← read .sub 0 z.2
  let x ← read .div z.1 c
  let y ← read .div d c
  pure (x,y)

theorem reciprocal_ok (h : Joint z a) : Check (reciprocal z) (recip z) 6 (4*a+1) := by
  unfold reciprocal
  have v := (h.fst.times h.fst).plus (h.snd.times h.snd)
  refine first (h.fst.up (by omega)) (h.fst.up (by omega)) ?_ (by decide)
  refine first (h.snd.up (by omega)) (h.snd.up (by omega)) ?_ (by decide)
  refine first ((h.fst.times h.fst).up (by omega)) ((h.snd.times h.snd).up (by omega)) ?_ (by decide)
  refine first (Short.zero _) (h.snd.up (by omega)) ?_ (by decide)
  simp only [Instr.eval,zero_sub]
  refine first (h.fst.up (by omega)) (v.up (by omega)) ?_ (by decide)
  refine first (h.snd.neg.up (by omega)) (v.up (by omega)) ?_ (by decide)
  exact Check.pure rfl

theorem reciprocal_size (h : Joint z a) : Joint (recip z) (36*a+8) := by
  have v := (h.fst.times h.fst).plus (h.snd.times h.snd)
  exact ((h.fst.divide v).join (h.snd.neg.divide v)).up (by omega)

def diff (z w : Pair) : Prog Pair := do
  let x ← read .sub z.1 w.1
  let y ← read .sub z.2 w.2
  pure (x,y)

theorem diff_ok (h : Joint z a) (g : Joint w b) : Check (diff z w) (z-w) 2 (a+b) := by
  unfold diff
  refine first (h.fst.up (by omega)) (g.fst.up (by omega)) ?_ (by decide)
  refine first (h.snd.up (by omega)) (g.snd.up (by omega)) ?_ (by decide)
  exact Check.pure rfl

def turnItem (P : QPacket (Fin d)) (i : Fin d) (q : Pair) (j k : Fin d) : Prog Pair := do
  let s := Function.update (P.H i) i (0,1)
  let a ← times (s j) (s k)
  let b ← times q a
  diff (if j=i ∨ k=i then 0 else P.H j k) b

def turnWord (a : ℕ) := 200*a+32
def turnTime (d : ℕ) := 6+packetTime d 14 0 1 2

theorem turnItem_ok (h : Encoded P (2^a)) (i j k : Fin d) :
    Check (turnItem P i (recip (P.H i i)) j k) ((P.turn i).H j k) 14 (turnWord a) := by
  have l (j : Fin d) : Joint (Function.update (P.H i) i (0,1) j) (4*a) := by
    by_cases e : j=i
    · rw [e,Function.update_self]
      exact ((Short.zero 0).join Short.unit).up (by omega)
    · rw [Function.update_of_ne e]
      exact Joint.fromSize (h.matrix i j)
  have c : Joint (if j=i ∨ k=i then 0 else P.H j k) (4*a) := by
    split
    · exact Joint.zero.up (Nat.zero_le _)
    · exact Joint.fromSize (h.matrix j k)
  have q := reciprocal_size (Joint.fromSize (h.matrix i i))
  unfold turnItem turnWord
  refine Check.seq ((times_ok (l j) (l k)).up le_rfl (by omega)) (s:=8) ?_ (by decide)
  refine Check.seq ((times_ok q ((l j).times (l k))).up le_rfl (by omega)) (s:=2) ?_ (by decide)
  exact (diff_ok c (q.times ((l j).times (l k)))).up le_rfl (by omega)

def turnData (P : QPacket (Fin d)) (i : Fin d) (q : Pair) :=
  packet d (turnItem P i q)
    (fun j => pure (if j=i then P.b i else P.a j))
    (fun j => if j=i then read .sub 0 (P.a i) else pure (P.b j))
    (do let x ← read .mul (P.a i) (P.b i); read .sub P.c x)

theorem turnData_ok (h : Encoded P (2^a)) (i : Fin d) :
    Check (turnData P i (recip (P.H i i))) (P.turn i) (packetTime d 14 0 1 2) (turnWord a) := by
  have x := Short.fromSize (h.fst i)
  have y := Short.fromSize (h.snd i)
  have w := Short.fromSize h.phase
  refine packet_ok (turnItem_ok h i) ?_ ?_ ?_
  · intro j
    apply Check.pure
    by_cases e : j=i <;> simp [turn,e]
  · intro j
    by_cases e : j=i
    · subst j
      simp only [ite_true,turn,Function.update_self]
      exact (command .sub (Short.zero _) (x.up (by unfold turnWord;omega))).output
        (by simp [Instr.eval])
    · simp only [ite_eq_right e,turn,Function.update_of_ne e]
      exact Check.pure rfl
  · unfold turnWord
    refine first (x.up (by omega)) (y.up (by omega)) ?_ (by decide)
    exact command .sub (w.up (by omega)) ((x.times y).up (by omega))

def turnRun (P : QPacket (Fin d)) (i : Fin d) : Prog (Pair × QPacket (Fin d)) := do
  let q ← reciprocal (P.H i i)
  let s ← turnData P i q
  pure (q,s)

theorem turn_ok (h : Encoded P (2^a)) (i : Fin d) :
    Check (turnRun P i) (recip (P.H i i),(P.turn i).cache) (turnTime d) (turnWord a) := by
  unfold turnRun turnTime
  refine Check.seq ((reciprocal_ok (Joint.fromSize (h.matrix i i))).up le_rfl
    (by unfold turnWord;omega)) (s:=packetTime d 14 0 1 2) ?_ le_rfl
  refine Check.seq (turnData_ok h i) (s:=0) ?_ le_rfl
  exact Check.pure (by rw [cache_eq])

end Scalar
end ECDLP.Numerics.Cost
