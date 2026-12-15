import Review.formal.NumericalAxes

/-!
# Computing the integer guard for the packet metric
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

variable {w₀ : Vec d}

def ceiling (q : ℚ) : Prog ℚ := do
  let x ← read .sub 0 q
  let r ← read .floor x 0
  read .sub 0 r

theorem ceiling_ok (h : Short u a) (p : 0 ≤ u) :
    Check (ceiling u) (⌈u⌉₊:ℚ) 3 a := by
  unfold ceiling
  refine first (Short.zero _) h ?_ (by decide)
  simp only [Instr.eval,zero_sub]
  refine first h.neg (Short.zero _) ?_ (by decide)
  refine (command .sub (Short.zero _) (Short.integer h.neg.floor)).output ?_
  have e := congrArg (fun x : ℤ => (x:ℚ)) (Int.natCast_ceil_eq_ceil p)
  simp [Instr.eval] at e ⊢
  exact e.symm

def axisRun (q : ℚ) : Prog ℚ := do
  let x ← read .mul q q
  let y ← read .div 1 x
  let a ← ceiling x
  let b ← ceiling y
  read .add a b

theorem axis_ok {i : Fin d} (h : Short (w₀ i) a) :
    Check (axisRun (w₀ i)) (axisLimit w₀ i:ℚ) 9 (4*a) := by
  unfold axisRun
  have p := h.power 2
  have hx := sq_nonneg (w₀ i)
  have hy := inv_nonneg.mpr hx
  refine first (h.up (by omega)) (h.up (by omega)) ?_ (by decide)
  simp only [Instr.eval,←sq]
  refine first (Short.unit.up (by omega)) (p.up (by omega)) ?_ (by decide)
  simp only [Instr.eval,one_div]
  refine Check.seq ((ceiling_ok p hx).up le_rfl (by omega)) (s:=4) ?_ (by decide)
  refine Check.seq ((ceiling_ok p.inverse hy).up le_rfl (by omega)) (s:=1) ?_ (by decide)
  exact (command .add ((Short.nat p.ceil).up (by omega))
    ((Short.nat p.inverse.ceil).up (by omega))).output (by simp [Instr.eval,axisLimit])

def controlRun (w : Vec d) : Prog ℕ := do
  let q ← sumRun univ (fun i => axisRun (w i))
  let z ← read .add 2 q
  pure z.num.toNat

def controlTime (d : ℕ) := foldTime d 9 + 1
def controlWord (d a : ℕ) := foldWord d (4*a) (6*a+1)+1

theorem control_ok (h : ∀ i, Short (w₀ i) a) :
    Check (controlRun w₀) (control w₀) (controlTime d) (controlWord d a) := by
  have t (i : Fin d) : Short (axisLimit w₀ i:ℚ) (6*a+1) := by
    have p := (h i).power 2
    exact Short.nat ((p.ceil.add p.inverse.ceil).up (by omega))
  have u := sum_ok (f:=fun i => axisRun (w₀ i)) (g:=fun i => (axisLimit w₀ i:ℚ))
    (show (univ : Finset (Fin d)).card ≤ d by simp) (fun i _ => ⟨axis_ok (h i),t i⟩)
  have p := Short.sum univ _ (show (univ : Finset (Fin d)).card ≤ d by simp) (fun i _ => t i)
  unfold controlRun controlTime controlWord
  refine Check.seq (u.up le_rfl (by omega)) (s:=1) ?_ le_rfl
  refine first (Short.two.up (by omega)) (p.up (by unfold foldWord;omega)) ?_ (by decide)
  apply Check.pure
  have l : (2:ℚ) + ∑ i, (axisLimit w₀ i:ℚ) = (control w₀:ℚ) := by simp [control]
  simp only [Instr.eval,l,Rat.num_natCast,Int.toNat_natCast]

end Scalar
end ECDLP.Numerics.Cost
