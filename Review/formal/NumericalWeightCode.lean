import Review.formal.NumericalKernelCode
import Review.formal.NumericalSumCode

/-!
# Finite programs for the complete boundary factor
A local window is generated from two integer endpoints. Its separate
list construction cost is included in the tile control budget.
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

open ECDLP.Poisson Boundary Finset
variable {d : ℕ} {Y : ℤ} {A : Atom}

def deltaRun (n j : ℕ) (Y : ℤ) (t : ℕ) : Prog ℚ := do
  let x ← sumRun (nearby n (2^j) Y) (fun r => kernelRun n r Y (guardBits n+t))
  let l ← read .lt Y 0
  let g ← read .lt Y (↑(2*(2:ℤ)^j):ℚ)
  read .sub (if l = 0 ∧ g = 1 then 1 else 0) x

def deltaTime (n t : ℕ) := foldTime (windowLength n) (kernelTime (guardBits n+t))+3
def deltaWord (n t : ℕ) := atomBits n + foldWord (windowLength n)
  (kernelWord n (guardBits n+t)) (kernelBits n (guardBits n+t))

theorem delta_ok (e : some ⟨j,Y⟩ ∈ atoms n) (t : ℕ) :
    Check (deltaRun n j Y t) (delta n (2^j) Y t) (deltaTime n t) (deltaWord n t) := by
  have y : Fits Y.natAbs (atomBits n) := (atom_span e).2
  have x : Fits (2*(2:ℤ)^j).natAbs (atomBits n) := (atom_span e).1
  have u := sum_ok (f:=fun r => kernelRun n r Y (guardBits n+t))
    (g:=fun r => kernel n r Y (guardBits n+t)) (nearby_card n (2^j) Y)
    (fun r l => ⟨kernel_ok (nearby_fits e l) y _,kernel_size (nearby_fits e l) y _⟩)
  have v := Short.sum _ _ (nearby_card n (2^j) Y)
    (fun _ l => kernel_size (nearby_fits e l) y (guardBits n+t))
  unfold deltaRun deltaTime deltaWord
  refine Check.seq (u.up le_rfl (by omega)) (s:=3) ?_ le_rfl
  refine first ((Short.integer y).up (by omega)) (Short.zero _) ?_ (by decide)
  refine first ((Short.integer y).up (by omega)) ((Short.integer x).up (by omega)) ?_ (by decide)
  simp [Instr.eval]
  rw [show (2:ℚ)*2^j = ((2*2^j:ℤ):ℚ) by push_cast; rfl]
  simp only [Int.cast_lt]
  have q : Short (if 0 ≤ Y ∧ Y < 2*2^j then 1 else 0) 0 := by
    split
    · exact Short.unit
    · exact .zero _
  exact command .sub (q.up (b:=deltaWord n t) (by omega)) (v.up (by unfold foldWord;omega))

def coefficientRun (n t : ℕ) : Atom → Prog ℚ
  | none => read .div 1 (width n)
  | some ⟨j,s⟩ => do
    let r ← deltaRun n j s t
    read .div r (width n)

def coefficientWord (n t : ℕ) := deltaWord n t + coeffBits n t

theorem coefficient_ok (e : A ∈ atoms n) (t : ℕ) :
    Check (coefficientRun n t A) (coefficient n t A) (deltaTime n t+1)
      (coefficientWord n t) := by
  have w := Short.nat (Fits.self (width n))
  unfold coefficientWord coeffBits
  rcases A with _ | ⟨j,s⟩
  · exact (command .div (Short.unit.up (b:=width n) (Nat.zero_le _)) w).up (by omega) (by omega)
  rw [coefficientRun]
  refine Check.seq ((delta_ok e t).up le_rfl (by omega)) (s:=1) ?_ le_rfl
  exact command .div ((delta_size e t).up (by omega)) (w.up (by omega))

def weightRun (n : ℕ) (f : Fin d → Atom) (t : ℕ) : Prog ℚ :=
  productRun d (fun i => coefficientRun n (t+2*d) (f i))

def weightTime (d n t : ℕ) := foldTime d (deltaTime n (t+2*d)+1)
def weightWord (d n t : ℕ) := foldWord d (coefficientWord n (t+2*d)) (coeffBits n (t+2*d))

theorem weight_ok {f : Fin d → Atom} (e : f ∈ Fintype.piFinset (fun _ => atoms n)) (t : ℕ) :
    Check (weightRun n f t) (multiplier n f t) (weightTime d n t) (weightWord d n t) :=
  product_ok fun i => ⟨coefficient_ok (Fintype.mem_piFinset.mp e i) _,
    coefficient_size (Fintype.mem_piFinset.mp e i) _⟩

end Scalar
end ECDLP.Numerics.Cost
