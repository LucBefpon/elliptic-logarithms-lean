import Review.formal.CorrPolarApprox
import Review.formal.CorrWindowRounding

/-!
A numerical interface for the bilinear oracle on a common dyadic grid.
All input boxes are products of integer intervals; the oracle is allowed to
return zero directly when a side is empty.
-/

noncomputable section
namespace Correlation.Polar
set_option autoImplicit false
open Finset

variable {κ : Type}

def BoxCap (H : ℕ) (X : κ → Finset ℤ) : Prop :=
  ∀ i, ∃ a b : ℤ, 0 ≤ a ∧ a ≤ b ∧ b ≤ (2:ℤ)^H ∧ X i = Ico a b

def DyadicGrid (n : ℕ) (M : Matrix κ κ ℚ) : Prop :=
  ∀ i j, ∃ k : ℕ, k < 2^n ∧ M i j = (k:ℚ)/2^n

/-- Truncate after taking the fractional part. -/
def dyadicEntry (n : ℕ) (x : ℚ) : ℚ :=
  (⌊Int.fract x * (2:ℚ)^n⌋₊ : ℚ) / 2^n

def dyadicMatrix (n : ℕ) (M : Matrix κ κ ℚ) : Matrix κ κ ℚ := M.map (dyadicEntry n)

variable [Fintype κ] [DecidableEq κ]

def rawQuery (X Y : κ → Finset ℤ) (M : Matrix κ κ ℚ) : ℂ :=
  ∑ x ∈ Fintype.piFinset X, ∑ y ∈ Fintype.piFinset Y, bilinear M x y

/-- The oracle contract is conditional, with n = 4p and b = 2n.
No requirement is imposed on rational matrices off the common grid. -/
structure DyadicOracle (κ : Type) [Fintype κ] [DecidableEq κ] (p : ℕ) where
  run : (κ → Finset ℤ) → (κ → Finset ℤ) → Matrix κ κ ℚ → ℚ × ℚ
  accurate : ∀ (H : ℕ) (X Y : κ → Finset ℤ) (M : Matrix κ κ ℚ),
    H * Fintype.card κ ≤ 4*p → BoxCap H X → BoxCap H Y → DyadicGrid (3*p) M →
    ‖rawQuery X Y M - Window.pairVal (run X Y M)‖ ≤ (1/2:ℝ)^(20*(8*p))

def rationalBox (p : ℕ) (O : DyadicOracle κ p) (X Y : κ → Finset ℤ)
    (M : Matrix κ κ ℚ) : ℚ × ℚ :=
  Window.rounded (2*p+2) (O.run X Y (dyadicMatrix (3*p) M))

theorem rationalBox_grid (p : ℕ) (O : DyadicOracle κ p) (X Y : κ → Finset ℤ)
    (M : Matrix κ κ ℚ) :
    ∃ u v : ℤ, rationalBox p O X Y M = ((u:ℚ)/2^(2*p+2), (v:ℚ)/2^(2*p+2)) :=
  Window.rounded_grid _ _

end Correlation.Polar
end
