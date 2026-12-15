import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic

/-! Affine integer exponents with explicit coefficients. -/
namespace ECDLP

structure LinearIndex (ι : Type) where
  base : ℤ
  coeff : ι → ℤ

namespace LinearIndex
variable {ι : Type}

def eval [Fintype ι] (f : LinearIndex ι) (x : ι → ℤ) : ℤ :=
  f.base + ∑ i, f.coeff i * x i

def Bounded (f : LinearIndex ι) (M : ℕ) : Prop :=
  f.base.natAbs ≤ M ∧ ∀ i, (f.coeff i).natAbs ≤ M

end LinearIndex
end ECDLP
