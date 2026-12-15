import Mathlib.Algebra.Field.Basic

/-!
Local identities required of an addition tree, at an ordinary argument
and at a point of its vanishing locus. The odd step with parameter m
multiplies the index by 2m+1.
-/
namespace ECDLP

structure Marker (K : Type) where
  step : ℕ → ℕ → K
  delta : ℕ → ℕ → K
  left : ℕ → ℕ → K
  right : ℕ → ℕ → K

namespace Marker
variable {K : Type} [Field K]

structure Walk (t : Marker K) (s : ℕ → K) : Prop where
  step : ∀ j m, s j * t.step j m = s ((2*m+1)*j)
  join : ∀ i j, t.delta i j * s (i+j) = t.left i j * s i + t.right i j * s j

structure Hit (t : Marker K) (w : ℕ → K) : Prop where
  nz : ∀ j, w j ≠ 0
  good : ∀ i j, t.delta i j ≠ 0
  step : ∀ j m, w j * t.step j m = ((2*m+1:ℕ):K) * w ((2*m+1)*j)
  left : ∀ i j, t.left i j * w i = t.delta i j * w (i+j)
  right : ∀ i j, t.right i j * w j = t.delta i j * w (i+j)

end Marker
end ECDLP
