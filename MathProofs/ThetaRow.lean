import Std

/-! Standalone selection of the finite combinatorics from the supplied snapshot. -/
namespace MathProofs.EllipticThreshold.ThetaMarker

structure Factor where
  m : Nat
  g : Nat
  odd : m*m=2*g+1

end MathProofs.EllipticThreshold.ThetaMarker
