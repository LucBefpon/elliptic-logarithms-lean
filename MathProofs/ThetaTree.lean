import MathProofs.ThetaRow

/-! Standalone selection of the finite combinatorics from the supplied snapshot. -/
namespace MathProofs.EllipticThreshold.ThetaMarker

def weight : List Factor → Nat
  | [] => 1
  | f::fs => f.m * weight fs

def Small (D : Nat) (l : List Factor) := ∀ f ∈ l, f.m ≤ D

inductive Tree where
  | leaf (fs : List Factor)
  | join (l r : Tree)

namespace Tree

def order : Tree → Nat
  | .leaf fs => weight fs
  | .join l r => l.order + r.order

def Bounded (D : Nat) : Tree → Prop
  | .leaf fs => Small D fs
  | .join l r => l.Bounded D ∧ r.Bounded D

end Tree
end MathProofs.EllipticThreshold.ThetaMarker
