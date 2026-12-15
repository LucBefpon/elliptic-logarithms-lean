import Review.formal.CorrEvaluate

/-!
# Finite reduction of arbitrary rational quadratic sums to dyadic bilinear sums

The conclusion concerns the *numerical specification* of the reduction.
It does not assert a running time for a particular bilinear solver.
The unconditional direct machine theorem is SharpQuadraticSum.solution,
with no import dependency in either direction.
-/
noncomputable section
namespace Correlation.Reduction
set_option autoImplicit false

variable {d : ℕ}

/-- Interpret the rational coefficients of the request as exact, charge
the requested precision by value, and return two rational components. -/
def reduce (t : ℕ) (A : Form d) (v : Fin d → ℚ) (c : ℚ) (a B : Vec d)
    (O : Oracle d (order (charge t A v c a B))) : ℚ × ℚ :=
  let L := charge t A v c a B
  algorithm (order L) L (budget L) (estimate A O (budget L)) a (fun i => (B i).toNat) v c

/-- This theorem includes all matrix, mode and final precision losses, arbitrary
origins, deterministic selection given the rational query answers, and the
case of a zero target. The oracle contract is defined in CorrPolarDyadic. -/
theorem finite_reduction (t : ℕ) (A : Form d) (v : Fin d → ℚ) (c : ℚ)
    (a B : Vec d) (symm : ∀ i j, A i j = A j i) (pos : ∀ i, 0 < B i)
    (O : Oracle d (order ((SharpQuadraticSum.request t A v c a B).length + t + 2))) :
    let z := reduce t A v c a B O
    ‖SharpQuadraticSum.exactValue A v c a B - ((z.1:ℂ) + (z.2:ℂ)*Complex.I)‖ ≤
      1/(2:ℝ)^t := by
  have hd : d ≤ charge t A v c a B := by
    have h := depth_budget t A v c a B
    omega
  exact input_accuracy t A v c a B pos (reliable (scheduled hd) A symm O)

#print axioms finite_reduction

end Correlation.Reduction
end
