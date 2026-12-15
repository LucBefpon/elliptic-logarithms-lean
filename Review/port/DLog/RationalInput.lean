import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace DLog.RationalInput

/-- The mathematical value of a rational pair. -/
noncomputable def value (z : ℚ × ℚ) : ℂ := ⟨z.1, z.2⟩

end DLog.RationalInput
