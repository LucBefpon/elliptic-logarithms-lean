import Review.formal.CorrWindowGeometricBox
import Review.formal.CorrPolarDyadic

/-!
# The two geometric sums in the common bilinear query interface

The point count on the varying side equals its length, while the fixed side
contains one point. The formulas include empty sums and arbitrary origins.
-/

noncomputable section
namespace Correlation.Window

set_option autoImplicit false
open Finset

variable {ι : Type} [DecidableEq ι]

theorem geometric_cap (i : ι) {B H : ℕ} (hH : 0 < H) (hB : B ≤ 2 ^ H) :
    Polar.BoxCap H (geometricInterval i B) := by
  have h₂ : (2 : ℤ) ≤ 2 ^ H := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2)
      (show 1 ≤ H by omega)
  have hb : (B : ℤ) ≤ 2 ^ H := by exact_mod_cast hB
  rintro (_ | u)
  · exact ⟨1, 2, by decide, by decide, h₂, rfl⟩
  · refine ⟨0, if u = i then (B : ℤ) else 1, le_rfl, ?_, ?_, rfl⟩ <;> split <;> omega

variable [Fintype ι]

/-- Both caps and both volume bounds required by the rational box estimate. -/
theorem geometric_bounds (i : ι) {B H R : ℕ} (hH : 0 < H) (hB : B ≤ 2 ^ H) (hHR : H ≤ R) :
    Polar.BoxCap H (geometricInterval i B) ∧ Polar.BoxCap H (geometricInterval i 1) ∧
    (Fintype.piFinset (geometricInterval i B)).card ≤ 2 ^ R ∧
    (Fintype.piFinset (geometricInterval i 1)).card ≤ 2 ^ R := by
  have h₁ : 1 ≤ 2 ^ H := Nat.one_le_two_pow
  exact ⟨geometric_cap i hH hB, geometric_cap i hH h₁,
    geometric_volume i hB hHR, geometric_volume i h₁ hHR⟩

theorem geometric_query (i : ι) (p s B : ℕ) (a k : ℤ) :
    Polar.rawQuery (geometricInterval i B) (geometricInterval i 1) (geometricMatrix i p s a k) =
      ∑ j ∈ range B, wave (period p s) (-k) (a + j) :=
  geometric_bilinear i p s B a k

theorem geometric_step_query (i : ι) (p s : ℕ) (k : ℤ) :
    Polar.rawQuery (geometricInterval i s) (geometricInterval i 1) (geometricMatrix i p s 0 k) =
      ∑ j ∈ range s, wave (period p s) (-k) j := by
  simpa only [zero_add] using geometric_query i p s s 0 k

end Correlation.Window
end
