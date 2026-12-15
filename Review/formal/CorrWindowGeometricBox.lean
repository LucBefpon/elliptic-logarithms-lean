import Review.formal.CorrPolarWindow

/-!
# A geometric sum as a padded bilinear box

The matrix has one variable coefficient and one constant coefficient. The
dummy coordinate in both blocks is fixed to one. Only the selected axis in
the first block varies, and it starts at zero.
-/

noncomputable section
namespace Correlation.Window

set_option autoImplicit false
open Finset Matrix

variable {ι : Type} [DecidableEq ι]

/-- The length-one instance fixes every ordinary coordinate to zero. -/
def geometricInterval (i : ι) (B : ℕ) : Option ι → Finset ℤ
  | none => Ico 1 2
  | some u => Ico 0 (if u = i then (B : ℤ) else 1)

def geometricPoint (i : ι) (j : ℕ) : Option ι → ℤ :=
  Polar.appendOne fun u => if u = i then (j : ℤ) else 0

def geometricMatrix (i : ι) (p s : ℕ) (a k : ℤ) : Matrix (Option ι) (Option ι) ℚ :=
  let c : ℚ := ((-k : ℤ) : ℚ) / period p s
  Polar.augment 0 (fun u => if u = i then c else 0) 0 (c * a)

variable [Fintype ι]

theorem geometric_sum {R : Type} [AddCommMonoid R] (i : ι) (B : ℕ)
    (f : (Option ι → ℤ) → R) :
    (∑ x ∈ Fintype.piFinset (geometricInterval i B), f x) =
      ∑ j ∈ range B, f (geometricPoint i j) := by
  symm
  refine sum_bij (fun j _ => geometricPoint i j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    rw [mem_range] at hj
    rw [Fintype.mem_piFinset]
    rintro (_ | u)
    · exact mem_Ico.mpr ⟨le_rfl, show (1 : ℤ) < 2 by decide⟩
    · simp only [geometricInterval, geometricPoint, Polar.appendOne, mem_Ico]
      split <;> omega
  · intro j _ l _ he
    have h := congrFun he (some i)
    simpa [geometricPoint, Polar.appendOne] using h
  · intro x hx
    rw [Fintype.mem_piFinset] at hx
    have hi := hx (some i)
    simp only [geometricInterval, ↓reduceIte, mem_Ico] at hi
    refine ⟨(x (some i)).toNat, mem_range.mpr (by omega), ?_⟩
    funext u
    have hu := hx u
    cases u with
    | none =>
      rw [geometricInterval, mem_Ico] at hu
      change 1 = x none
      omega
    | some u =>
      rw [geometricInterval, mem_Ico] at hu
      simp only [geometricPoint, Polar.appendOne]
      by_cases h : u = i
      · subst u
        rw [ite_eq_left rfl]
        omega
      · rw [ite_eq_right h] at hu ⊢
        omega

theorem geometric_card (i : ι) (B : ℕ) :
    (Fintype.piFinset (geometricInterval i B)).card = B := by
  simpa using geometric_sum i B (fun _ => (1 : ℕ))

theorem geometric_volume (i : ι) {B H R : ℕ} (hB : B ≤ 2 ^ H) (hHR : H ≤ R) :
    (Fintype.piFinset (geometricInterval i B)).card ≤ 2 ^ R := by
  rw [geometric_card]
  exact hB.trans (Nat.pow_le_pow_right (by decide) hHR)

theorem geometric_phase (i : ι) (p s : ℕ) (a k : ℤ) (j : ℕ) :
    Polar.bilinear (geometricMatrix i p s a k) (geometricPoint i j) (geometricPoint i 0) =
      wave (period p s) (-k) (a + j) := by
  rw [Polar.bilinear, geometricMatrix, geometricPoint, geometricPoint,
    Polar.embed_append, Polar.embed_append, Polar.eval_augment, ← Polar.window_character]
  congr 1
  simp [Polar.embed, dotProduct, mulVec]
  ring

theorem geometric_bilinear (i : ι) (p s B : ℕ) (a k : ℤ) :
    (∑ x ∈ Fintype.piFinset (geometricInterval i B),
      ∑ y ∈ Fintype.piFinset (geometricInterval i 1),
        Polar.bilinear (geometricMatrix i p s a k) x y) =
    ∑ j ∈ range B, wave (period p s) (-k) (a + j) := by
  rw [geometric_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [geometric_sum, sum_range_one, geometric_phase]

end Correlation.Window
end
