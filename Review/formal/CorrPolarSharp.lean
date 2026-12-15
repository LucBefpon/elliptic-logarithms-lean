import Review.formal.CorrPolarMasks
import Review.formal.SharpStatement

/-!
Match the exponential in the independently stated sharp sum. This module
also records why reducing the *input* matrix modulo one is in general wrong.
-/
noncomputable section
namespace Correlation.Polar
set_option autoImplicit false
open Finset Matrix

variable {d : ℕ}

/-- Exact comparison, including the factor one half and the constant phase. -/
theorem sharp_chirps (A : Matrix (Fin d) (Fin d) ℚ) (α : Fin d → ℚ)
    (c : ℚ) (a B : Point (Fin d)) :
    SharpQuadraticSum.exactValue A α c a B =
    ∑ x ∈ Fintype.piFinset (fun i => Ico (a i) (a i + B i)), chirp A α c x := by
  unfold SharpQuadraticSum.exactValue
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [chirp, character, mul_comm _ (2 * (Real.pi:ℂ) * Complex.I),
    ← Complex.ofReal_ratCast]
  simp only [quadratic, embed, dotProduct, mulVec, Rat.cast_add, Rat.cast_div, Rat.cast_sum,
    Rat.cast_mul, Rat.cast_intCast, Rat.cast_ofNat]

def indicator (a B : Point (Fin d)) : Masks (Fin d) :=
  fun i n => if n ∈ Ico (a i) (a i + B i) then 1 else 0

/-- An enclosing support can be larger than the original sharp interval. -/
theorem sharp_weighted (D : Fin d → Axis) (B : Point (Fin d)) (hB : ∀ i, B i ≤ 2*(D i).w)
    (A : Matrix (Fin d) (Fin d) ℚ) (α : Fin d → ℚ) (c : ℚ) :
    SharpQuadraticSum.exactValue A α c (fun i => (D i).a) B =
    ∑ x ∈ leftBox D, productMask (indicator (fun i => (D i).a) B) x * chirp A α c x := by
  rw [sharp_chirps]
  let S := Fintype.piFinset fun i => Ico (D i).a ((D i).a + B i)
  have hS : S ⊆ leftBox D := by
    intro x hx
    refine Fintype.mem_piFinset.mpr fun i => ?_
    obtain ⟨ha,hb⟩ := mem_Ico.mp (Fintype.mem_piFinset.mp hx i)
    exact mem_Ico.mpr ⟨ha, hb.trans_le (add_le_add_right (hB i) _)⟩
  calc
    _ = ∑ x ∈ S, productMask (indicator (fun i => (D i).a) B) x * chirp A α c x := by
      refine sum_congr rfl fun x hx => ?_
      have hmask : productMask (indicator (fun i => (D i).a) B) x = 1 :=
        prod_eq_one fun i _ => ite_eq_left (Fintype.mem_piFinset.mp hx i)
      rw [hmask, one_mul]
    _ = _ := by
      refine sum_subset hS fun x _ hx => ?_
      have hx' : ¬∀ i, x i ∈ Ico (D i).a ((D i).a + B i) :=
        fun h => hx (Fintype.mem_piFinset.mpr h)
      obtain ⟨i,hi⟩ := not_forall.mp hx'
      have hmask : productMask (indicator (fun i => (D i).a) B) x = 0 :=
        prod_eq_zero (mem_univ i) (ite_eq_right hi)
      rw [hmask, zero_mul]

/-- The single input entry 1 contributes -1 at the integer point 1.
Its fractional part would instead give +1. -/
theorem early_reduction_counterexample :
    let A := Matrix.of fun (_ _ : Unit) => (1 : ℚ)
    chirp A 0 0 (fun _ => 1) = -1 ∧ chirp (A.map Int.fract) 0 0 (fun _ => 1) = 1 := by
  simp [chirp, quadratic, embed, dotProduct, mulVec, character]
  convert Complex.exp_pi_mul_I using 2
  ring

end Correlation.Polar
end
