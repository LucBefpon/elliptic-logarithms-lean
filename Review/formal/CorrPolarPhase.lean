import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-!
Polarization and homogenization over the rationals for arbitrary finite axes.
The fixed coordinate is `none` in each block.  Only the resulting matrix on
integer indices may be reduced entrywise modulo one without further checks.
-/

noncomputable section
namespace Correlation.Polar
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate

variable {ι : Type}

def embed (x : ι → ℤ) : ι → ℚ := fun i => (x i : ℚ)

def appendOne {R : Type} [One R] (x : ι → R) : Option ι → R
  | none => 1
  | some i => x i

theorem embed_append (x : ι → ℤ) : embed (appendOne x) = appendOne (embed x) := by
  funext i
  cases i <;> simp [embed, appendOne]

/-- Coefficients of the two linear terms occupy the final column and row. -/
def augment (M : Matrix ι ι ℚ) (b d : ι → ℚ) (e : ℚ) :
    Matrix (Option ι) (Option ι) ℚ :=
  Matrix.of fun i j => match i, j with
  | some i, some j => M i j
  | some i, none => b i
  | none, some j => d j
  | none, none => e

variable [Fintype ι]

theorem eval_augment (M : Matrix ι ι ℚ) (b d x y : ι → ℚ) (e : ℚ) :
    appendOne x ⬝ᵥ augment M b d e *ᵥ appendOne y =
    x ⬝ᵥ M *ᵥ y + x ⬝ᵥ b + d ⬝ᵥ y + e := by
  simp only [dotProduct, mulVec, Fintype.sum_option, appendOne, augment, of_apply,
    mul_one, one_mul, mul_add, sum_add_distrib]
  ring

def quadratic (A : Matrix ι ι ℚ) (α : ι → ℚ) (c : ℚ) (x : ι → ℚ) : ℚ :=
  x ⬝ᵥ A *ᵥ x / 2 + α ⬝ᵥ x + c

def mixed (A : Matrix ι ι ℚ) (g j : ι → ℚ) (c : ℚ) (u z : ι → ℚ) : ℚ :=
  (u ⬝ᵥ A *ᵥ z + g ⬝ᵥ u + j ⬝ᵥ z) / 2 + c

theorem polarize (A : Matrix ι ι ℚ) (hA : ∀ i j, A i j = A j i)
    (α β x y : ι → ℚ) (c d : ℚ) :
    quadratic A α c x - quadratic A β d y =
    mixed A (α-β) (α+β) (c-d) (x+y) (x-y) := by
  have ht : Aᵀ = A := Matrix.ext fun i j => hA j i
  have he : y ⬝ᵥ A *ᵥ x = x ⬝ᵥ A *ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ht, dotProduct_comm]
  simp only [quadratic, mixed, mulVec_sub, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, he]
  ring

/-- Use arbitrary rational affine changes of variables.  For progressions,
`U` and `V` are the diagonal step matrices. -/
def homogenize (A U V : Matrix ι ι ℚ) (u₀ z₀ g j : ι → ℚ) (c : ℚ) :
    Matrix (Option ι) (Option ι) ℚ :=
  (2 : ℚ)⁻¹ • augment (Uᵀ * (A * V)) (Uᵀ *ᵥ (A *ᵥ z₀ + g))
    (Vᵀ *ᵥ (Aᵀ *ᵥ u₀ + j)) (u₀ ⬝ᵥ A *ᵥ z₀ + g ⬝ᵥ u₀ + j ⬝ᵥ z₀ + 2*c)

theorem eval_homogenize (A U V : Matrix ι ι ℚ) (u₀ z₀ g j k l : ι → ℚ) (c : ℚ) :
    mixed A g j c (u₀ + U *ᵥ k) (z₀ + V *ᵥ l) =
    appendOne k ⬝ᵥ homogenize A U V u₀ z₀ g j c *ᵥ appendOne l := by
  rw [homogenize, smul_mulVec, dotProduct_smul, smul_eq_mul, eval_augment,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec k Uᵀ, vecMul_transpose,
    dotProduct_mulVec k Uᵀ, vecMul_transpose, mulVec_transpose V,
    ← dotProduct_mulVec, mulVec_transpose A]
  simp only [mixed, mulVec_add, add_dotProduct, dotProduct_add]
  rw [dotProduct_comm (U *ᵥ k) g, dotProduct_mulVec u₀ A (V *ᵥ l)]
  ring

def character (q : ℚ) : ℂ := Complex.exp ((q:ℂ) * (2 * Real.pi * Complex.I))

theorem character_add (q r : ℚ) : character (q+r) = character q * character r := by
  rw [character, Rat.cast_add, add_mul, Complex.exp_add]
  rfl

theorem character_neg (q : ℚ) : character (-q) = conj (character q) := by
  rw [character, character, ← Complex.exp_conj, map_mul, map_mul, map_mul, map_ratCast,
    map_ofNat, Complex.conj_ofReal, Complex.conj_I, Rat.cast_neg, neg_mul, mul_neg, mul_neg]

theorem character_sub (q r : ℚ) : character (q-r) = character q * conj (character r) := by
  rw [sub_eq_add_neg, character_add, character_neg]

theorem character_int (n : ℤ) : character (n:ℚ) = 1 := by
  rw [character, Rat.cast_intCast, Complex.exp_int_mul_two_pi_mul_I]

def bilinear (M : Matrix ι ι ℚ) (x y : ι → ℤ) : ℂ :=
  character (embed x ⬝ᵥ M *ᵥ embed y)

/-- Integer coefficients contribute exactly one to a character on integer inputs. -/
theorem bilinear_add_int (M : Matrix ι ι ℚ) (N : Matrix ι ι ℤ) (x y : ι → ℤ) :
    bilinear (M + N.map (fun n => (n:ℚ))) x y = bilinear M x y := by
  have he : embed x ⬝ᵥ N.map (fun n => (n:ℚ)) *ᵥ embed y =
      ((x ⬝ᵥ N *ᵥ y : ℤ) : ℚ) := by
    simp [embed, dotProduct, mulVec]
  rw [bilinear, add_mulVec, dotProduct_add, he, character_add, character_int, mul_one]
  rfl

theorem bilinear_fract (M : Matrix ι ι ℚ) (x y : ι → ℤ) :
    bilinear (M.map Int.fract) x y = bilinear M x y := by
  have he : M.map Int.fract + (M.map (fun q => ⌊q⌋)).map (fun n => (n:ℚ)) = M :=
    Matrix.ext fun i j => Int.fract_add_floor (M i j)
  rw [← bilinear_add_int (M.map Int.fract) (M.map (fun q => ⌊q⌋)), he]

end Correlation.Polar
end
