import Review.formal.CorrPolarBox
import Review.formal.CorrPolarPhase

/-!
The rational phase on a pair of progression boxes is a pure bilinear
character on two padded boxes.  Each dummy coordinate runs over [1,2).
-/
noncomputable section
namespace Correlation.Polar
set_option autoImplicit false
open Finset Matrix
open scoped ComplexConjugate

variable {ι : Type}

def origin (P : ι → AP) : ι → ℚ := fun i => ((P i).start : ℚ)

def steps [DecidableEq ι] (P : ι → AP) : Matrix ι ι ℚ :=
  diagonal fun i => ((P i).step : ℚ)

variable [Fintype ι] [DecidableEq ι]

theorem embed_coord (P : ι → AP) (k : Point ι) :
    embed (coord P k) = origin P + steps P *ᵥ embed k := by
  funext i
  simp only [embed, coord, AP.atIndex, Int.cast_add, Int.cast_mul, Pi.add_apply, origin,
    steps, mulVec_diagonal]

def queryMatrix (D : ι → Axis) (r : Bits ι) (A : Matrix ι ι ℚ) (α β : ι → ℚ) (c d : ℚ) :=
  homogenize A (steps (sumAP D r)) (steps (diffAP D r))
    (origin (sumAP D r)) (origin (diffAP D r)) (α-β) (α+β) (c-d)

variable {D : ι → Axis} {r : Bits ι} {k l : Point ι}

/-- Exact rational identity before applying the exponential or reducing
any matrix coefficient modulo one. -/
theorem phase_on_indices (hk : k ∈ box (sumAP D r)) (hl : l ∈ box (diffAP D r))
    (A : Matrix ι ι ℚ) (hA : ∀ i j, A i j = A j i) (α β : ι → ℚ) (c d : ℚ) :
    quadratic A α c (embed (invX D r k l)) - quadratic A β d (embed (invY D r k l)) =
    embed (appendOne k) ⬝ᵥ queryMatrix D r A α β c d *ᵥ embed (appendOne l) := by
  obtain ⟨hu,hz⟩ := inv_coords hk hl
  have hu' : embed (invX D r k l) + embed (invY D r k l) = embed (coord (sumAP D r) k) := by
    rw [← hu]
    ext i
    simp only [embed, Pi.add_apply, Int.cast_add]
  have hz' : embed (invX D r k l) - embed (invY D r k l) = embed (coord (diffAP D r) l) := by
    rw [← hz]
    ext i
    simp only [embed, Pi.sub_apply, Int.cast_sub]
  rw [polarize A hA, hu', hz', embed_coord, embed_coord, embed_append, embed_append]
  exact eval_homogenize ..

def chirp (A : Matrix ι ι ℚ) (α : ι → ℚ) (c : ℚ) (x : Point ι) :=
  character (quadratic A α c (embed x))

theorem chirp_on_indices (hk : k ∈ box (sumAP D r)) (hl : l ∈ box (diffAP D r))
    (A : Matrix ι ι ℚ) (hA : ∀ i j, A i j = A j i) (α β : ι → ℚ) (c d : ℚ) :
    chirp A α c (invX D r k l) * conj (chirp A β d (invY D r k l)) =
    bilinear (queryMatrix D r A α β c d) (appendOne k) (appendOne l) := by
  rw [chirp, chirp, ← character_sub, phase_on_indices hk hl A hA]
  rfl

def paddedInterval (P : ι → AP) : Option ι → Finset ℤ
  | none => Ico 1 2
  | some i => (P i).indices

def paddedBox (P : ι → AP) := Fintype.piFinset (paddedInterval P)

theorem sum_pad {R : Type} [AddCommMonoid R] (P : ι → AP) (f : Point (Option ι) → R) :
    ∑ x ∈ paddedBox P, f x = ∑ k ∈ box P, f (appendOne k) := by
  symm
  refine sum_bij (fun k _ => appendOne k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    rw [paddedBox, Fintype.mem_piFinset]
    rintro (_|i)
    · exact mem_Ico.mpr ⟨le_rfl,show (1:ℤ) < 2 by decide⟩
    · exact Fintype.mem_piFinset.mp hk i
  · intro k _ l _ he
    exact funext fun i => congrFun he (some i)
  · intro x hx
    have h : x none ∈ Ico (1:ℤ) 2 := Fintype.mem_piFinset.mp hx none
    rw [mem_Ico] at h
    refine ⟨fun i => x (some i), Fintype.mem_piFinset.mpr
      (fun i => Fintype.mem_piFinset.mp hx (some i)), ?_⟩
    funext i
    cases i with
    | none => exact show (1:ℤ) = x none by omega
    | some i => rfl

/-- This query uses no linear term.  Its two blocks have the same dimension
and the reduced matrix entries lie in [0,1). -/
def query (P Q : ι → AP) (M : Matrix (Option ι) (Option ι) ℚ) : ℂ :=
  ∑ x ∈ paddedBox P, ∑ y ∈ paddedBox Q, bilinear (M.map Int.fract) x y

theorem query_eq (P Q : ι → AP) (M : Matrix (Option ι) (Option ι) ℚ) :
    query P Q M = ∑ k ∈ box P, ∑ l ∈ box Q, bilinear M (appendOne k) (appendOne l) := by
  rw [query, sum_pad]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_pad]
  exact sum_congr rfl fun _ _ => bilinear_fract _ _ _

omit [Fintype ι] [DecidableEq ι] in
theorem reduced_entries (M : Matrix (Option ι) (Option ι) ℚ) (i j : Option ι) :
    0 ≤ M.map Int.fract i j ∧ M.map Int.fract i j < 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

end Correlation.Polar
end
