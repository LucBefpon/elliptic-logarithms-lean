import Review.formal.CorrWindowTargets
import Review.formal.CorrWindowPeriodic

/-!
# Finite products of compact masks

The one-dimensional identities in the imported modules give the complete
signed expansion and a reference box for arbitrary dimension. The definitions
include the empty product when the dimension is zero.
-/

noncomputable section
namespace Correlation.Window

set_option autoImplicit false
open Finset

variable {d : ℕ}

/-- One independent choice per coordinate. -/
abbrev BoxIndex (p : ℕ) (B : Fin d → ℕ) := (i : Fin d) → Index p (B i)

theorem boxIndex_card (p : ℕ) (B : Fin d → ℕ) :
    Fintype.card (BoxIndex p B) = ∏ i, (1 + 2 * p * Nat.clog 2 (B i)) := by
  rw [Fintype.card_pi]
  exact prod_congr rfl fun i _ => index_card _ _

theorem boxIndex_bound {L : ℕ} (p : ℕ) {B : Fin d → ℕ} (h : ∀ i, Nat.clog 2 (B i) ≤ L) :
    Fintype.card (BoxIndex p B) ≤ (1 + 2 * p * L) ^ d := by
  rw [boxIndex_card]
  calc
    _ ≤ ∏ _i : Fin d, (1 + 2 * p * L) :=
      prod_le_prod fun i _ => Nat.add_le_add_left (Nat.mul_le_mul_left _ (h i)) _
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

def boxFactorSigned (p : ℕ) (B : Fin d → ℕ) (a : Fin d → ℤ) (q : BoxIndex p B) : ℝ :=
  ∏ i, (target p (B i) (a i) (q i)).factor p

def boxMask (p : ℕ) (B : Fin d → ℕ) (a : Fin d → ℤ) (q : BoxIndex p B) (x : Fin d → ℤ) : ℝ :=
  ∏ i, let t := target p (B i) (a i) (q i)
       mask p t.scale t.length t.origin (x i)

theorem boxFactorSigned_bound (p : ℕ) (B : Fin d → ℕ) (a : Fin d → ℤ) (q : BoxIndex p B) :
    |boxFactorSigned p B a q| ≤ 1 := by
  rw [boxFactorSigned, abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => target_factor _ _

theorem boxFactorSigned_dyadic (p : ℕ) (B : Fin d → ℕ) (a : Fin d → ℤ) (q : BoxIndex p B) :
    boxFactorSigned p B a q =
      ((∏ i, (target p (B i) (a i) (q i)).numerator : ℤ) : ℝ) / 2 ^ (d * p) := by
  simp only [boxFactorSigned, Target.factor, prod_div_distrib, Int.cast_prod, prod_const,
    card_univ, Fintype.card_fin, ← pow_mul, mul_comm p d]

theorem sharp_product (p : ℕ) (B : Fin d → ℕ) (a x : Fin d → ℤ) :
    (∏ i, sharp (B i) (a i) (x i)) =
      ∑ q : BoxIndex p B, boxFactorSigned p B a q * boxMask p B a q x := by
  simp_rw [sharp_targets p]
  rw [Fintype.prod_sum]
  simp only [Target.value, prod_mul_distrib, boxFactorSigned, boxMask]

/-- A signed expansion of a finite sum with any complex multiplier, for example
a quadratic phase. The same finite sampling domain can be used in every term. -/
theorem sharp_weighted_sum (p : ℕ) (B : Fin d → ℕ) (a : Fin d → ℤ)
    (D : Finset (Fin d → ℤ)) (f : (Fin d → ℤ) → ℂ) :
    (∑ x ∈ D, ((∏ i, sharp (B i) (a i) (x i) : ℝ) : ℂ) * f x) =
      ∑ q : BoxIndex p B, (boxFactorSigned p B a q : ℂ) *
        ∑ x ∈ D, (boxMask p B a q x : ℂ) * f x := by
  simp_rw [sharp_product p, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

/-- Reference lengths have an exceptional singleton at scale one. -/
def refLength (p s : ℕ) : ℕ := if s = 1 then 1 else p * s

def refWeight (p : ℕ) (u : Fin d → ℕ) (x : Fin d → ℤ) : ℝ :=
  ∏ i, mask p (u i) (refLength p (u i)) 0 (x i)

def refBox (p : ℕ) (u : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i => Ico 0 (↑(2 * p * u i) : ℤ)

def refPoint (p : ℕ) (u : Fin d → ℕ) : Fin d → ℤ := fun i => ↑(p * (u i - 1))

theorem refBox_mem {p : ℕ} {u : Fin d → ℕ} {x : Fin d → ℤ} :
    x ∈ refBox p u ↔ ∀ i, 0 ≤ x i ∧ x i < (↑(2 * p * u i) : ℤ) := by
  simp only [refBox, Fintype.mem_piFinset, mem_Ico]

theorem refWeight_support {p : ℕ} {u : Fin d → ℕ} {x : Fin d → ℤ} (hp : 0 < p)
    (hx : refWeight p u x ≠ 0) : x ∈ refBox p u := by
  rw [refWeight, prod_ne_zero_iff] at hx
  rw [refBox_mem]
  intro i
  have hlen : refLength p (u i) ≤ p * u i := by
    unfold refLength
    split
    · rename_i h
      rw [h, mul_one]
      omega
    · exact le_rfl
  simpa using mask_compact hlen (hx i (mem_univ i))

theorem refWeight_one {p : ℕ} {u : Fin d → ℕ} (hp : 0 < p) (hu : ∀ i, 0 < u i) :
    refWeight p u (refPoint p u) = 1 :=
  prod_eq_one fun i _ => reference_plateau hp (hu i)

/-- Both geometric hypotheses needed for twist selection, on the concrete
finite box and product weight. -/
theorem reference_box {p : ℕ} {u : Fin d → ℕ} (hp : 0 < p) (hu : ∀ i, 0 < u i) :
    (∀ x ∈ refBox p u, ∀ i, 0 ≤ x i ∧ x i < (↑(2 * p * u i) : ℤ)) ∧
    (∃ x ∈ refBox p u, refWeight p u x = 1) := by
  have he := refWeight_one hp hu
  exact ⟨fun _ h => refBox_mem.mp h, refPoint p u, refWeight_support hp (he ▸ one_ne_zero), he⟩

end Correlation.Window
end
