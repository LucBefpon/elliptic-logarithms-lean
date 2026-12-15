import Review.formal.MaskRank

/-!
# Quantitative lower bound for a fixed diagonal mask

Absolute errors over all center-target pairs are summed without normalizing.
We make both the ℓ¹ and the ℓ² guarantees explicit.
-/

noncomputable section
namespace ECDLP.Mask
open Finset Matrix

variable {D T : Type} {B h : ℕ} [Fintype D] [DecidableEq D] [Fintype T]
variable (A : T → Atom D B)

def error (x : Cube D B) (y : D → ℤ) : ℂ :=
  total A x y - if y = castVec x then 1 else 0

def rowError (x : Cube D B) : ℝ :=
  ∑ y : Cube D B, ‖error A x (castVec y)‖

theorem row_bound (x : Cube D B) (u : Cube D h) :
    ∑ v, ‖table A h x u v - (if u = v then 1 else 0)‖ ≤ rowError A x := by
  let f := fun y => ‖error A x y‖
  let s := univ.image (shift x u)
  let t := univ.image (@castVec D B)
  have hz (y : D → ℤ) (off : y ∉ t) : f y = 0 := by
    have out : ¬ ∃ w : Cube D B, castVec w = y := by
      simpa [t] using off
    have neq : y ≠ castVec x := fun e => out ⟨x,e.symm⟩
    have hz' : total A x y = 0 := sum_eq_zero fun j _ => (A j).outside x y out
    simp [f, error, hz', neq]
  calc
    _ = ∑ y ∈ s, f y := by
      rw [show s = univ.image (shift x u) from rfl, sum_image (shift_injective x u).injOn]
      simp [f,error,table,shift_eq]
    _ ≤ ∑ y ∈ s ∪ t, f y := sum_le_sum_of_subset_of_nonneg subset_union_left
      (fun _ _ _ => norm_nonneg _)
    _ = ∑ y ∈ t, f y := (sum_subset subset_union_right (fun y _ hy => hz y hy)).symm
    _ = rowError A x := by
      rw [show t = univ.image (@castVec D B) from rfl, sum_image castVec_injective.injOn]
      rfl

theorem rank_from_row (h : ℕ) (x : Cube D B) :
    (1-rowError A x) * (h:ℝ)^Fintype.card D ≤ (table A h x).rank := by
  by_cases good : rowError A x < 1
  · have e := rank_full (table A h x) (fun i => (row_bound A x i).trans_lt good)
    have p : 0 ≤ rowError A x := sum_nonneg fun _ _ => norm_nonneg _
    rw [e, Fintype.card_fun, Fintype.card_fin]
    push_cast
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      (Nat.cast_nonneg _)

theorem lower_l1 (h : ℕ) [NeZero h] {ε : ℝ}
    (good : ∑ x : Cube D B, rowError A x ≤ ε * (B:ℝ)^Fintype.card D) :
    (1-ε) * (B:ℝ)^Fintype.card D * (h:ℝ)^Fintype.card D ≤
      Fintype.card T * ((B:ℝ)+4*h^2)^Fintype.card D := by
  have c : (Fintype.card (Cube D B) : ℝ) = (B:ℝ)^Fintype.card D := by
    simp [Cube]
  calc
    _ ≤ (∑ x : Cube D B, (1-rowError A x)) * (h:ℝ)^Fintype.card D := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, c]
      linarith
    _ ≤ ∑ x : Cube D B, ((table A h x).rank : ℝ) := by
      rw [sum_mul]
      exact sum_le_sum fun x _ => rank_from_row A h x
    _ ≤ _ := by exact_mod_cast aggregate_rank A h

def residual (p : Cube D B × Cube D B) : ℂ := error A p.1 (castVec p.2)

theorem lower_l2 (h : ℕ) [NeZero h] {ε : ℝ} (hn : 0 ≤ ε)
    (good : ∑ p, ‖residual A p‖^2 ≤ ε^2) :
    (1-ε) * (B:ℝ)^Fintype.card D * (h:ℝ)^Fintype.card D ≤
      Fintype.card T * ((B:ℝ)+4*h^2)^Fintype.card D := by
  apply lower_l1
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun p => ‖residual A p‖) (fun _ => (1:ℝ))
  simp only [mul_one, one_pow, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod,
    Nat.cast_mul] at cs
  have c : (Fintype.card (Cube D B) : ℝ) = (B:ℝ)^Fintype.card D := by
    simp [Cube]
  rw [c] at cs
  have p : (∑ q, ‖residual A q‖)^2 ≤ (ε * (B:ℝ)^Fintype.card D)^2 := by
    apply cs.trans
    rw [mul_pow, sq ((B:ℝ)^Fintype.card D)]
    exact mul_le_mul_of_nonneg_right good (by positivity)
  have p' : ∑ q, ‖residual A q‖ ≤ ε * (B:ℝ)^Fintype.card D := by
    exact le_of_sq_le_sq p (by positivity)
  rw [Fintype.sum_prod_type] at p'
  exact p'

theorem growth {k : ℕ} (hk : 0 < k) (hB : 16*k^2 ≤ B)
    (good : ∑ p, ‖residual A p‖^2 ≤ (1/2:ℝ)^2) :
    k^Fintype.card D ≤ 2*Fintype.card T := by
  have b : 0 < B := by nlinarith
  let _ : NeZero (2*k) := ⟨by omega⟩
  have main := lower_l2 A (2*k) (by norm_num : (0:ℝ) ≤ 1/2) good
  have lim : (B:ℝ) + 4 * (↑(2*k) : ℝ)^2 ≤ (B:ℝ)*2 := by
    have h' : 16*(k:ℝ)^2 ≤ B := by exact_mod_cast hB
    push_cast
    linarith
  have pos : 0 < ((B:ℝ)*2)^Fintype.card D := by positivity
  apply (Nat.cast_le (α:=ℝ)).mp
  apply le_of_mul_le_mul_right _ pos
  calc
    _ = 2 * ((1-1/2) * (B:ℝ)^Fintype.card D * (↑(2*k) : ℝ)^Fintype.card D) := by
      push_cast
      rw [mul_pow, mul_pow]
      ring
    _ ≤ 2 * (Fintype.card T * ((B:ℝ) + 4*(↑(2*k) : ℝ)^2)^Fintype.card D) :=
      mul_le_mul_of_nonneg_left main (by norm_num)
    _ ≤ 2 * (Fintype.card T * ((B:ℝ)*2)^Fintype.card D) := by gcongr
    _ = _ := by push_cast; ring

end ECDLP.Mask
end
