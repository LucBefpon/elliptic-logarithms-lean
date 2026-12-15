import Review.formal.MaskBox

/-!
# Matrix rank cost of a rectangular character expansion

Each summand admits a rank factorization indexed by choices of the
near-boundary row coordinates. We use a finite sum of those factorizations
and average the intermediate dimension over the center.
-/

noncomputable section
namespace ECDLP.Mask
open Finset Matrix
open scoped Classical

variable {D T : Type} {B h : ℕ} [Fintype D] [DecidableEq D]

namespace Atom
variable [NeZero h]

def rowPart (a : Atom D B) (x : Cube D B) (u : Cube D h) (z : ↥(a.keys h x)) : ℂ :=
  if a.key x u = z then a.char x (castVec u) else 0

def colPart (a : Atom D B) (x : Cube D B) (z : ↥(a.keys h x)) (v : Cube D h) : ℂ :=
  if a.inside (shift x z.val v) then a.coeff x * a.char x (castVec x - castVec v) else 0

theorem split_value (a : Atom D B) (x : Cube D B) (u v : Cube D h) :
    ∑ z : ↥(a.keys h x), a.rowPart x u z * a.colPart x z v = a.value x (shift x u v) := by
  simp only [rowPart, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  rw [colPart, value, a.inside_key x u v]
  split
  · rw [show shift x u v = castVec u + (castVec x - castVec v) by unfold shift; abel,
        a.add]
    ring
  · rw [mul_zero]

end Atom

variable [Fintype T] (A : T → Atom D B)

omit [Fintype D] [DecidableEq D] in
def total (x : Cube D B) (y : D → ℤ) : ℂ := ∑ t, (A t).value x y

def table (h : ℕ) (x : Cube D B) : Matrix (Cube D h) (Cube D h) ℂ :=
  Matrix.of fun u v => total A x (shift x u v)

theorem table_rank (h : ℕ) [NeZero h] (x : Cube D B) :
    (table A h x).rank ≤ ∑ t, #((A t).keys h x) := by
  let Z := Σ t, ↥((A t).keys h x)
  let L : Matrix (Cube D h) Z ℂ := Matrix.of fun u z => (A z.1).rowPart x u z.2
  let R : Matrix Z (Cube D h) ℂ := Matrix.of fun z v => (A z.1).colPart x z.2 v
  have eq : table A h x = L * R := by
    ext u v
    simp only [table, total, Matrix.of_apply, Matrix.mul_apply, L, R, Z, Fintype.sum_sigma,
      Atom.split_value]
  rw [eq]
  refine (Matrix.rank_mul_le_left L R).trans ((Matrix.rank_le_card_width L).trans ?_)
  simp [Z, Fintype.card_sigma]

theorem aggregate_rank (h : ℕ) [NeZero h] :
    ∑ x : Cube D B, (table A h x).rank ≤ Fintype.card T * (B+4*h^2)^Fintype.card D := by
  refine (sum_le_sum fun x _ => table_rank A h x).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun t _ => (A t).keys_cost h).trans ?_
  simp

/-- A rowwise ℓ¹ perturbation smaller than one preserves full rank. -/
theorem rank_full {J : Type} [Fintype J] [DecidableEq J] (M : Matrix J J ℂ)
    (close : ∀ i, ∑ j, ‖M i j - (if i = j then 1 else 0)‖ < 1) :
    M.rank = Fintype.card J := by
  refine Matrix.rank_of_det_ne_zero ?_
  intro e
  obtain ⟨v, hv, kv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr e
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! all
    exact hv (funext all)
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j => ‖v j‖) ⟨j,mem_univ j⟩
  have pos := (norm_pos_iff.mpr hj).trans_le (hi _ (mem_univ j))
  have eq : ∑ k, (M i k - if i = k then 1 else 0) * v k = -v i := by
    have hz : ∑ k, M i k * v k = 0 := congrFun kv i
    simp [sub_mul, sum_sub_distrib, hz, ite_mul]
  have bad : ‖v i‖ < ‖v i‖ := by
    calc
      _ = ‖∑ k, (M i k - if i = k then 1 else 0) * v k‖ := by rw [eq,norm_neg]
      _ ≤ ∑ k, ‖(M i k - if i = k then 1 else 0) * v k‖ := norm_sum_le _ _
      _ ≤ (∑ k, ‖M i k - if i = k then 1 else 0‖) * ‖v i‖ := by
        rw [sum_mul]
        exact sum_le_sum fun k hk => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hi _ hk) (norm_nonneg _)
      _ < _ := mul_lt_of_lt_one_left pos (close i)
  exact (lt_irrefl _ bad)

end ECDLP.Mask
end
