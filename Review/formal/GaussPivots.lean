import Review.formal.GaussFrame
import Mathlib.Tactic.Linarith

/-!
# Integral pivot identities for symplectic Fourier reduction

For a nonsingular lower block Q use the numerator R = P adj(Q).
Then R Q = det(Q) P. Integer arithmetic suffices even when a two-row
pivot passes through a singular intermediate lower block.
-/

namespace ECDLP.Gauss.Frame
open Matrix
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def num (F : Frame ι) : Matrix ι ι ℤ := F.p * F.q.adjugate

theorem num_mul (F : Frame ι) : F.num * F.q = F.q.det • F.p := by
  rw [num, Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, mul_one]

theorem num_mul_row (F : Frame ι) (i : ι) :
    (F.num i) ᵥ* F.q = F.q.det • F.p i :=
  congrArg (fun M : Matrix ι ι ℤ => M i) F.num_mul

theorem num_det (F : Frame ι) (i j : ι) :
    F.num i j = (F.q.updateRow j (F.p i)).det := by
  rw [det_eq_sum_mul_adjugate_row _ j, num, Matrix.mul_apply]
  simp only [adjugate_apply, updateRow_self, updateRow_idem]

variable {F : Frame ι}

theorem Isotropic.num_symm (h : F.Isotropic) (hn : F.q.det ≠ 0) :
    F.numᵀ = F.num := by
  have e : F.q.det • F.numᵀ = F.q.det • F.num := by
    unfold num
    calc
      _ = F.q.adjugateᵀ * (F.pᵀ * F.q) * F.q.adjugate := by
        rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ F.q F.q.adjugate,
          mul_adjugate, Matrix.mul_smul, mul_one]
      _ = F.q.adjugateᵀ * (F.qᵀ * F.p) * F.q.adjugate := by rw [show F.pᵀ * F.q = _ from h]
      _ = _ := by
        rw [← Matrix.mul_assoc, ← transpose_mul, mul_adjugate, transpose_smul,
          transpose_one, Matrix.smul_mul, one_mul, Matrix.smul_mul]
  ext i j
  exact mul_left_cancel₀ hn (congrArg (fun M : Matrix ι ι ℤ => M i j) e)

theorem det_rotate (F : Frame ι) (i : ι) : (F.rotate i).q.det = F.num i i :=
  (F.num_det i i).symm

private theorem vec_change (Q : Matrix ι ι ℤ) (i : ι) (w r : ι → ℤ) :
    r ᵥ* (Q.updateRow i (Q i+w)) = r ᵥ* Q + r i • w := by
  apply sub_eq_iff_eq_add'.mp
  funext j
  simp only [Pi.sub_apply, vecMul, dotProduct, ← Finset.sum_sub_distrib,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [updateRow_self, Pi.add_apply]
    ring
  · intro k _ hki
    rw [updateRow_ne hki, sub_self]
  · simp

private theorem double_row (Q : Matrix ι ι ℤ) {i j : ι} (hij : i ≠ j) (r t : ι → ℤ)
    (hr : r i = 0) (ht : t j = 0) :
    ((Q.updateRow i (r ᵥ* Q)).updateRow j (t ᵥ* Q)).det =
    -(t i * r j) * Q.det := by
  let W := Q.updateRow i (Q i + r ᵥ* Q)
  have dw : W.det = Q.det := by
    unfold W
    rw [det_updateRow_add, updateRow_eq_self, vecMul_eq_sum, det_updateRow_sum, hr,
        zero_smul, add_zero]
  have row : (t-t i • r) ᵥ* W = t ᵥ* Q := by
    unfold W
    rw [vec_change, sub_vecMul, smul_vecMul, Pi.sub_apply, Pi.smul_apply, hr, smul_zero,
      sub_zero, sub_add_cancel]
  have e := det_updateRow_sum W j (t-t i • r)
  rw [← vecMul_eq_sum, row, Pi.sub_apply, Pi.smul_apply, ht, zero_sub, smul_eq_mul,
    smul_eq_mul, dw] at e
  unfold W at e
  rw [updateRow_comm _ hij, det_updateRow_add, updateRow_comm _ hij.symm,
    updateRow_eq_self, updateRow_comm _ hij.symm] at e
  have z : (Q.updateRow j (t ᵥ* Q)).det = 0 := by
    rw [vecMul_eq_sum, det_updateRow_sum, ht, zero_smul]
  rwa [z, zero_add] at e

theorem det_two (h : F.Isotropic) (hn : F.q.det ≠ 0) {i j : ι} (hij : i ≠ j)
    (hi : F.num i i = 0) (hj : F.num j j = 0) :
    F.q.det * ((F.rotate i).rotate j).q.det = -(F.num i j)^2 := by
  have e := double_row F.q hij (F.num i) (F.num j) hi hj
  have sym : F.num j i = F.num i j :=
    congrArg (fun M : Matrix ι ι ℤ => M i j) (h.num_symm hn)
  rw [num_mul_row, num_mul_row, det_updateRow_smul, updateRow_comm _ hij,
    det_updateRow_smul, updateRow_comm _ hij.symm, sym, ← sq] at e
  change F.q.det * (((F.q.updateRow i (F.p i)).updateRow j
    ((F.p.updateRow i (-F.q i)) j)).det) = _
  rw [updateRow_ne hij.symm]
  apply mul_left_cancel₀ hn
  rw [e, mul_comm]

/-- Nearest integer to r/n (ties are resolved by a signed remainder). -/
def nearest (r n : ℤ) : ℤ := (2*r+|n|)/(2*n)

theorem nearest_err (r n : ℤ) (hn : n ≠ 0) :
    2*|r - n*nearest r n| ≤ |n| := by
  have nz : 2*n ≠ 0 := mul_ne_zero (by decide) hn
  have lo := Int.emod_nonneg (2*r+|n|) nz
  have hi := Int.emod_lt_abs (2*r+|n|) nz
  rw [abs_mul, abs_of_pos (by decide : (0:ℤ)<2)] at hi
  have e := Int.emod_add_mul_ediv (2*r+|n|) (2*n)
  rw [← abs_of_pos (by decide : (0:ℤ)<2), ← abs_mul, abs_le]
  unfold nearest
  constructor <;> linarith

def correction (F : Frame ι) : Matrix ι ι ℤ :=
  Matrix.of (fun i j => nearest (F.num i j) F.q.det)

theorem correction_symm (h : F.Isotropic) (hn : F.q.det ≠ 0) :
    F.correctionᵀ = F.correction := by
  ext i j
  have sym : F.num j i = F.num i j :=
    congrArg (fun M : Matrix ι ι ℤ => M i j) (h.num_symm hn)
  simp only [transpose_apply, correction, of_apply, sym]

def center (F : Frame ι) : Frame ι := ⟨F.p-F.correction*F.q, F.q⟩

theorem center_num (F : Frame ι) :
    F.center.num = F.num - F.q.det • F.correction := by
  change (F.p-F.correction*F.q)*F.q.adjugate = _
  rw [Matrix.sub_mul, Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, mul_one]
  rfl

def Centered (F : Frame ι) : Prop :=
  ∀ i j, 2*|F.num i j| ≤ |F.q.det|

theorem center_bound (hn : F.q.det ≠ 0) : F.center.Centered := by
  intro i j
  rw [center_num]
  exact nearest_err _ _ hn

theorem p_zero_of_num_zero (hn : F.q.det ≠ 0) (h : F.num = 0) : F.p = 0 := by
  have v : F.q.det • F.p = 0 := by rw [← num_mul, h, zero_mul]
  ext i j
  exact (mul_eq_zero.mp (show F.q.det * F.p i j = 0 from
    congrArg (fun M : Matrix ι ι ℤ => M i j) v)).resolve_left hn

end ECDLP.Gauss.Frame
