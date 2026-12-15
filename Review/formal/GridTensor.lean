import Review.formal.Tensor
import Review.formal.GridPrecision

/-!
Absolute approximation of the full sharp box against any bounded twist,
including a rational quadratic phase. The reference box is used only in
the statement and proof.
-/

namespace ECDLP.Poisson
open Finset Real

theorem tensor_margin {d n : ℕ} (h : d ≤ n) :
    (d:ℝ) * ((2:ℝ)^(n+1))^d * (1/2^(guard n)) ≤ 1/2^(n+8) := by
  have h0 : (d:ℝ) ≤ 2^n := by exact_mod_cast (h.trans Nat.lt_two_pow_self.le)
  have hx : n+(n+1)*d+(n+8) ≤ guard n := by
    unfold guard
    nlinarith [Nat.mul_le_mul_left (n+1) h]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ 2^n * ((2:ℝ)^(n+1))^d * 2^(n+8) := by gcongr
    _ = 2^(n+(n+1)*d+(n+8)) := by rw [←pow_mul,←pow_add,←pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hx

variable {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ) (a B : ι → ℤ)

noncomputable def sharp (z : ι → ℤ) := ∏ i, indicator (a i) (B i) (z i)

noncomputable def smooth (z : ι → ℤ) :=
  ∏ i, (scheme n).sparse (a i) (B i) (levels n) (z i)

def box := Fintype.piFinset (fun i => strip (a i) (B i))

theorem sharp_eq (z : ι → ℤ) : sharp a B z = if z ∈ box a B then 1 else 0 := by
  simp [sharp,indicator,box,Fintype.mem_piFinset,prod_boole]

theorem tensor_error (dim : Fintype.card ι ≤ n) (hb : ∀ i, 0 < B i)
    (size : ∀ i, B i ≤ 2^n) (T : Finset (ι → ℤ)) :
    ∑ z ∈ T, |sharp a B z - smooth n a B z| ≤ 1/(2:ℝ)^(n+8) := by
  refine le_trans ?_ (tensor_margin dim)
  apply ECDLP.Tensor.mass (fun i => indicator (a i) (B i))
    (fun i => (scheme n).sparse (a i) (B i) (levels n))
    (one_le_pow₀ (by norm_num)) (by positivity)
  · intro i U
    have nn (x : ℤ) : 0 ≤ indicator (a i) (B i) x := by
      unfold indicator
      split <;> norm_num
    simp_rw [abs_of_nonneg (nn _)]
    have top : (B i:ℝ) ≤ 2^n := by exact_mod_cast size i
    have lo : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    have u : (1:ℝ)/2^(guard n) ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    rw [pow_succ]
    linarith [strip_sum (a i) (hb i).le U]
  · exact fun i T => interval n _ (hb i) (size i) T

theorem twisted (dim : Fintype.card ι ≤ n) (hb : ∀ i, 0<B i)
    (size : ∀ i, B i ≤ 2^n) (F : (ι → ℤ) → ℂ) (hf : ∀ z, ‖F z‖ ≤ 1) :
    Summable (fun z => (smooth n a B z:ℂ) * F z) ∧
      ‖(∑ z ∈ box a B, F z) - ∑' z, (smooth n a B z:ℂ) * F z‖ ≤ 1/(2:ℝ)^(n+8) := by
  let f (z : ι → ℤ) := (sharp a B z:ℂ) * F z
  let g (z : ι → ℤ) := (smooth n a B z:ℂ) * F z
  have hs : HasSum f (∑ z ∈ box a B, F z) := by
    have p : HasSum f (∑ z ∈ box a B, f z) :=
      hasSum_sum_of_ne_finset_zero (fun z hz => by simp [f,sharp_eq,hz])
    rwa [sum_congr (s₁:=box a B) (f:=f) (g:=F) rfl (fun z hz => by simp [f,sharp_eq,hz])] at p
  have bd (T : Finset (ι → ℤ)) : ∑ z ∈ T, ‖f z - g z‖ ≤ 1/(2:ℝ)^(n+8) := by
    refine le_trans (sum_le_sum (fun z _ => ?_)) (tensor_error n a B dim hb size T)
    rw [show f z-g z = ((sharp a B z - smooth n a B z : ℝ):ℂ)*F z by
       simp [f,g,sub_mul], norm_mul, Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf z)
  have sn := summable_of_sum_le (fun _ => norm_nonneg _) bd
  have sg : Summable g := by
    simpa using hs.summable.sub (summable_norm_iff.mp sn)
  refine ⟨sg, ?_⟩
  have diff := hs.sub sg.hasSum
  rw [←diff.tsum_eq]
  exact (norm_tsum_le_tsum_norm sn).trans (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) bd)

end ECDLP.Poisson
