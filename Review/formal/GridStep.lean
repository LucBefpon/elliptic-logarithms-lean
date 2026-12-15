import Review.formal.GridBand

/-!
A sparse transition on a dyadic grid. The interior cancellation is
approximate, with a summable pointwise error. The exact reference grids
can have exponentially many points. The corrections use only the bands.
-/
namespace ECDLP.Poisson
open Finset Real

noncomputable def grid (k : ℝ) (m : ℤ) (u : ℝ) := ∑ r ∈ line m, gauss k u r

namespace Scale
variable (p : Scale)

noncomputable def delta (m s : ℤ) :=
  (if s ∈ line (2*m) then (1:ℝ) else 0) - ∑ r ∈ localRange m p.L s, p.weight r s

noncomputable def edge (m : ℤ) (u : ℝ) :=
  ∑ s ∈ band m p.L, p.delta m s * gauss p.k (2*u) s

noncomputable def refit (m : ℤ) (u : ℝ) :=
  ∑ r ∈ line m, ∑ s ∈ window p.L r, p.weight r s * gauss p.k (2*u) s

private theorem extend {J T : Finset ℤ} (h : J ⊆ T) (f : ℤ → ℝ) :
    ∑ z ∈ T, (if z ∈ J then f z else 0) = ∑ z ∈ J, f z := by
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr h]

theorem regroup (m : ℤ) (u : ℝ) :
    grid p.k (2*m) (2*u) - p.refit m u =
    ∑ s ∈ domain m p.L, p.delta m s * gauss p.k (2*u) s := by
  have eq : p.refit m u =
      ∑ s ∈ domain m p.L, (∑ r ∈ localRange m p.L s, p.weight r s) *
        gauss p.k (2*u) s := by
    simp_rw [local_eq, sum_filter, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    exact sum_congr rfl (fun _ hr => (extend (window_sub hr) _).symm)
  rw [eq, grid]
  simp_rw [delta,sub_mul,ite_mul,zero_mul,one_mul]
  rw [sum_sub_distrib,extend (fine_sub m p.lp)]

theorem refit_error (m : ℤ) (u : ℝ) :
    |grid p.k m u - p.refit m u| ≤ 8 * exp (-p.k) * grid (2*p.k) m u := by
  rw [grid, refit, grid, ←sum_sub_distrib, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun r _ => p.refine_one r u))

theorem leftover {m : ℤ} (hm : 0 ≤ m) (u : ℝ) :
    |grid p.k (2*m) (2*u) - p.refit m u - p.edge m u| ≤
      8 * exp (-p.k) * grid p.k (2*m) (2*u) := by
  rw [regroup, edge, ←sum_sdiff (band_sub p.L hm), add_sub_cancel_right, grid, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b:=∑ s ∈ domain m p.L \ band m p.L, 8 * exp (-p.k) * gauss p.k (2*u) s)
    (sum_le_sum (fun s h => ?_)) ?_
  · obtain ⟨hd,hb⟩ := mem_sdiff.mp h
    have hs := (interior hd hb).1
    have pos : 0 ≤ gauss p.k (2*u) s := (exp_pos _).le
    rw [abs_mul,abs_of_nonneg pos,delta,ite_eq_left hs]
    exact mul_le_mul_of_nonneg_right (p.refine_interior hd hb) pos
  · exact sum_le_sum_of_subset_of_nonneg (fun s h =>
      (interior (mem_sdiff.mp h).1 (mem_sdiff.mp h).2).1)
      (fun _ _ _ => mul_nonneg (by positivity) (exp_pos _).le)

theorem step {m : ℤ} (hm : 0 ≤ m) (u : ℝ) :
    |grid p.k m u + p.edge m u - grid p.k (2*m) (2*u)| ≤
      8 * exp (-p.k) * (grid (2*p.k) m u + grid p.k (2*m) (2*u)) := by
  have a := abs_sub_le_iff.mp (p.refit_error m u)
  have b := abs_sub_le_iff.mp (p.leftover hm u)
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem delta_bound (m s : ℤ) : |p.delta m s| ≤ 3 := by
  have n : 0 ≤ ∑ r ∈ localRange m p.L s, p.weight r s :=
    sum_nonneg (fun r _ => div_nonneg (bell_pos _).le p.rp.le)
  have u : (∑ r ∈ localRange m p.L s, p.weight r s) ≤ 2 := by
    unfold weight
    rw [←sum_div,div_le_iff₀ p.rp]
    have l : 4 ≤ p.R := by linarith [p.lower,p.large]
    exact ((grid_summable l ((s:ℝ)/2)).sum_le_tsum _ (fun _ _ => (exp_pos _).le)).trans
      (mass l _)
  unfold delta
  rw [abs_le]
  split <;> constructor <;> linarith

end Scale
end ECDLP.Poisson
