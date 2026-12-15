import Review.formal.GridStep

/-!
Approximation of a half-open integer interval by a fine grid of Gaussians.
The grid endpoints are half-integers. All error bounds hold over arbitrary
finite sets of lattice samples, including samples outside the interval.
-/
namespace ECDLP.Poisson
open Finset Real

def strip (a B : ℤ) := Ico a (a+B)

noncomputable def indicator (a B x : ℤ) : ℝ := if x ∈ strip a B then 1 else 0

noncomputable def coord (a B m x : ℤ) : ℝ := ((x:ℝ) - ((a:ℝ)-1/2))*m/B

theorem coord_double (a B m x : ℤ) : coord a B (2*m) x = 2*coord a B m x := by
  unfold coord; push_cast; ring

theorem strip_sum (a : ℤ) {B : ℤ} (hB : 0 ≤ B) (T : Finset ℤ) :
    ∑ x ∈ T, indicator a B x ≤ (B:ℝ) := by
  simp only [indicator, ←sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_one]
  refine le_trans (b:=((strip a B).card:ℝ)) (by exact_mod_cast card_le_card inter_subset_right) ?_
  rw [strip,Int.card_Ico,add_sub_cancel_left]
  exact_mod_cast Int.toNat_of_nonneg hB |>.le

theorem swap_gauss {k : ℝ} (a : ℤ) {B m : ℤ} (b : 0 < B) (h : 0 < m) (r x : ℤ) :
    gauss k (coord a B m x) r =
      gauss (k*B/m) ((a:ℝ)-1/2 + r*(B:ℝ)/m) x := by
  change bell _ = bell _
  rw [←bell_even]
  congr 1
  have bn : (B:ℝ) ≠ 0 := by exact_mod_cast b.ne'
  have mn : (m:ℝ) ≠ 0 := by exact_mod_cast h.ne'
  unfold coord
  field_simp
  ring

theorem grid_mass {k : ℝ} (hk : 0<k) (a : ℤ) {B m : ℤ}
    (b : 0<B) (h : 0<m) (T : Finset ℤ) :
    ∑ x ∈ T, grid k m (coord a B m x) ≤ 2*(k*B+4*m) := by
  have hp : (0:ℝ)<B := by exact_mod_cast b
  have hm : (0:ℝ)<m := by exact_mod_cast h
  unfold grid
  rw [sum_comm]
  simp_rw [swap_gauss a b h]
  refine le_trans (sum_le_sum (fun r _ => finite_mass (s:=k*B/m) (by positivity)
    ((a:ℝ)-1/2+r*(B:ℝ)/m) T)) ?_
  rw [sum_const,nsmul_eq_mul,line,Int.card_Ico,sub_zero]
  have e : (m.toNat:ℝ) = m := by exact_mod_cast Int.toNat_of_nonneg h.le
  rw [e]
  exact le_of_eq (by field_simp)

theorem separated (a : ℤ) {B m : ℤ} (b : 0<B) (h : 0<m) (x r : ℤ)
    (opp : (x ∈ strip a B ∧ r ∉ line m) ∨ (x ∉ strip a B ∧ r ∈ line m)) :
    (m:ℝ)/(2*B) ≤ |(r:ℝ)-coord a B m x| := by
  have bp : (0:ℝ)<B := by exact_mod_cast b
  have mp : (0:ℝ)<m := by exact_mod_cast h
  simp only [strip,line,mem_Ico] at opp
  have cases : (a ≤ x ∧ r ≤ 0) ∨ (x+1 ≤ a ∧ 0 ≤ r) ∨
      (a+B ≤ x ∧ r ≤ m) ∨ (x+1 ≤ a+B ∧ m ≤ r) := by omega
  rw [le_abs]
  unfold coord
  rcases cases with ⟨hx,hr⟩|⟨hx,hr⟩|⟨hx,hr⟩|⟨hx,hr⟩
  · right
    have x1 : (a:ℝ) ≤ x := by exact_mod_cast hx
    have r1 : (r:ℝ) ≤ 0 := by exact_mod_cast hr
    field_simp
    nlinarith
  · left
    have x1 : (x:ℝ)+1 ≤ a := by exact_mod_cast hx
    have r1 : (0:ℝ) ≤ r := by exact_mod_cast hr
    field_simp
    nlinarith
  · right
    have x1 : (a:ℝ)+B ≤ x := by exact_mod_cast hx
    have r1 : (r:ℝ) ≤ m := by exact_mod_cast hr
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right x1 mp.le, mul_le_mul_of_nonneg_right r1 bp.le]
  · left
    have x1 : (x:ℝ)+1 ≤ a+B := by exact_mod_cast hx
    have r1 : (m:ℝ) ≤ r := by exact_mod_cast hr
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right x1 mp.le, mul_le_mul_of_nonneg_right r1 bp.le]

namespace Scale
variable (p : Scale)

theorem separated_far (a : ℤ) {B m : ℤ} (b : 0<B) (h : 0<m)
    (fine : 2*p.k^2*B ≤ (m:ℝ)) (x r : ℤ)
    (opp : (x ∈ strip a B ∧ r ∉ line m) ∨ (x ∉ strip a B ∧ r ∈ line m)) :
    p.k ≤ |((r:ℝ)-coord a B m x)/p.k| := by
  have hp : (0:ℝ) < B := by exact_mod_cast b
  rw [abs_div,abs_of_pos p.kp,le_div_iff₀ p.kp]
  apply le_trans _ (separated a b h x r opp)
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem fine_at (a : ℤ) {B m : ℤ} (b : 0<B) (h : 0<m)
    (fine : 2*p.k^2*B ≤ (m:ℝ)) (x : ℤ) :
    |p.k * indicator a B x - grid p.k m (coord a B m x)| ≤
      8*exp (-p.k)*p.k*indicator a B x + exp (-p.k)*grid (2*p.k) m (coord a B m x) := by
  by_cases hx : x ∈ strip a B
  · rw [indicator,ite_eq_left hx,mul_one,mul_one]
    have l : p.k/2 ≤ p.k := by linarith [p.large]
    have e := restricted_grid (a:=coord a B m x) (v:=0) p.large l (line m)
      (fun n hn => by
        have w := pow_le_pow_left₀ p.kp.le (p.separated_far a b h fine x n (.inl ⟨hx,hn⟩)) 2
        simpa using w)
    have g : |1 - grid p.k m (coord a B m x)/p.k| ≤ 8*exp (-p.k) := by
      simpa [bell, grid, gauss, sum_div] using e
    have u := mul_le_mul_of_nonneg_right g p.kp.le
    rw [←abs_of_pos p.kp, ←abs_mul, abs_of_pos p.kp, sub_mul, one_mul,
      div_mul_cancel₀ _ p.kp.ne'] at u
    refine u.trans (le_add_of_nonneg_right ?_)
    exact mul_nonneg (exp_pos _).le (sum_nonneg fun _ _ => (exp_pos _).le)
  · have g : 0 ≤ grid p.k m (coord a B m x) := sum_nonneg fun _ _ => (exp_pos _).le
    rw [indicator,ite_eq_right hx,mul_zero,zero_sub,abs_neg,abs_of_nonneg g,mul_zero,zero_add,
      grid, grid, mul_sum]
    apply sum_le_sum
    intro r hr
    have w := bell_cut_one p.large (p.separated_far a b h fine x r (.inr ⟨hx,hr⟩))
    rw [show ((r:ℝ)-coord a B m x)/p.k/2 = ((r:ℝ)-coord a B m x)/(2*p.k) by ring] at w
    exact w

theorem fine_error (a : ℤ) {B m : ℤ} (b : 0<B) (h : 0<m)
    (fine : 2*p.k^2*B ≤ (m:ℝ)) (T : Finset ℤ) :
    ∑ x ∈ T, |p.k * indicator a B x - grid p.k m (coord a B m x)| ≤
      exp (-p.k) * (12*p.k*B + 8*m) := by
  have kp := p.kp
  refine (sum_le_sum (fun x _ => p.fine_at a b h fine x)).trans ?_
  rw [sum_add_distrib, ←mul_sum, ←mul_sum]
  have e := mul_le_mul_of_nonneg_left (strip_sum a b.le T)
    (show 0 ≤ 8*exp (-p.k)*p.k by positivity)
  have u := mul_le_mul_of_nonneg_left (grid_mass (k:=2*p.k) (by positivity) a b h T)
    (exp_pos (-p.k)).le
  linarith

end Scale
end ECDLP.Poisson
