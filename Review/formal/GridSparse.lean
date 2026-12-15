import Review.formal.GridInterval

/-!
Telescoping the endpoint corrections. The formula for sparse never evaluates
a full grid at any level. Its first term is a single Gaussian and each
transition uses at most 4L additional Gaussians.
-/

namespace ECDLP.Poisson.Scale
open Finset Real
variable (p : Scale)

noncomputable def raw (a B : ℤ) (j : ℕ) (x : ℤ) :=
  gauss p.k (coord a B 1 x) 0 +
  ∑ i ∈ range j, p.edge (2^i) (coord a B (2^i) x)

noncomputable def sparse (a B : ℤ) (j : ℕ) (x : ℤ) := p.raw a B j x / p.k

theorem zero_level (a B x : ℤ) :
    p.raw a B 0 x = grid p.k 1 (coord a B 1 x) := by
  have e : line 1 = {0} := by ext i; simp [line]; omega
  simp [raw,grid,e]

theorem step_error (a : ℤ) {B m : ℤ} (b : 0<B) (h : 0<m) (T : Finset ℤ) :
    ∑ x ∈ T, |grid p.k m (coord a B m x) + p.edge m (coord a B m x) -
                grid p.k (2*m) (coord a B (2*m) x)| ≤
    8*exp (-p.k)*(6*p.k*B+24*m) := by
  simp_rw [coord_double]
  refine (sum_le_sum (fun x _ => p.step h.le (coord a B m x))).trans ?_
  rw [←mul_sum, sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have e := grid_mass p.kp a b (show 0<2*m by omega) T
  simp_rw [coord_double] at e
  push_cast at e
  have k := p.kp
  have u := grid_mass (k:=2*p.k) (by positivity) a b h T
  linarith

theorem telescope (a : ℤ) {B : ℤ} (b : 0<B) (T : Finset ℤ) (j : ℕ) :
    ∑ x ∈ T, |p.raw a B j x - grid p.k (2^j) (coord a B (2^j) x)| ≤
    j * (8 * exp (-p.k) * (6*p.k*B+24*2^j)) := by
  induction j with
  | zero => simp [zero_level]
  | succ j ih =>
    have u := p.step_error a b (show (0:ℤ)<2^j by positivity) T
    push_cast at u
    have e (x : ℤ) : p.raw a B (j+1) x =
        p.raw a B j x + p.edge (2^j) (coord a B (2^j) x) := by
      rw [raw,raw,sum_range_succ,add_assoc]
    have s := add_le_add ih u
    rw [←sum_add_distrib] at s
    refine le_trans ?_ (le_trans s ?_)
    · refine sum_le_sum (fun x _ => ?_)
      rw [e, pow_succ' (2:ℤ)]
      convert abs_add_le
        (p.raw a B j x - grid p.k (2^j) (coord a B (2^j) x))
        (grid p.k (2^j) (coord a B (2^j) x) + p.edge (2^j) (coord a B (2^j) x) -
        grid p.k (2*2^j) (coord a B (2*2^j) x)) using 2
      ring
    · rw [←add_one_mul,Nat.cast_succ]
      gcongr <;> first | omega | norm_num

theorem sparse_error (a : ℤ) {B : ℤ} (b : 0<B) (j : ℕ)
    (fine : 2*p.k^2*B ≤ (2:ℝ)^j) (T : Finset ℤ) :
    ∑ x ∈ T, |indicator a B x - p.sparse a B j x| ≤
    256*((j:ℝ)+1) * ((B:ℝ)+2^j) * exp (-p.k) := by
  have h : (0:ℤ)<2^j := by positivity
  have v := p.fine_error a b h (by push_cast; exact fine) T
  push_cast at v
  have s := add_le_add v (p.telescope a b T j)
  rw [←sum_add_distrib] at s
  apply le_of_mul_le_mul_left _ p.kp
  rw [mul_sum]
  refine le_trans ?_ (le_trans s ?_)
  · apply sum_le_sum
    intro x _
    rw [sparse, ←abs_of_pos p.kp, ←abs_mul,abs_of_pos p.kp,
        mul_sub,mul_div_cancel₀ _ p.kp.ne']
    rw [abs_sub_comm (p.raw a B j x)]
    exact abs_sub_le _ _ _
  · have bp : 0 < (B:ℝ) := by exact_mod_cast b
    have kp := p.kp
    have k1 := p.large
    have u := mul_le_mul_of_nonneg_right (show 1 ≤ p.k by linarith)
      (show 0 ≤ exp (-p.k)*(2:ℝ)^j by positivity)
    have w := mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) j)
    linarith [show 0 ≤ p.k*B*exp (-p.k) by positivity,
      show 0 ≤ j*(p.k*B*exp (-p.k)) by positivity,
      show 0 ≤ exp (-p.k)*(2:ℝ)^j by positivity,
      show 0 ≤ j*(exp (-p.k)*(2:ℝ)^j) by positivity]

theorem term_count (j : ℕ) :
    1 + (∑ i ∈ range j, (band (2^i) p.L).card) ≤ 1 + j*(4*p.L.toNat) := by
  apply Nat.add_le_add_left
  exact (sum_le_sum (fun i _ => band_card _ _)).trans (by simp)

end ECDLP.Poisson.Scale
