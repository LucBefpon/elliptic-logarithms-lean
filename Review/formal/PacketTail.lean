import Review.formal.GaussBounds
import Review.formal.GridPrecision
import Mathlib.Algebra.Order.Round

/-!
Truncation after unimodular reindexing. A bound on each squared primal
column suffices. The region to enumerate is an ordinary Cartesian product
centered at integer floors. All bounds below are independent of the center.
-/

noncomputable section
namespace ECDLP.Gauss.Packet
open Finset Matrix Poisson
open scoped Real Matrix

def tax (d : ℕ) := d*(4+2*d)

def radius (d p : ℕ) := (p+tax d+1) * (2*(d+1)^2)

def intervalAt (a : ℝ) (r : ℕ) : Finset ℤ := Icc (⌊a⌋ - r) (⌊a⌋ + r)

theorem outside_interval {a : ℝ} {r : ℕ} {x : ℤ} (h : x ∉ intervalAt a r) :
    (r:ℝ) ≤ |(x:ℝ)-a| := by
  rw [intervalAt,mem_Icc] at h
  rw [le_abs]
  by_cases b : x ≤ ⌊a⌋ + r
  · right
    have low : (x:ℝ) < ⌊a⌋ - r := by exact_mod_cast (show x < ⌊a⌋ - r by omega)
    linarith [Int.floor_le a]
  · left
    have up : (⌊a⌋:ℝ) + (r:ℝ) + 1 ≤ x := by exact_mod_cast (show ⌊a⌋ + r + 1 ≤ x by omega)
    linarith [Int.lt_floor_add_one a]

variable {ι : Type} [Fintype ι] [DecidableEq ι] (s : Packet ι)

def cube (p : ℕ) := Fintype.piFinset (fun i => intervalAt (s.a i) (radius (Fintype.card ι) p))

def cut (p : ℕ) : ℂ := ∑ x ∈ s.cube p, s.term x

theorem cube_size (p : ℕ) :
    (s.cube p).card = (2*radius (Fintype.card ι) p+1)^(Fintype.card ι) := by
  have h (a : ℝ) (r : ℕ) : (intervalAt a r).card = 2*r+1 := by
    rw [intervalAt,Int.card_Icc]; omega
  simp [cube,Fintype.card_piFinset,h]

theorem one_dim (ι : Type) [Fintype ι] :
    2*(2*envelope ι+4) ≤ (2:ℝ)^(4+2*Fintype.card ι) := by
  let d := Fintype.card ι
  have e : (d:ℝ)+1 ≤ 2^d := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=d) : d+1 ≤ _)
  have a : ((d:ℝ)+1)^2 ≤ (2^d:ℝ)^2 := by gcongr
  have b : 1 ≤ (2^d:ℝ)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  change 2*(2*(((d:ℝ)+1)^2*2)+4) ≤ (2:ℝ)^(4+2*d)
  rw [pow_add,mul_comm 2 d,pow_mul]
  linarith

theorem mass_budget (T : Finset (ι → ℤ)) :
    ∑ z ∈ T, ∏ i, gauss (2*envelope ι) (s.a i) (z i) ≤ (2:ℝ)^tax (Fintype.card ι) := by
  let U (i : ι) := T.image (fun z => z i)
  have sub : T ⊆ Fintype.piFinset U := by
    intro z hz
    exact Fintype.mem_piFinset.mpr (fun i => mem_image.mpr ⟨z,hz,rfl⟩)
  have ep := envelope_pos ι
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ =>
    prod_nonneg (fun _ _ => (Real.exp_pos _).le))).trans ?_
  change (∑ z ∈ Fintype.piFinset U, ∏ i, gauss (2*envelope ι) (s.a i) (z i)) ≤ _
  rw [←prod_univ_sum U (fun i => gauss (2*envelope ι) (s.a i)),tax,mul_comm (Fintype.card ι),
    pow_mul,←card_univ,←prod_const]
  apply prod_le_prod₀ (fun _ _ => sum_nonneg (fun _ _ => (Real.exp_pos _).le))
  intro i _
  rw [card_univ]
  exact (finite_mass (s:=2*envelope ι) (by positivity) _ _).trans (one_dim ι)

omit [DecidableEq ι] in
theorem dual_size (ι : Type) [Fintype ι] : (Fintype.card ι:ℝ) ≤ envelope ι := by
  unfold envelope
  nlinarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)]

omit [DecidableEq ι] in
theorem radial (dec : s.AxisDecay) (x : ι → ℝ) {k : ℕ} (hk : 1 ≤ k)
    {i : ι} (far : (k:ℝ)*envelope ι ≤ |x i|) :
    (k:ℝ) + π * (∑ i, (x i/(2*envelope ι))^2) ≤
    π * (x ⬝ᵥ s.H.map Complex.re *ᵥ x) := by
  let y := x ⬝ᵥ s.H.map Complex.re *ᵥ x
  have hp := envelope_pos ι
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  have q : (1:ℝ) ≤ envelope ι := by
    unfold envelope
    nlinarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)]
  have lower : (k:ℝ)^2 * envelope ι ≤ y := by
    have a := pow_le_pow_left₀ (by positivity : 0 ≤ (k:ℝ)*envelope ι) far 2
    rw [sq_abs,mul_pow] at a
    apply le_of_mul_le_mul_left _ hp
    have t := a.trans (dec x i)
    unfold y
    linarith
  have ky : (k:ℝ) ≤ y := le_trans (b:=(k:ℝ)^2 * envelope ι)
    (by nlinarith [mul_le_mul_of_nonneg_left q (sq_nonneg (k:ℝ))]) lower
  have py : 0 ≤ y := (Nat.cast_nonneg _).trans ky
  have upper : (∑ i, (x i/(2*envelope ι))^2) ≤ y/4 := by
    simp_rw [div_pow]
    rw [←sum_div,div_le_iff₀ (by positivity)]
    have r := mul_le_mul_of_nonneg_right (dual_size ι) (mul_nonneg hp.le py)
    have u : (∑ i, (x i)^2) ≤ (Fintype.card ι:ℝ)*envelope ι*y := dec.decay x
    linarith
  change _ ≤ π*y
  linarith [mul_le_mul_of_nonneg_left upper Real.pi_pos.le,
    mul_le_mul_of_nonneg_right Real.two_le_pi py]

theorem outside_cube (dec : s.AxisDecay) (p : ℕ) (x : ι → ℤ) (hx : x ∉ s.cube p) :
    ‖s.term x‖ ≤ Real.exp (-((p+tax (Fintype.card ι)+1:ℕ):ℝ)) *
      ∏ i, gauss (2*envelope ι) (s.a i) (x i) := by
  rw [cube,Fintype.mem_piFinset] at hx
  push Not at hx
  obtain ⟨i,hi⟩ := hx
  let k := p+tax (Fintype.card ι)+1
  have far : (k:ℝ)*envelope ι ≤ |s.point x i| := by
    convert outside_interval hi using 1
    unfold k radius envelope
    push_cast
    ring
    rfl
  have e := s.radial dec (s.point x) (k:=k) (by omega) far
  rw [norm_term]
  simp only [gauss,←Real.exp_sum,←Real.exp_add,←mul_sum, Real.exp_le_exp]
  change -π*(s.point x ⬝ᵥ s.H.map Complex.re *ᵥ s.point x) ≤
    -(k:ℝ) + -π*(∑ i, (s.point x i/(2*envelope ι))^2)
  linarith


theorem cut_error (dec : s.AxisDecay) (p : ℕ) :
    ‖s.theta - s.cut p‖ ≤ 1/(2:ℝ)^p := by
  let f (z : ι → ℤ) := if z ∈ s.cube p then s.term z else 0
  let r (z : ι → ℤ) := s.term z - f z
  let k := p+tax (Fintype.card ι)+1
  have hf : HasSum f (s.cut p) := by
    have u : HasSum f (∑ x ∈ s.cube p, f x) :=
      hasSum_sum_of_ne_finset_zero (fun x hx => by simp [f,hx])
    unfold cut
    exact (sum_congr (s₁:=s.cube p) (f:=f) (g:=s.term) rfl
      (fun z hz => by simp [f,hz])) ▸ u
  have tail (x : ι → ℤ) : ‖r x‖ ≤ Real.exp (-(k:ℝ)) *
      ∏ i, gauss (2*envelope ι) (s.a i) (x i) := by
    by_cases h : x ∈ s.cube p
    · simp only [r,f,ite_eq_left h,sub_self,norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (prod_nonneg (fun _ _ => (Real.exp_pos _).le))
    · simpa only [r,f,ite_eq_right h,sub_zero] using s.outside_cube dec p x h
  have bd (T : Finset (ι → ℤ)) : ∑ z ∈ T, ‖r z‖ ≤ 1/(2:ℝ)^p := by
    refine (sum_le_sum (fun z _ => tail z)).trans ?_
    rw [←mul_sum]
    refine (mul_le_mul_of_nonneg_left (s.mass_budget T) (Real.exp_pos _).le).trans ?_
    refine (mul_le_mul_of_nonneg_right (exponential k) (by positivity)).trans ?_
    rw [one_div,inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by unfold k; omega)
  have sr := summable_of_sum_le (f:=fun x => ‖r x‖) (fun _ => norm_nonneg _) bd
  have eq : s.theta - s.cut p = ∑' z, r z := by
    have q := (summable_norm_iff.mp sr).hasSum.add hf
    have d : (fun x => r x + f x) = s.term := by funext x; simp [r]
    rw [d] at q
    rw [theta,q.tsum_eq,add_sub_cancel_right]
  rw [eq]
  exact (norm_tsum_le_tsum_norm sr).trans (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) bd)

end ECDLP.Gauss.Packet
