import Review.formal.CorrPolarMatrix

/-!
The bilinear oracle on the dyadic grid suffices for rational inputs.
At order p = 20R the phase perturbation, the oracle error and final rounding
fit inside a total error of 2^(-2p).
-/
noncomputable section
namespace Correlation.Polar
set_option autoImplicit false
open Finset

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem BoxCap.coordinate {H R : ℕ} {X : κ → Finset ℤ} (h : BoxCap H X)
    (hHR : H ≤ R) {x : Point κ} (hx : x ∈ Fintype.piFinset X) (i : κ) :
    |(x i:ℝ)| ≤ (2:ℝ)^R := by
  obtain ⟨a,b,ha,_,hb,he⟩ := h i
  have hm := Fintype.mem_piFinset.mp hx i
  rw [he, mem_Ico] at hm
  have hl : 0 ≤ (x i:ℝ) := by exact_mod_cast ha.trans hm.1
  have hu : (x i:ℝ) ≤ (2:ℝ)^H := by exact_mod_cast hm.2.le.trans hb
  rw [abs_of_nonneg hl]
  exact hu.trans (pow_le_pow_right₀ (by norm_num) hHR)

theorem rawQuery_truncation {R H : ℕ} (hd : Fintype.card κ ≤ 2^R) (hHR : H ≤ R)
    (X Y : κ → Finset ℤ) (hX : BoxCap H X) (hY : BoxCap H Y)
    (hx : (Fintype.piFinset X).card ≤ 2^R) (hy : (Fintype.piFinset Y).card ≤ 2^R)
    (M : Matrix κ κ ℚ) (n : ℕ) :
    ‖rawQuery X Y M - rawQuery X Y (dyadicMatrix n M)‖ ≤
      (2:ℝ)^(6*R+3) * (1/2:ℝ)^n := by
  let L := (2:ℝ)^R
  let E := 8 * (L^4 * (1/2:ℝ)^n)
  have hL : 0 ≤ L := by unfold L; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hd' : (Fintype.card κ:ℝ) ≤ L := by unfold L; exact_mod_cast hd
  have hx' : ((Fintype.piFinset X).card:ℝ) ≤ L := by unfold L; exact_mod_cast hx
  have hy' : ((Fintype.piFinset Y).card:ℝ) ≤ L := by unfold L; exact_mod_cast hy
  simp only [rawQuery, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _x ∈ Fintype.piFinset X, ∑ _y ∈ Fintype.piFinset Y, E := by
      exact norm_sum_le_of_le _ fun x hx0 => norm_sum_le_of_le _ fun y hy0 =>
        bilinear_error n M x y hL hd' (hX.coordinate hHR hx0) (hY.coordinate hHR hy0)
    _ ≤ (L*L)*E := by
      rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hx' hy' (Nat.cast_nonneg _) hL) hE
    _ = _ := by
      rw [pow_add, show 6*R = R*6 by omega, pow_mul]
      unfold E L
      ring

theorem raw_error_budget {p R : ℕ} (hp : p = 20*R) (hR : 0 < R) :
    (2:ℝ)^(6*R+3) * (1/2:ℝ)^(3*p) +
      ((1/2:ℝ)^(20*(8*p)) + 2*(1/2:ℝ)^(2*p+2)) ≤ (1/2:ℝ)^(2*p) := by
  have he : (2:ℝ)^(6*R+3) * (1/2:ℝ)^(3*p) ≤ (1/2:ℝ)^(2*p+2) := by
    have hi : 6*R+3 + (2*p+2) ≤ 3*p := by omega
    have hb := pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1/2:ℝ) ≤ 1 by norm_num) hi
    refine (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 2^(6*R+3))).trans_eq ?_
    rw [pow_add (1/2:ℝ), ← mul_assoc, ← mul_pow, show (2:ℝ)*(1/2) = 1 by norm_num,
      one_pow, one_mul]
  have ho : (1/2:ℝ)^(20*(8*p)) ≤ (1/2:ℝ)^(2*p+2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  refine (add_le_add he (add_le_add_left ho _)).trans_eq ?_
  rw [pow_add]
  ring

/-- A rational matrix on a pair of integer boxes.  Each box must satisfy
both a coordinate cap and a cardinality cap. -/
theorem rationalBox_error {p R H : ℕ} (hp : p = 20*R) (hR : 0 < R)
    (hd : Fintype.card κ ≤ 2^R) (hHR : H ≤ R) (hn : H*Fintype.card κ ≤ 4*p)
    (O : DyadicOracle κ p) (X Y : κ → Finset ℤ) (hX : BoxCap H X) (hY : BoxCap H Y)
    (hx : (Fintype.piFinset X).card ≤ 2^R) (hy : (Fintype.piFinset Y).card ≤ 2^R)
    (M : Matrix κ κ ℚ) :
    ‖rawQuery X Y M - Window.pairVal (rationalBox p O X Y M)‖ ≤ (1/2:ℝ)^(2*p) := by
  let N := dyadicMatrix (3*p) M
  have hmat := rawQuery_truncation hd hHR X Y hX hY hx hy M (3*p)
  have ho := O.accurate H X Y N hn hX hY (dyadic_grid _ _)
  have hr : ‖Window.pairVal (O.run X Y N) - Window.pairVal (rationalBox p O X Y M)‖ ≤
      2*(1/2:ℝ)^(2*p+2) := by
    rw [norm_sub_rev]
    exact Window.rounded_error _ _
  have hpair := (norm_sub_le_norm_sub_add_norm_sub (rawQuery X Y N)
    (Window.pairVal (O.run X Y N)) (Window.pairVal (rationalBox p O X Y M))).trans
      (add_le_add ho hr)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (rawQuery X Y N) _).trans
    ((add_le_add hmat hpair).trans (raw_error_budget hp hR))

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem paddedInterval_cap {H : ℕ} (hH : 0 < H) (P : ι → AP)
    (hc : ∀ i, (P i).count ≤ (2:ℤ)^H) : BoxCap H (paddedInterval P) := by
  rintro (_|i)
  · have h2 : 2 ≤ (2:ℤ)^H := by
      simpa using pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide) (show 1 ≤ H from hH)
    exact ⟨1,2,by decide, by decide, h2, rfl⟩
  · exact ⟨0,(P i).count,le_rfl,(P i).nonneg,hc i,rfl⟩

theorem padded_card (P : ι → AP) : (paddedBox P).card = (box P).card := by
  simpa using sum_pad P (fun _ => (1:ℕ))

theorem query_is_raw (P Q : ι → AP) (M : Matrix (Option ι) (Option ι) ℚ) :
    query P Q M = rawQuery (paddedInterval P) (paddedInterval Q) M := by
  simp only [query, paddedBox, rawQuery, bilinear_fract]

def rationalQuery (D : ι → Axis) (p : ℕ) (O : DyadicOracle (Option ι) p) : QueryOracle ι :=
  fun r M => Window.pairVal (rationalBox p O
    (paddedInterval (sumAP D r)) (paddedInterval (diffAP D r)) M)

/-- The exact query error hypothesis required by `window_approx_error` follows
from the oracle on the common dyadic grid. The left period cap controls both
the sum and difference boxes because of the scale inequalities in `Axis`. -/
theorem rationalQuery_error (D : ι → Axis) {p R H : ℕ} (hp : p = 20*R) (s : ι → ℕ)
    (hw : ∀ i, (D i).w = ↑(p*s i)) (hS : ∏ i, Window.period p (s i) ≤ 2^R)
    (hcap : ∀ i, Window.period p (s i) ≤ 2^H) (hR : 0 < R) (hd : 4*Fintype.card ι ≤ R)
    (hH : 0 < H) (hHR : H ≤ R) (hn : H*(Fintype.card ι+1) ≤ 4*p)
    (O : DyadicOracle (Option ι) p) :
    ∀ r M, ‖query (sumAP D r) (diffAP D r) M - rationalQuery D p O r M‖ ≤
      (1/2:ℝ)^(2*p) := by
  intro r M
  have hd' : Fintype.card (Option ι) ≤ 2^R := by
    rw [Fintype.card_option]
    have := Nat.lt_two_pow_self (n := R)
    omega
  have hn' : H * Fintype.card (Option ι) ≤ 4*p := by rw [Fintype.card_option]; exact hn
  have hu (i : ι) : 2*(D i).w + 2*(D i).v - 1 ≤ (2:ℤ)^H := by
    have h := window_width_cap D hw hcap i
    rw [Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  have hx := paddedInterval_cap hH (sumAP D r)
    (fun i => ((D i).widths (r i)).1.trans (hu i))
  have hy := paddedInterval_cap hH (diffAP D r)
    (fun i => ((D i).widths (r i)).2.trans (hu i))
  have hvol := (window_volume D hw).trans hS
  have hcX := (padded_card (sumAP D r)).trans_le
    ((box_count D _ (fun i => ((D i).widths (r i)).1)).trans hvol)
  have hcY := (padded_card (diffAP D r)).trans_le
    ((box_count D _ (fun i => ((D i).widths (r i)).2)).trans hvol)
  rw [query_is_raw]
  exact rationalBox_error hp hR hd' hHR hn' O _ _ hx hy hcX hcY M

end Correlation.Polar
end
