import Review.formal.CorrPolarBounds
import Review.formal.CorrWindow

/-!
The concrete truncated window expansion in the parity boxes. The only
numerical hypotheses in the main bound are caps on the two period products.
The query values and the coefficients themselves are exact in this module.
-/

noncomputable section
namespace Correlation.Polar
set_option autoImplicit false
open Finset
open scoped ComplexConjugate

variable {ι : Type}

def windowMasks (p : ℕ) (s B : ι → ℕ) (a : Point ι) : Masks ι :=
  fun i n => (Window.mask p (s i) (B i) (a i) n : ℂ)

def windowModes (p : ℕ) (s B : ι → ℕ) (a : Point ι) : Modes ι where
  band i := Window.retained (Window.period p (s i)) (16*p)
  freq i k := (k:ℚ) / (Window.period p (s i):ℚ)
  coeff i k := Window.coefficient (Window.period p (s i)) p (s i) (B i) (a i) k

theorem window_character (P : ℕ) (k x : ℤ) :
    character ((k:ℚ) / (P:ℚ) * x) = Window.wave P k x := by
  rw [character, Window.wave]
  congr 1
  push_cast
  ring

theorem window_synth (p : ℕ) (s B : ι → ℕ) (a : Point ι) (i : ι) (x : ℤ) :
    (windowModes p s B a).synth i x = Window.truncated p (s i) (B i) (a i) x := by
  simp only [windowModes, Modes.synth, window_character, Window.truncated]

theorem window_band (p : ℕ) (s B : ι → ℕ) (a : Point ι) (i : ι) :
    ((windowModes p s B a).band i).card = min (Window.period p (s i)) (32*p+1) :=
  Window.truncation_count _ _

theorem window_mask_norm (p : ℕ) (s B : ι → ℕ) (a : Point ι) (i : ι) (x : ℤ) :
    ‖windowMasks p s B a i x‖ ≤ 1 := by
  rw [windowMasks, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Window.mask_mem _ _ _ _ _).1]
  exact (Window.mask_mem _ _ _ _ _).2

theorem window_mask_zero {p : ℕ} {s B : ι → ℕ} {a : Point ι} {i : ι} {w x : ℤ}
    (hw : w = ↑(p*s i)) (hB : B i ≤ p*s i) (hx : x ∉ Ico (a i) (a i + 2*w)) :
    windowMasks p s B a i x = 0 := by
  have h : Window.mask p (s i) (B i) (a i) x = 0 := by
    by_contra hn
    apply hx
    rw [mem_Ico, hw]
    simpa only [mul_assoc, Int.natCast_mul, Nat.cast_ofNat] using Window.mask_compact hB hn
  rw [windowMasks, h, Complex.ofReal_zero]

theorem window_coeff_norm {p : ℕ} {s B : ι → ℕ} (a : Point ι) (i : ι)
    (hp : 0 < p) (hs : 0 < s i) (hB : B i ≤ p*s i) (k : ℤ) :
    ‖(windowModes p s B a).coeff i k‖ ≤ 1 :=
  Window.coefficient_bound (Window.period_pos hp hs) hs
    ((Nat.le_add_left _ _).trans (Window.period_width hB)) p (a i) k

theorem window_periodic_error {p : ℕ} {s B : ι → ℕ} {a : Point ι} {i : ι} {w : ℤ}
    (hp : 0 < p) (hs : 0 < s i) (hw : w = ↑(p*s i)) (hB : B i ≤ p*s i) (x : ℤ) :
    ‖windowMasks p s B a i (residue (a i) w x) - (windowModes p s B a).synth i x‖ ≤
      (Window.period p (s i) : ℝ) * (1/2:ℝ)^p := by
  have hP : (Window.period p (s i):ℤ) = 16*w := by
    rw [hw, Window.period, mul_assoc, Int.natCast_mul, Nat.cast_ofNat]
  have he := Window.periodic_error hp hs hB (a i) x
  rw [Window.synthesis_periodization (Window.period_pos hp hs) (Window.period_width hB),
    hP] at he
  rw [window_synth]
  exact he

theorem scale_pos {p s : ℕ} {w : ℤ} (hw : w = ↑(p*s)) (hw' : 0 < w) : 0 < s := by
  by_contra! h
  rw [show s = 0 by omega, mul_zero, Int.natCast_zero] at hw
  omega

variable [Fintype ι]

theorem period_le_cap {p N : ℕ} {s : ι → ℕ} (hp : 0 < p) (hs : ∀ i, 0 < s i)
    (hN : ∏ i, Window.period p (s i) ≤ N) (i : ι) : Window.period p (s i) ≤ N :=
  (single_le_prod (f := fun j => Window.period p (s j))
    (fun j _ => Window.period_pos hp (hs j)) (mem_univ i)).trans hN

theorem window_volume (D : ι → Axis) {p : ℕ} {s : ι → ℕ}
    (hw : ∀ i, (D i).w = ↑(p*s i)) : volume D ≤ ∏ i, Window.period p (s i) := by
  refine (volume_le D).trans_eq (prod_congr rfl fun i _ => ?_)
  rw [hw, Window.period, mul_assoc, ← Int.toNat_natCast (16*(p*s i))]
  simp only [Int.natCast_mul, Nat.cast_ofNat]

variable [DecidableEq ι]

def windowQueries (D : ι → Axis) (p : ℕ) (s t B C : ι → ℕ)
    (A : Matrix ι ι ℚ) (α β : ι → ℚ) (c d : ℚ) : ℂ :=
  let S := windowModes p s B (fun i => (D i).a)
  let T := windowModes p t C (fun i => (D i).b)
  ∑ k ∈ S.tuples, ∑ l ∈ T.tuples,
    (S.coefficient k * conj (T.coefficient l)) *
      querySum D A (α + S.shift k) (β + T.shift l) c d

theorem window_query_count (p : ℕ) (s t B C : ι → ℕ) (a b : Point ι) :
    ((univ : Finset (Bits ι)) ×ˢ
      ((windowModes p s B a).tuples ×ˢ (windowModes p t C b).tuples)).card ≤
      2^Fintype.card ι * (32*p+1)^(2*Fintype.card ι) :=
  query_count _ _ _ (fun i => (window_band _ _ _ _ i).trans_le (min_le_right _ _))
    (fun i => (window_band _ _ _ _ i).trans_le (min_le_right _ _))

omit [DecidableEq ι] in
theorem window_error_cap {p N : ℕ} (hp : 0 < p) (s B : ι → ℕ) (a w : Point ι)
    (hw : ∀ i, w i = ↑(p*s i)) (hpos : ∀ i, 0 < w i)
    (hB : ∀ i, B i ≤ p*s i) (hS : ∏ i, Window.period p (s i) ≤ N) (i : ι) (x : ℤ) :
    ‖windowMasks p s B a i (residue (a i) (w i) x) - (windowModes p s B a).synth i x‖ ≤
      (N:ℝ)*(1/2:ℝ)^p := by
  have hs (j : ι) := scale_pos (hw j) (hpos j)
  have hcap : (Window.period p (s i) : ℝ) ≤ N := by exact_mod_cast period_le_cap hp hs hS i
  exact (window_periodic_error (s := s) (B := B) (a := a) (i := i) hp (hs i) (hw i)
    (hB i) x).trans (mul_le_mul_of_nonneg_right hcap (by positivity))

/-- Two product caps give a common uniform error for all mask factors,
and the left product already controls the joint rectangle count. -/
theorem window_queries_error (D : ι → Axis) {p N : ℕ} (hp : 0 < p)
    (s t B C : ι → ℕ) (hw : ∀ i, (D i).w = ↑(p*s i)) (hv : ∀ i, (D i).v = ↑(p*t i))
    (hB : ∀ i, B i ≤ p*s i) (hC : ∀ i, C i ≤ p*t i)
    (hS : ∏ i, Window.period p (s i) ≤ N) (hT : ∏ i, Window.period p (t i) ≤ N)
    (hN : N ≤ 2^p) (A : Matrix ι ι ℚ) (hA : ∀ i j, A i j = A j i)
    (α β : ι → ℚ) (c d : ℚ) :
    ‖corr D (paired (windowMasks p s B (fun i => (D i).a))
        (windowMasks p t C (fun i => (D i).b))) A α β c d -
      windowQueries D p s t B C A α β c d‖ ≤
      (N:ℝ)^2 * factorError (Fintype.card ι) ((N:ℝ)*(1/2:ℝ)^p) := by
  let a := fun i => (D i).a
  let b := fun i => (D i).b
  let δ := (N:ℝ)*(1/2:ℝ)^p
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have h1 : δ ≤ 1 := by
    unfold δ
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact_mod_cast hN
  have hf (i : ι) (x : ℤ) : x ∉ (D i).left → windowMasks p s B a i x = 0 :=
    window_mask_zero (s := s) (B := B) (a := a) (i := i) (hw i) (hB i)
  have hg (i : ι) (x : ℤ) : x ∉ (D i).right → windowMasks p t C b i x = 0 :=
    window_mask_zero (s := t) (B := C) (a := b) (i := i) (hv i) (hC i)
  have hleft := window_error_cap hp s B a (fun i => (D i).w) hw (fun i => (D i).pw) hB hS
  have hright := window_error_cap hp t C b (fun i => (D i).v) hv (fun i => (D i).pv) hC hT
  have hvol : (volume D:ℝ) ≤ N := by exact_mod_cast (window_volume D hw).trans hS
  have hr := mask_queries_error D (windowMasks p s B a) (windowMasks p t C b) hf hg
    (window_mask_norm p s B a) (window_mask_norm p t C b)
    (windowModes p s B a) (windowModes p t C b) δ hδ h1 hleft hright A hA α β c d
  have hfactor : 0 ≤ factorError (Fintype.card ι) δ := by unfold factorError; positivity
  exact hr.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hvol 2) hfactor)

end Correlation.Polar
end
