import Review.formal.CorrPolarWindow

/-!
Uniform side caps, query counts and synthesis error for the concrete windows.
The power-of-two specializations expose the elementary inequalities in the
external parameters as explicit assumptions.
-/

noncomputable section
namespace Correlation.Polar
set_option autoImplicit false
open Finset

variable {ι : Type} [Fintype ι]

theorem window_period_cap {p H L R : ℕ} (s e : ι → ℕ) (hs : ∀ i, s i ≤ 2^(e i))
    (he : ∑ i, e i ≤ L) (hp : 16*p ≤ 2^H) (hR : H*Fintype.card ι + L ≤ R) :
    ∏ i, Window.period p (s i) ≤ 2^R := by
  calc
    _ ≤ ∏ i, 2^H * 2^(e i) := prod_le_prod fun i _ => Nat.mul_le_mul hp (hs i)
    _ = 2^(H*Fintype.card ι + ∑ i, e i) := by
      rw [prod_mul_distrib, prod_const, card_univ, prod_pow_eq_pow_sum, ← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) ((Nat.add_le_add_left he _).trans hR)

omit [Fintype ι] in
theorem window_width_cap (D : ι → Axis) {p N : ℕ} {s : ι → ℕ}
    (hw : ∀ i, (D i).w = ↑(p*s i)) (hcap : ∀ i, Window.period p (s i) ≤ N)
    (i : ι) : 2*(D i).w + 2*(D i).v - 1 ≤ (N:ℤ) := by
  have hu : 16*(D i).w ≤ (N:ℤ) := by
    have hc := hcap i
    rw [Window.period, mul_assoc] at hc
    rw [hw]
    exact_mod_cast hc
  have := (D i).vw
  have := (D i).pw
  omega

variable [DecidableEq ι]

theorem padded_cap {N : ℕ} (hN : 2 ≤ N) (P : ι → AP) (hP : ∀ i, (P i).count ≤ (N:ℤ))
    {x : Point (Option ι)} (hx : x ∈ paddedBox P) (i : Option ι) :
    0 ≤ x i ∧ x i < (N:ℤ) := by
  have hi := Fintype.mem_piFinset.mp hx i
  cases i with
  | none =>
    rw [paddedInterval, mem_Ico] at hi
    omega
  | some i =>
    rw [paddedInterval, AP.indices, mem_Ico] at hi
    exact ⟨hi.1, hi.2.trans_le (hP i)⟩

theorem window_padded_cap (D : ι → Axis) {p N : ℕ} {s : ι → ℕ}
    (hw : ∀ i, (D i).w = ↑(p*s i)) (hcap : ∀ i, Window.period p (s i) ≤ N)
    (hN : 2 ≤ N) (r : Bits ι) (x y : Point (Option ι)) (hx : x ∈ paddedBox (sumAP D r))
    (hy : y ∈ paddedBox (diffAP D r)) (j : Option ι) :
    (0 ≤ x j ∧ x j < (N:ℤ)) ∧ (0 ≤ y j ∧ y j < (N:ℤ)) := by
  have hu := window_width_cap D hw hcap
  exact ⟨padded_cap hN _ (fun i => ((D i).widths (r i)).1.trans (hu i)) hx j,
    padded_cap hN _ (fun i => ((D i).widths (r i)).2.trans (hu i)) hy j⟩

theorem window_query_count_pow {p H R : ℕ} (s t B C : ι → ℕ) (a b : Point ι)
    (hp : 32*p+1 ≤ 2^H) (hR : Fintype.card ι + H*(2*Fintype.card ι) ≤ 3*R) :
    ((univ : Finset (Bits ι)) ×ˢ
      ((windowModes p s B a).tuples ×ˢ (windowModes p t C b).tuples)).card ≤ 2^(3*R) := by
  refine (window_query_count p s t B C a b).trans ?_
  have h := Nat.mul_le_mul_left (2^Fintype.card ι)
    (Nat.pow_le_pow_left hp (2*Fintype.card ι))
  rw [← pow_mul, ← pow_add] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) hR)

theorem factorError_cap {d R : ℕ} (h : 4*d ≤ R) {δ : ℝ} (hδ : 0 ≤ δ) :
    factorError d δ ≤ (2:ℝ)^R * δ := by
  refine mul_le_mul_of_nonneg_right ?_ hδ
  have h1 : 2*d * 2^(2*d-1) ≤ (2:ℕ)^R := by
    have h2 := Nat.mul_le_mul_right (2^(2*d-1)) (Nat.lt_two_pow_self (n := 2*d)).le
    rw [← pow_add] at h2
    exact h2.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact_mod_cast h1

theorem window_queries_error_pow (D : ι → Axis) {p R : ℕ} (hp : 0 < p)
    (s t B C : ι → ℕ) (hw : ∀ i, (D i).w = ↑(p*s i)) (hv : ∀ i, (D i).v = ↑(p*t i))
    (hB : ∀ i, B i ≤ p*s i) (hC : ∀ i, C i ≤ p*t i)
    (hS : ∏ i, Window.period p (s i) ≤ 2^R) (hT : ∏ i, Window.period p (t i) ≤ 2^R)
    (hR : R ≤ p) (hd : 4*Fintype.card ι ≤ R)
    (A : Matrix ι ι ℚ) (hA : ∀ i j, A i j = A j i) (α β : ι → ℚ) (c d : ℚ) :
    ‖corr D (paired (windowMasks p s B (fun i => (D i).a))
        (windowMasks p t C (fun i => (D i).b))) A α β c d -
      windowQueries D p s t B C A α β c d‖ ≤ (2:ℝ)^(4*R) * (1/2:ℝ)^p := by
  have he := window_queries_error D hp s t B C hw hv hB hC hS hT
    (Nat.pow_le_pow_right (by decide) hR) A hA α β c d
  push_cast at he
  refine he.trans (le_trans (mul_le_mul_of_nonneg_left
    (factorError_cap hd (by positivity)) (by positivity)) ?_)
  rw [show 4*R = R*4 by omega, pow_mul]
  exact le_of_eq (by ring)

end Correlation.Polar
end
