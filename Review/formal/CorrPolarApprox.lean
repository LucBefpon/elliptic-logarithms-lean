import Review.formal.CorrPolarCaps

/-!
Numerical stability of the finite correlation formula.  The approximating
coefficient tables need only be accurate on retained modes.  The query
oracle is charged an absolute error for each padded rectangular sum.
-/

noncomputable section
namespace Correlation.Polar
set_option autoImplicit false
open Finset

variable {ι : Type}

abbrev QueryOracle (ι : Type) := Bits ι → Matrix (Option ι) (Option ι) ℚ → ℂ

/-- A coefficient estimate restricted to the retained band of each axis. -/
def CoeffAccurate (S : Modes ι) (f : Masks ι) (ε : ℝ) : Prop :=
  ∀ i k, k ∈ S.band i → ‖S.coeff i k - f i k‖ ≤ ε

theorem scalar_term_error {z w b q : ℂ} {a ε : ℝ} (ha : 0 ≤ a) (he : 0 ≤ ε)
    (hae : a*ε ≤ 1) (hz : ‖z‖ ≤ 1) (hw : ‖z-w‖ ≤ a*ε)
    (hb : ‖b‖ ≤ a^2) (hq : ‖b-q‖ ≤ ε) :
    ‖z*b - w*q‖ ≤ a*ε*a^2 + 2*ε := by
  have hw' : ‖w‖ ≤ 2 :=
    (norm_le_norm_add_norm_sub z w).trans
      ((add_le_add hz (hw.trans hae)).trans (by norm_num))
  calc
    _ = ‖(z-w)*b + w*(b-q)‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul hw hb (norm_nonneg _) (mul_nonneg ha he))
        (mul_le_mul hw' hq (norm_nonneg _) (by norm_num))

theorem budget_algebra {a ε : ℝ} (ha : 2 ≤ a) (he : 0 ≤ ε) :
    a^4 * ε + a^3 * (a*ε*a^2 + 2*ε) ≤ a^10 * ε := by
  have ha1 : 1 ≤ a := by linarith
  have ha2 : 4 ≤ a^4 := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) ha 4
    norm_num at h
    linarith
  have h3 := pow_le_pow_right₀ ha1 (show 3 ≤ 6 by decide)
  have h4 := pow_le_pow_right₀ ha1 (show 4 ≤ 6 by decide)
  calc
    _ = (a^4 + a^6 + 2*a^3)*ε := by ring
    _ ≤ (4*a^6)*ε := mul_le_mul_of_nonneg_right (by linarith) he
    _ ≤ (a^4*a^6)*ε := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha2 (by positivity)) he
    _ = _ := by ring

theorem correlation_budget {p R : ℕ} (hp : p = 20*R) (hR : 0 < R) :
    (2:ℝ)^(4*R) * (1/2:ℝ)^p +
      2^(3*R) * (2^R*(1/2:ℝ)^p*(2^R)^2 + 2*(1/2:ℝ)^p) ≤
      (1/2:ℝ)^(10*R) := by
  have ha : 2 ≤ (2:ℝ)^R := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ R from hR)
  rw [show 4*R = R*4 by omega, show 3*R = R*3 by omega, pow_mul, pow_mul]
  refine (budget_algebra ha (by positivity)).trans_eq ?_
  rw [← pow_mul, show R*10 = 10*R by omega, show p = 10*R + 10*R by omega,
    pow_add, one_div, inv_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

variable [Fintype ι]

theorem paired_norm (f g : Masks ι) (x y : Point ι)
    (hf : ∀ i, ‖f i (x i)‖ ≤ 1) (hg : ∀ i, ‖g i (y i)‖ ≤ 1) :
    ‖paired f g x y‖ ≤ 1 := by
  rw [paired, norm_mul, Complex.norm_conj, productMask, productMask, norm_prod, norm_prod]
  have h1 : (∏ i, ‖f i (x i)‖) ≤ 1 :=
    prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hf i)
  have h2 : (∏ i, ‖g i (y i)‖) ≤ 1 :=
    prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hg i)
  exact (mul_le_mul h1 h2 (prod_nonneg (fun _ _ => norm_nonneg _)) zero_le_one).trans_eq
    (one_mul _)

variable [DecidableEq ι]

def approxQueries (D : ι → Axis) (S T : Modes ι) (A : Matrix ι ι ℚ)
    (α β : ι → ℚ) (c d : ℚ) (f g : Masks ι) (Q : QueryOracle ι) : ℂ :=
  ∑ k ∈ S.tuples, ∑ l ∈ T.tuples, paired f g k l *
    ∑ r : Bits ι, Q r (queryMatrix D r A (α+S.shift k) (β+T.shift l) c d)

def windowApprox (D : ι → Axis) (p : ℕ) (s t B C : ι → ℕ) (A : Matrix ι ι ℚ)
    (α β : ι → ℚ) (c d : ℚ) (f g : Masks ι) (Q : QueryOracle ι) : ℂ :=
  approxQueries D (windowModes p s B (fun i => (D i).a))
    (windowModes p t C (fun i => (D i).b)) A α β c d f g Q

def exactOracle (D : ι → Axis) : QueryOracle ι :=
  fun r M => query (sumAP D r) (diffAP D r) M

theorem windowQueries_exact (D : ι → Axis) (p : ℕ) (s t B C : ι → ℕ)
    (A : Matrix ι ι ℚ) (α β : ι → ℚ) (c d : ℚ) :
    windowQueries D p s t B C A α β c d =
    windowApprox D p s t B C A α β c d
      (windowModes p s B (fun i => (D i).a)).coeff
      (windowModes p t C (fun i => (D i).b)).coeff (exactOracle D) := rfl

theorem sum_perturbation (S T : Modes ι) (F G : Point ι → Point ι → Bits ι → ℂ)
    (E : ℝ) (hE : 0 ≤ E) {R : ℕ}
    (hcount : ((univ : Finset (Bits ι)) ×ˢ (S.tuples ×ˢ T.tuples)).card ≤ 2^(3*R))
    (h : ∀ k ∈ S.tuples, ∀ l ∈ T.tuples, ∀ r, ‖F k l r - G k l r‖ ≤ E) :
    ‖(∑ k ∈ S.tuples, ∑ l ∈ T.tuples, ∑ r, F k l r) -
      ∑ k ∈ S.tuples, ∑ l ∈ T.tuples, ∑ r, G k l r‖ ≤ (2:ℝ)^(3*R)*E := by
  simp only [← sum_sub_distrib]
  calc
    _ ≤ ∑ _k ∈ S.tuples, ∑ _l ∈ T.tuples, ∑ _r : Bits ι, E := by
      exact norm_sum_le_of_le _ fun k hk => norm_sum_le_of_le _ fun l hl =>
        norm_sum_le_of_le _ fun r _ => h k hk l hl r
    _ = (((univ : Finset (Bits ι)) ×ˢ (S.tuples ×ˢ T.tuples)).card : ℝ) * E := by
      simp only [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) hE

theorem approxQueries_error (D : ι → Axis) (S T : Modes ι)
    (A : Matrix ι ι ℚ) (α β : ι → ℚ) (c d : ℚ) (f g : Masks ι) (Q : QueryOracle ι)
    {R : ℕ} {ε : ℝ} (hd : 4*Fintype.card ι ≤ R) (he : 0 ≤ ε) (he1 : ε ≤ 1)
    (hae : (2:ℝ)^R * ε ≤ 1) (hvol : volume D ≤ 2^R)
    (hcount : ((univ : Finset (Bits ι)) ×ˢ (S.tuples ×ˢ T.tuples)).card ≤ 2^(3*R))
    (hS : ∀ i k, ‖S.coeff i k‖ ≤ 1) (hT : ∀ i k, ‖T.coeff i k‖ ≤ 1)
    (hf : CoeffAccurate S f ε) (hg : CoeffAccurate T g ε)
    (hQ : ∀ r M, ‖exactOracle D r M - Q r M‖ ≤ ε) :
    ‖approxQueries D S T A α β c d S.coeff T.coeff (exactOracle D) -
      approxQueries D S T A α β c d f g Q‖ ≤
      (2:ℝ)^(3*R) * (2^R*ε*(2^R)^2 + 2*ε) := by
  simp only [approxQueries, mul_sum]
  refine sum_perturbation S T _ _ _ (by positivity) hcount ?_
  intro k hk l hl r
  have hsk (i : ι) := hS i (k i)
  have htl (i : ι) := hT i (l i)
  have hs := paired_error S.coeff T.coeff f g k l ε he he1 hsk htl
    (fun i => hf i _ (Fintype.mem_piFinset.mp hk i))
    (fun i => hg i _ (Fintype.mem_piFinset.mp hl i))
  let M := queryMatrix D r A (α+S.shift k) (β+T.shift l) c d
  have hb : ‖exactOracle D r M‖ ≤ ((2:ℝ)^R)^2 :=
    (query_norm D r M).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hvol) 2)
  exact scalar_term_error (by positivity) he hae (paired_norm _ _ _ _ hsk htl)
    (hs.trans (factorError_cap hd he)) hb (hQ r M)

theorem window_numeric_error (D : ι → Axis) {p R : ℕ} (hp : 0 < p)
    (s t B C : ι → ℕ) (hw : ∀ i, (D i).w = ↑(p*s i)) (hv : ∀ i, (D i).v = ↑(p*t i))
    (hB : ∀ i, B i ≤ p*s i) (hC : ∀ i, C i ≤ p*t i)
    (hS : ∏ i, Window.period p (s i) ≤ 2^R) (hR : R ≤ p) (hd : 4*Fintype.card ι ≤ R)
    (hcount : 2^Fintype.card ι * (32*p+1)^(2*Fintype.card ι) ≤ 2^(3*R))
    (A : Matrix ι ι ℚ) (α β : ι → ℚ) (c d : ℚ) (f g : Masks ι) (Q : QueryOracle ι)
    (hf : CoeffAccurate (windowModes p s B (fun i => (D i).a)) f ((1/2:ℝ)^p))
    (hg : CoeffAccurate (windowModes p t C (fun i => (D i).b)) g ((1/2:ℝ)^p))
    (hQ : ∀ r M, ‖query (sumAP D r) (diffAP D r) M - Q r M‖ ≤ (1/2:ℝ)^(2*p)) :
    ‖windowQueries D p s t B C A α β c d - windowApprox D p s t B C A α β c d f g Q‖ ≤
      (2:ℝ)^(3*R) * (2^R*(1/2:ℝ)^p*(2^R)^2 + 2*(1/2:ℝ)^p) := by
  let a := fun i => (D i).a
  let b := fun i => (D i).b
  let S := windowModes p s B a
  let T := windowModes p t C b
  have hs (i : ι) := scale_pos (hw i) (D i).pw
  have ht (i : ι) := scale_pos (hv i) (D i).pv
  have hsc (i : ι) (k : ℤ) : ‖S.coeff i k‖ ≤ 1 :=
    window_coeff_norm (s := s) (B := B) a i hp (hs i) (hB i) k
  have htc (i : ι) (l : ℤ) : ‖T.coeff i l‖ ≤ 1 :=
    window_coeff_norm (s := t) (B := C) b i hp (ht i) (hC i) l
  have he : (1/2:ℝ)^p ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hae : (2:ℝ)^R * (1/2:ℝ)^p ≤ 1 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) hR
  have hq : (1/2:ℝ)^(2*p) ≤ (1/2:ℝ)^p := by
    rw [two_mul, pow_add]
    exact mul_le_of_le_one_right (by positivity) he
  have hc := (window_query_count p s t B C a b).trans hcount
  exact approxQueries_error D S T A α β c d f g Q hd (by positivity) he hae
    ((window_volume D hw).trans hS) hc hsc htc hf hg (fun r M => (hQ r M).trans hq)

/-- Total absolute correlation error for the order `p = 20*R`.  No numerical
assumption is needed at frequencies outside the two retained bands. -/
theorem window_approx_error (D : ι → Axis) {p R : ℕ} (hp : p = 20*R)
    (s t B C : ι → ℕ) (hw : ∀ i, (D i).w = ↑(p*s i)) (hv : ∀ i, (D i).v = ↑(p*t i))
    (hB : ∀ i, B i ≤ p*s i) (hC : ∀ i, C i ≤ p*t i)
    (hS : ∏ i, Window.period p (s i) ≤ 2^R) (hT : ∏ i, Window.period p (t i) ≤ 2^R)
    (hR : 0 < R) (hd : 4*Fintype.card ι ≤ R)
    (hcount : 2^Fintype.card ι * (32*p+1)^(2*Fintype.card ι) ≤ 2^(3*R))
    (A : Matrix ι ι ℚ) (hA : ∀ i j, A i j = A j i) (α β : ι → ℚ) (c d : ℚ)
    (f g : Masks ι) (Q : QueryOracle ι)
    (hf : CoeffAccurate (windowModes p s B (fun i => (D i).a)) f ((1/2:ℝ)^p))
    (hg : CoeffAccurate (windowModes p t C (fun i => (D i).b)) g ((1/2:ℝ)^p))
    (hQ : ∀ r M, ‖query (sumAP D r) (diffAP D r) M - Q r M‖ ≤ (1/2:ℝ)^(2*p)) :
    ‖corr D (paired (windowMasks p s B (fun i => (D i).a))
        (windowMasks p t C (fun i => (D i).b))) A α β c d -
      windowApprox D p s t B C A α β c d f g Q‖ ≤ (1/2:ℝ)^(10*R) := by
  have hp0 : 0 < p := by omega
  have hrp : R ≤ p := by omega
  have hsynth := window_queries_error_pow D hp0 s t B C hw hv hB hC hS hT hrp hd A hA α β c d
  have hnum := window_numeric_error D hp0 s t B C hw hv hB hC hS hrp hd hcount
    A α β c d f g Q hf hg hQ
  exact (norm_sub_le_norm_sub_add_norm_sub _ (windowQueries D p s t B C A α β c d) _).trans
    ((add_le_add hsynth hnum).trans (correlation_budget hp hR))

end Correlation.Polar
end
