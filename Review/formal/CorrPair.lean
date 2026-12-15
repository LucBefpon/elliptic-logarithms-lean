import Review.formal.CorrSize
import Review.formal.CorrWindowRounding

/-!
# Rational arithmetic for the phase ratios and the final sum
-/
namespace Correlation.Reduction
open Finset Window
open scoped ComplexConjugate
set_option autoImplicit false

abbrev Cq := ℚ × ℚ

def starQ (z : Cq) : Cq := (z.1,-z.2)

def divQ (z w : Cq) : Cq :=
  let h := w.1 * w.1 + w.2 * w.2
  (z.1*w.1/h + z.2*w.2/h, z.2*w.1/h - z.1*w.2/h)

def times : (n : ℕ) → (Fin n → Cq) → Cq
  | 0, _ => (1,0)
  | n+1,f => pairMul (f 0) (times n (fun i => f i.succ))

theorem as_pair (z : Cq) : asComplex z = pairVal z := by
  apply Complex.ext <;> simp [asComplex, pairVal]

theorem starQ_val (z : Cq) : pairVal (starQ z) = conj (pairVal z) := by
  apply Complex.ext <;> simp [starQ, pairVal]

theorem divQ_val (z w : Cq) : pairVal (divQ z w) = pairVal z / pairVal w := by
  apply Complex.ext <;>
    simp [divQ, pairVal, Complex.div_re, Complex.div_im, Complex.normSq_apply]

theorem times_val (n : ℕ) (f : Fin n → Cq) :
    pairVal (times n f) = ∏ i, pairVal (f i) := by
  induction n with
  | zero => apply Complex.ext <;> simp [times,pairVal]
  | succ n ih => rw [times,pairVal_mul,ih,Fin.prod_univ_succ]

theorem pairVal_sum {ι : Type} (s : Finset ι) (f : ι → Cq) :
    pairVal (∑ i ∈ s, f i) = ∑ i ∈ s, pairVal (f i) := by
  apply Complex.ext <;> simp [pairVal, Prod.fst_sum, Prod.snd_sum, Complex.re_sum, Complex.im_sum]

variable {d p L R : ℕ}

noncomputable def targetQ (p L : ℕ) (o : Estimator d) (X : Packet d) : Cq :=
  let F := path p L o X
  pairMul (o (F (L+1)) (F L) 0)
    (times L (fun i => divQ (o (F (i.val+1)) (F i) 0) (o (F (i.val+1)) (F (i.val+1)) 0)))

theorem targetQ_value (p L : ℕ) (o : Estimator d) (X : Packet d) :
    pairVal (targetQ p L o X) = recovered p L o X := by
  simp only [targetQ, pairVal_mul, times_val, divQ_val, recovered, Chain.ratios, prod_range,
    denominators, numerators, as_pair]

def factorQ (p : ℕ) (a : Vec d) (B : Fin d → ℕ) (q : BoxIndex p B) : Cq :=
  ((∏ i, (target p (B i) (a i) (q i)).numerator : ℤ) / (2:ℚ)^(d*p), 0)

theorem factorQ_val (p : ℕ) (a : Vec d) (B : Fin d → ℕ) (q : BoxIndex p B) :
    pairVal (factorQ p a B q) = (boxFactorSigned p B a q : ℂ) := by
  rw [boxFactorSigned_dyadic]
  apply Complex.ext
  · rw [Complex.ofReal_re]
    simp [factorQ, pairVal]
  · rw [Complex.ofReal_im]
    simp [factorQ, pairVal]

noncomputable def algorithm (p L R : ℕ) (o : Estimator d) (a : Vec d) (B : Fin d → ℕ)
    (v : Fin d → ℚ) (c : ℚ) : Cq :=
  ∑ q : BoxIndex p B, pairMul (factorQ p a B q)
    (rounded (10*R) (targetQ p L o (packet p B a v c q)))

theorem rounded_combination (p L R : ℕ) (o : Estimator d) (a : Vec d) (B : Fin d → ℕ)
    (v : Fin d → ℚ) (c : ℚ) (hd : ∀ i, Nat.clog 2 (B i) ≤ L) :
    ‖pairVal (algorithm p L R o a B v c) - combine p L o a B v c‖ ≤
      ((1 + 2 * p * L : ℕ) : ℝ) ^ d * (Twist.tolerance R : ℝ) := by
  rw [algorithm, pairVal_sum, combine, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _ : BoxIndex p B, (Twist.tolerance R : ℝ))
  · refine sum_le_sum fun q _ => ?_
    rw [pairVal_mul, factorQ_val, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      ← targetQ_value]
    refine (mul_le_of_le_one_left (norm_nonneg _) (boxFactorSigned_bound p B a q)).trans ?_
    have he := rounded_error_sharp (10*R) (targetQ p L o (packet p B a v c q))
    rw [one_div_pow] at he
    simpa [Twist.tolerance] using he
  · rw [sum_const, nsmul_eq_mul, card_univ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast boxIndex_bound p hd) (Twist.tolerance_pos R).le

end Correlation.Reduction
