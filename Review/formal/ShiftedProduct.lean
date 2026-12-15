import Review.formal.Interpolation

/-!
Replace a sum in a truncated ring by an ordinary polynomial before doing any
interpolation. This removes logarithms and exponentials of power series.
A shift strictly above the absolute value bound makes every exponent of
every lifted unit positive. At a zero of such a polynomial the entire
evaluation vanishes, with no loss of terms.
-/

namespace ECDLP.Deform
open Finset Polynomial

variable {K R ι α : Type*} [CommRing K] [CommRing R]
variable (S : Finset α) (I : Finset ι) (P : ι → K[X])
    (Q : α → ℕ) (E : ι → α → ℤ) (M : ℕ)

def shift (M : ℕ) (e : ℤ) := ((M:ℤ) + e).toNat

theorem shifted {e : ℤ} (h : |e| < (M:ℤ)) :
    0 < shift M e ∧ shift M e ≤ 2*M ∧ ((shift M e:ℕ):ℤ) = M+e := by
  unfold shift
  have := abs_lt.mp h
  omega

noncomputable def liftPoly : K[X] :=
  ∑ z ∈ S, X^(Q z) * ∏ i ∈ I, (P i)^(shift M (E i z))

theorem degree_bound [Nontrivial K] {h : ℕ}
    (p : ∀ i ∈ I, (P i).natDegree ≤ h)
    (q : ∀ z ∈ S, Q z ≤ M) (e : ∀ i ∈ I, ∀ z ∈ S, |E i z| < (M:ℤ)) :
    (liftPoly S I P Q E M).natDegree ≤ M + I.card * (2*M*h) := by
  refine natDegree_sum_le_of_forall_le _ _ (fun z hz => natDegree_mul_le.trans ?_)
  rw [natDegree_X_pow]
  refine Nat.add_le_add (q _ hz) ((natDegree_prod_le _ _).trans ?_)
  rw [←smul_eq_mul, ←sum_const]
  exact sum_le_sum (fun i hi => natDegree_pow_le.trans
    (Nat.mul_le_mul (shifted _ (e _ hi _ hz)).2.1 (p i hi)))

theorem specialize (φ : K[X] →+* R) (U : ι → Rˣ) (hU : ∀ i ∈ I, φ (P i) = U i)
    (e : ∀ i ∈ I, ∀ z ∈ S, |E i z| < (M:ℤ)) :
    φ (liftPoly S I P Q E M) =
      (∏ i ∈ I, (U i:R)^M) *
      ∑ z ∈ S, (φ X)^(Q z) * ∏ i ∈ I, ((U i)^(E i z) : Rˣ).val := by
  unfold liftPoly
  rw [map_sum,mul_sum]
  apply sum_congr rfl
  intro z hz
  rw [map_mul,map_pow,map_prod,mul_left_comm _ ((φ X)^(Q z)), ←prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro i hi
  rw [map_pow,hU i hi,←Units.val_pow_eq_pow_val,←Units.val_pow_eq_pow_val,
    ←Units.val_mul]
  apply congrArg Units.val
  rw [←zpow_natCast, (shifted _ (e _ hi _ hz)).2.2,zpow_add,zpow_natCast]

theorem restore (φ : K[X] →+* R) (U : ι → Rˣ) (hU : ∀ i ∈ I, φ (P i) = U i)
    (e : ∀ i ∈ I, ∀ z ∈ S, |E i z| < (M:ℤ)) :
    (∏ i ∈ I, (↑((U i)⁻¹):R)^M) * φ (liftPoly S I P Q E M) =
      ∑ z ∈ S, (φ X)^(Q z) * ∏ i ∈ I, ((U i)^(E i z) : Rˣ).val := by
  rw [specialize _ _ _ _ _ _ _ _ hU e, ←mul_assoc, ←prod_mul_distrib]
  simp [←mul_pow]

theorem at_zero {i : ι} (hi : i ∈ I) {s : K} (h : (P i).eval s = 0)
    (e : ∀ i ∈ I, ∀ z ∈ S, |E i z| < (M:ℤ)) :
    (liftPoly S I P Q E M).eval s = 0 := by
  rw [liftPoly,eval_finsetSum]
  refine sum_eq_zero (fun z hz => ?_)
  rw [eval_mul, eval_prod, prod_eq_zero hi, mul_zero]
  rw [eval_pow, h, zero_pow (shifted _ (e _ hi _ hz)).1.ne']

def label (e₀ : ℕ) (l : ι → ℕ) (z : α) : ℕ :=
  e₀ * Q z + ∑ i ∈ I, l i * shift M (E i z)

theorem label_bound (e : ∀ i ∈ I, ∀ z ∈ S, |E i z| < (M:ℤ))
    {e₀ L : ℕ} {l : ι → ℕ} (h0 : e₀ ≤ L) (hl : ∀ i ∈ I, l i ≤ L)
    {z : α} (hz : z ∈ S) (hq : Q z ≤ M) :
    label I Q E M e₀ l z ≤ L*M + I.card * (L*(2*M)) := by
  rw [label, ←smul_eq_mul I.card, ← sum_const]
  exact Nat.add_le_add (Nat.mul_le_mul h0 hq) (sum_le_sum (fun i hi =>
    Nat.mul_le_mul (hl _ hi) (shifted _ (e _ hi _ hz)).2.1))

theorem at_unit {s g : K} {e₀ : ℕ} {l : ι → ℕ}
    (hs : s = g^e₀) (h : ∀ i ∈ I, (P i).eval s = g^(l i)) :
    (liftPoly S I P Q E M).eval s = ∑ z ∈ S, g^(label I Q E M e₀ l z) := by
  rw [liftPoly,eval_finsetSum]
  refine sum_congr rfl (fun z _ => ?_)
  rw [eval_mul, eval_pow, eval_X, eval_prod, label, pow_add, pow_mul, ←Finset.prod_pow_eq_pow_sum]
  conv_lhs => lhs; rw [hs]
  congr 1
  exact prod_congr rfl (fun i hi => by rw [eval_pow,h _ hi,pow_mul])

end ECDLP.Deform
