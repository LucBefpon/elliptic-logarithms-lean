import Review.formal.RationalWord
import Review.formal.Parameters

/-!
# Absolute errors for products and streamed dyadic sums
The precision convention is absolute, including at zero, with eps n = 2⁻ⁿ.
-/
namespace ECDLP.Numerics
set_option autoImplicit false
open DLog.Precision DLog.RationalInput Complex Finset

theorem half_eps (n : ℕ) : eps (n+1) + eps (n+1) = eps n := by
  simpa [two_mul] using (scale_eps (i:=1) (k:=n) (j:=n+1) (by omega))

theorem quarter_eps (n : ℕ) : 4*eps (n+2) = eps n := by
  simpa [show (2:ℝ)^2=4 by norm_num] using (scale_eps (i:=2) (k:=n) (j:=n+2) (by omega))

theorem compose {x y z : ℂ} {n : ℕ}
    (a : ‖x-y‖ ≤ eps (n+1)) (b : ‖y-z‖ ≤ eps (n+1)) : ‖x-z‖ ≤ eps n :=
  (norm_sub_le_norm_sub_add_norm_sub x y z).trans
    ((add_le_add a b).trans_eq (half_eps n))

theorem product {x y u v : ℂ} {a b n t : ℕ} (hx : ‖x‖ ≤ (2:ℝ)^a) (hy : ‖y‖ ≤ (2:ℝ)^b)
    (ex : ‖x-u‖ ≤ eps t) (ey : ‖y-v‖ ≤ eps t)
    (p : a+n+2 ≤ t) (q : b+n+2 ≤ t) :
    ‖x*y - u*v‖ ≤ eps n := by
  have bound : ‖v‖ ≤ 2*(2:ℝ)^b := by
    have h := norm_sub_le_norm_sub_add_norm_sub v y 0
    rw [sub_zero,sub_zero,norm_sub_rev v y] at h
    linarith [eps_le_one t,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=b)]
  apply (mul_error hx bound ex ey).trans
  have h := scale_eps_le (i:=a) (j:=t) (k:=n+2) (by omega)
  have k := scale_eps_le (i:=b) (j:=t) (k:=n+2) (by omega)
  linarith [quarter_eps n,eps_pos (n+2)]

theorem small_product {x y u v : ℂ} {n : ℕ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (ex : ‖x-u‖ ≤ eps (n+2)) (ey : ‖y-v‖ ≤ eps (n+2)) :
    ‖x*y - u*v‖ ≤ eps n :=
  product (a:=0) (b:=0) (by simpa) (by simpa) ex ey (by omega) (by omega)

theorem loss {a t n : ℕ} {x y : ℂ} (h : ‖x‖ ≤ (2:ℝ)^a) (e : ‖y‖ ≤ eps t)
    (q : a+n ≤ t) : ‖x*y‖ ≤ eps n := by
  rw [norm_mul]
  exact (mul_le_mul h e (norm_nonneg _) (by positivity)).trans (scale_eps_le q)

theorem unit_mul {x y : ℂ} (h : ‖x‖ ≤ 1) (e : ‖y‖ ≤ 1) : ‖x*y‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) e).trans h

theorem power_bound (m : ℕ) : (m:ℝ) ≤ (2:ℝ)^(Parameters.bits m) := by
  exact_mod_cast (Nat.le_succ _).trans (Parameters.floor m)

theorem mono {m n : ℕ} {z : ℂ} (e : ‖z‖ ≤ eps m) (h : n ≤ m) :
    ‖z‖ ≤ eps n := e.trans (eps_anti h)

theorem unit_prod {D : Type} [Fintype D] {x y : D → ℂ} {n : ℕ}
    (h : ∀ i, ‖x i‖ ≤ 1)
    (e : ∀ i, ‖x i-y i‖ ≤ eps (n+2*Fintype.card D)) :
    ‖(∏ i, x i) - ∏ i, y i‖ ≤ eps n := by
  classical
  suffices u : ∀ (s : Finset D) (r : ℕ), r+2*s.card ≤ n+2*Fintype.card D →
      ‖(∏ i ∈ s, x i) - ∏ i ∈ s, y i‖ ≤ eps r from u _ _ (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => intro r _;simp [(eps_pos r).le]
  | @insert i s hi ih =>
    intro r hr
    rw [card_insert_of_notMem hi] at hr
    rw [prod_insert hi,prod_insert hi]
    have p : ‖∏ i ∈ s, x i‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => h j)
    exact small_product (h i) p (mono (e i) (by omega)) (ih _ (by omega))

end ECDLP.Numerics
