import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Recovering an arbitrary complex phase along a chain of correlations

No relative precision is required on the final target, which may vanish.
The assumptions on the intermediate references are second-moment bounds.
-/
namespace Correlation.Chain
set_option autoImplicit false
open Finset
open scoped ComplexConjugate

variable {ε : ℝ}

private theorem near_one {x y : ℂ} (e : 0 ≤ ε) (lower : 3/4 ≤ ‖x‖)
    (error : ‖y-x‖ ≤ ε) : ‖y/x - 1‖ ≤ 4*ε/3 := by
  have hx : 0 < ‖x‖ := by linarith
  rw [div_sub_one (norm_ne_zero_iff.mp hx.ne'),norm_div]
  exact (div_le_iff₀ hx).mpr (by nlinarith [mul_nonneg e (sub_nonneg.mpr lower)])

private theorem near_norm (x : ℂ) : ‖x‖ ≤ ‖x-1‖+1 := by
  simpa only [norm_one] using (sub_le_iff_le_add.mp (norm_sub_norm_le x 1))

theorem ratio {x y u v : ℂ} (e : 0 ≤ ε) (small : ε ≤ 1/8)
    (lx : 3/4 ≤ ‖x‖) (ly : 3/4 ≤ ‖y‖)
    (ex : ‖u-x‖ ≤ ε) (ey : ‖v-y‖ ≤ ε) :
    v ≠ 0 ∧ ‖(u/v)/(x/y)-1‖ ≤ 4*ε := by
  have a := near_one e lx ex
  have b := near_one e ly ey
  have h : 1-4*ε/3 ≤ ‖v/y‖ := by
    have p := norm_sub_norm_le (1:ℂ) (v/y)
    rw [norm_one,norm_sub_rev] at p
    linarith
  have hpos : 0 < ‖v/y‖ := by linarith
  have nz := norm_ne_zero_iff.mp hpos.ne'
  refine ⟨fun z => nz (by rw [z,zero_div]),?_⟩
  rw [div_div_div_comm,div_sub_one nz,norm_div]
  apply (div_le_iff₀ hpos).mpr
  calc
    _ = ‖(u/x-1) - (v/y-1)‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ _ := norm_sub_le _ _
    _ ≤ 4*ε*‖v/y‖ := by nlinarith [mul_nonneg e (sub_nonneg.mpr h)]

theorem product_bound (q : ℕ → ℂ) (n : ℕ) (e : 0 ≤ ε)
    (small : 8*(n:ℝ)*ε ≤ 1)
    (h : ∀ i < n, ‖q i - 1‖ ≤ 4*ε) :
    ‖(∏ i ∈ range n, q i) - 1‖ ≤ 8*(n:ℝ)*ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at small ⊢
    have step := ih (by linarith) (fun i hi => h i (by omega))
    let P := ∏ i ∈ range n, q i
    have hp : ‖P‖ ≤ 2 := by
      have := near_norm P
      change ‖P-1‖ ≤ _ at step
      linarith
    have last := h n (by omega)
    rw [prod_range_succ]
    change ‖P*q n-1‖ ≤ _
    rw [show P*q n-1=P*(q n-1)+(P-1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    have u := mul_le_mul hp last (norm_nonneg _) (by norm_num)
    linarith

noncomputable def cross (S : ℕ → ℂ) (i : ℕ) := S (i+1)*conj (S i)
noncomputable def energy (S : ℕ → ℂ) (i : ℕ) := S (i+1)*conj (S (i+1))
noncomputable def ratios (C D : ℕ → ℂ) (n : ℕ) :=
  ∏ i ∈ range n, C i/D i

theorem telescope (S : ℕ → ℂ) (start : S 0 = 1) (n : ℕ)
    (nz : ∀ i ≤ n, S i ≠ 0) :
    ratios (cross S) (energy S) n * conj (S n) = 1 := by
  induction n with
  | zero => simp [ratios,start]
  | succ n ih =>
    have h := nz (n+1) (by omega)
    have hc : conj (S (n+1)) ≠ 0 := by simpa
    have rat : cross S n / energy S n * conj (S (n+1)) = conj (S n) := by
      unfold cross energy
      rw [mul_div_mul_left _ _ h,div_mul_cancel₀ _ hc]
    simp only [ratios,prod_range_succ] at ih ⊢
    rw [mul_assoc,rat]
    exact ih (fun i hi => nz i (by omega))

theorem recover_exact (S : ℕ → ℂ) (start : S 0 = 1) (n : ℕ)
    (nz : ∀ i ≤ n, S i ≠ 0) :
    cross S n * ratios (cross S) (energy S) n = S (n+1) := by
  rw [cross,mul_assoc,mul_comm (conj (S n)),telescope S start n nz,mul_one]

theorem recover (S C D : ℕ → ℂ) (start : S 0 = 1) (n : ℕ)
    (ref : ∀ i ≤ n, 3/4 ≤ ‖S i‖^2)
    (e : 0 ≤ ε) (small : 8*((n:ℝ)+1)*ε ≤ 1)
    (hc : ∀ i ≤ n, ‖C i - cross S i‖ ≤ ε)
    (hd : ∀ i < n, ‖D i - energy S i‖ ≤ ε) :
    (∀ i < n, D i ≠ 0) ∧
    ‖C n * ratios C D n - S (n+1)‖ ≤ (4+8*(n:ℝ)*‖S (n+1)‖)*ε := by
  have small' : ε ≤ 1/8 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) e]
  have sm : 8*(n:ℝ)*ε ≤ 1 := by linarith
  have nz (i : ℕ) (hi : i ≤ n) : S i ≠ 0 := by
    intro z
    have h := ref i hi
    rw [z,norm_zero] at h
    norm_num at h
  have unit (i : ℕ) (hi : i < n) :
      D i ≠ 0 ∧ ‖(C i/D i)/(cross S i/energy S i)-1‖ ≤ 4*ε := by
    refine ratio e small' ?_ ?_ (hc i hi.le) (hd i hi)
    · rw [cross,norm_mul,Complex.norm_conj]
      have a := ref (i+1) hi
      have b := ref i hi.le
      have u := mul_le_mul a b (by norm_num) (sq_nonneg _)
      have v := mul_nonneg (norm_nonneg (S (i+1))) (norm_nonneg (S i))
      nlinarith
    · rw [energy,norm_mul,Complex.norm_conj,← sq]
      exact ref _ hi
  refine ⟨fun i hi => (unit i hi).1,?_⟩
  let P := ratios (cross S) (energy S) n
  let U := ratios C D n
  have good : ‖U/P - 1‖ ≤ 8*(n:ℝ)*ε := by
    unfold U P ratios
    rw [← prod_div_distrib]
    exact product_bound _ n e sm (fun i hi => (unit i hi).2)
  have ft : P * conj (S n) = 1 := telescope S start n nz
  have pn : P ≠ 0 := by
    intro z
    rw [z,zero_mul] at ft
    exact zero_ne_one ft
  have pu : ‖P‖ ≤ 2 := by
    have h := congrArg norm ft
    rw [norm_mul,norm_one,Complex.norm_conj] at h
    have a : 1/2 ≤ ‖S n‖ := by nlinarith [ref n le_rfl,norm_nonneg (S n)]
    nlinarith [mul_le_mul_of_nonneg_left a (norm_nonneg P)]
  have uu : ‖U‖ ≤ 4 := by
    have a : ‖U/P‖ ≤ 2 := by linarith [near_norm (U/P)]
    have b := mul_le_mul a pu (norm_nonneg P) (by norm_num)
    rw [← norm_mul,div_mul_cancel₀ U pn] at b
    norm_num at b
    exact b
  have ts : cross S n * P = S (n+1) := recover_exact S start n nz
  have identity : C n * U - S (n+1) =
      (C n-cross S n)*U + S (n+1)*(U/P-1) := by
    rw [← ts,mul_assoc (cross S n),mul_sub P,mul_div_cancel₀ _ pn]
    ring
  change ‖C n * U - S (n+1)‖ ≤ _
  rw [identity]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  have a := mul_le_mul (hc n le_rfl) uu (norm_nonneg _) e
  have b := mul_le_mul_of_nonneg_left good (norm_nonneg (S (n+1)))
  linarith

#print axioms recover

end Correlation.Chain
