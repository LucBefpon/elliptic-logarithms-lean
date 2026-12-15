import DLog.Elementary
import Mathlib.Tactic

/-!
Principal complex square roots from exact rational coordinates.
Two integer square roots suffice per component, with twice the final
precision for the inner square root. The error bound is absolute and
does not require a lower bound on either component.
-/
namespace ECDLP.Numerics
open DLog.Precision DLog.RationalInput
open scoped Real
abbrev Pair := ℚ × ℚ

def radical (q : ℚ) (n : ℕ) : ℚ :=
  (Nat.sqrt ⌊q*((2:ℚ)^n)^2⌋₊ : ℚ) / (2:ℚ)^n

theorem eps_eq (n : ℕ) : eps n = 1/(2:ℝ)^n := by simp [eps]

theorem sqrt_floor {q : ℚ} (h : 0 ≤ q) :
    ((⌊q⌋₊.sqrt:ℕ):ℝ) ≤ √(q:ℝ) ∧ √(q:ℝ) < ((⌊q⌋₊.sqrt:ℕ):ℝ)+1 := by
  have hq : (0:ℝ) ≤ q := by exact_mod_cast h
  rw [Real.le_sqrt (by positivity) hq, Real.sqrt_lt hq (by positivity)]
  have l : (⌊q⌋₊.sqrt:ℚ)^2 ≤ q :=
    le_trans (b:=(⌊q⌋₊:ℚ)) (by exact_mod_cast (show ⌊q⌋₊.sqrt^2 ≤ ⌊q⌋₊ by
      rw [sq]; exact Nat.sqrt_le _)) (Nat.floor_le h)
  have u : q < (⌊q⌋₊.sqrt + 1:ℚ)^2 := by
    refine (Nat.lt_floor_add_one q).trans_le ?_
    exact_mod_cast (show ⌊q⌋₊+1 ≤ (⌊q⌋₊.sqrt+1)^2 by rw [sq]; exact Nat.lt_succ_sqrt _)
  exact ⟨by exact_mod_cast l,by exact_mod_cast u⟩

theorem radical_error (q : ℚ) (n : ℕ) : |(radical q n:ℝ)-√(q:ℝ)| ≤ eps n := by
  by_cases h : 0 ≤ q
  · have hp : (0:ℝ)<2^n := by positivity
    have e := sqrt_floor (q:=q*((2:ℚ)^n)^2) (by positivity)
    rw [Rat.cast_mul,Rat.cast_pow,Rat.cast_pow,Rat.cast_ofNat,
      Real.sqrt_mul (by exact_mod_cast h), Real.sqrt_sq hp.le] at e
    rw [radical,eps_eq,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat,
      abs_sub_le_iff]
    constructor
    · rw [sub_le_iff_le_add,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
      linarith
    · rw [sub_le_iff_le_add,←add_div,le_div_iff₀ hp]
      linarith
  · have hn : q < 0 := lt_of_not_ge h
    have h' : (q:ℝ) ≤ 0 := by exact_mod_cast hn.le
    rw [Real.sqrt_eq_zero_of_nonpos h',radical,Nat.floor_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg _))]
    simpa using (eps_pos n).le

theorem radical_stability (a b : ℝ) {d : ℝ} (hd : 0 ≤ d) (h : |a-b| ≤ d^2) :
    |√a - √b| ≤ d := by
  have u (x y : ℝ) (he : x-y ≤ d^2) : √x - √y ≤ d := by
    rw [sub_le_iff_le_add,Real.sqrt_le_iff]
    have u : y ≤ (√y)^2 := by
      by_cases hy : 0≤y
      · rw [Real.sq_sqrt hy]
      · exact (le_of_not_ge hy).trans (sq_nonneg _)
    exact ⟨by positivity, by nlinarith [Real.sqrt_nonneg y]⟩
  rw [abs_sub_le_iff] at h ⊢
  exact ⟨u _ _ h.1,u _ _ h.2⟩

def nested (q a : ℚ) (n : ℕ) :=
  radical ((radical q (2*n) + a)/2) n

theorem nested_error (q a : ℚ) (n : ℕ) :
    |(nested q a n:ℝ) - √((√(q:ℝ) + (a:ℝ))/2)| ≤ 2*eps n := by
  have e := radical_error ((radical q (2*n) + a)/2) n
  have f := radical_error q (2*n)
  rw [show eps (2*n) = (eps n)^2 by unfold eps; rw [mul_comm, pow_mul]] at f
  refine (abs_sub_le _ _ _).trans (le_trans (add_le_add e ?_) (by ring_nf; exact le_rfl))
  apply radical_stability _ _ (eps_pos n).le
  push_cast
  rw [abs_sub_le_iff] at f ⊢
  constructor <;> linarith [sq_nonneg (eps n)]

def squareRoot (z : Pair) (t : ℕ) : Pair :=
  let q := z.1^2 + z.2^2
  let r := nested q z.1 (t+2)
  let y := nested q (-z.1) (t+2)
  (r,if z.2 < 0 then -y else y)

theorem complex_error (z : Pair) (t : ℕ) :
    ‖value (squareRoot z t) - (value z)^(2⁻¹:ℂ)‖ ≤ eps t := by
  let q := z.1^2 + z.2^2
  have r := nested_error q z.1 (t+2)
  have m := nested_error q (-z.1) (t+2)
  have norm : ‖value z‖ = √(q:ℝ) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [q,value,sq]
  rw [Rat.cast_neg,←sub_eq_add_neg] at m
  have a : |(value (squareRoot z t)).re - ((value z)^(2⁻¹:ℂ)).re| ≤ 2*eps (t+2) := by
    rw [Complex.cpow_inv_two_re,norm]
    exact r
  have b : |(value (squareRoot z t)).im - ((value z)^(2⁻¹:ℂ)).im| ≤ 2*eps (t+2) := by
    by_cases h : z.2 < 0
    · have h' : (value z).im < 0 := by change (z.2:ℝ) < 0; exact_mod_cast h
      rw [Complex.cpow_inv_two_im_eq_neg_sqrt h',norm]
      simp only [squareRoot,value,ite_eq_left h,Rat.cast_neg,neg_sub_neg]
      rw [abs_sub_comm]
      exact m
    · have h' : 0 ≤ (value z).im := by change 0 ≤ (z.2:ℝ); exact_mod_cast le_of_not_gt h
      rw [Complex.cpow_inv_two_im_eq_sqrt h',norm]
      simp only [squareRoot,value,ite_eq_right h]
      exact m
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  refine (add_le_add a b).trans ?_
  rw [eps,eps,pow_add]
  exact le_of_eq (by ring)

end ECDLP.Numerics
