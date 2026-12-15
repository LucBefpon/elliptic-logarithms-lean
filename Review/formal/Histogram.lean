import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

/-!
Integer histogram recovery by streamed Fourier inversion.
The exact sums use complex numbers only in the specification. The algorithm
below consumes integer numerators at a common denominator, adds them, and
performs a single Euclidean division. It suffices that each numerator
approximate the real part to a quarter unit, without any relative accuracy.
-/
namespace ECDLP.Histogram

open Finset Complex
open scoped Real

noncomputable def phase (q : ℕ) (z : ℤ) (a : ℕ) :=
  exp ((a : ℂ) * ((z : ℂ) / q * (2*π*I)))

theorem orthogonal {q : ℕ} (hq : 0 < q) {z : ℤ} (short : z.natAbs < q) :
    ∑ a ∈ range q, phase q z a = if z = 0 then (q : ℂ) else 0 := by
  by_cases e : z=0
  · simp [e, phase]
  rw [ite_eq_right e]
  have qn : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have turn : (2 * π * I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  have nz : exp ((z:ℂ) / q * (2*π*I)) ≠ 1 := by
    intro bad
    obtain ⟨t, ht⟩ := exp_eq_one_iff.mp bad
    have u := (div_eq_iff qn).mp (mul_right_cancel₀ turn ht)
    have eq : z=t*(q:ℤ) := by exact_mod_cast u
    exact e (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d:=(q:ℤ)) ⟨t, by rw [eq,mul_comm]⟩ (by simpa))
  simp only [phase, Complex.exp_nat_mul]
  rw [geom_sum_eq nz, ←Complex.exp_nat_mul, show
    (q:ℂ)*((z:ℂ)/q*(2*π*I)) = (z:ℂ)*(2*π*I) by field_simp,
    Complex.exp_int_mul_two_pi_mul_I,sub_self,zero_div]

variable {α : Type} (S : Finset α) (F : α → ℤ) (label : ℤ) (q : ℕ)

noncomputable def inner (a : ℕ) : ℂ := ∑ x ∈ S, phase q (F x-label) a

def count := (S.filter (fun x => F x=label)).card

theorem exact_average (hq : 0<q) (hr : ∀ x ∈ S, (F x-label).natAbs < q) :
    ∑ a ∈ range q, (inner S F label q a).re = (q:ℝ)*count S F label := by
  have eq : ∑ a ∈ range q, inner S F label q a =
      (q:ℂ) * (count S F label : ℂ) := by
    unfold inner
    rw [sum_comm]
    calc
      _ = ∑ x ∈ S, if F x=label then (q:ℂ) else 0 := by
        refine sum_congr rfl (fun x hx => ?_)
        rw [orthogonal hq (hr _ hx)]
        simp only [sub_eq_zero]
      _ = _ := by rw [←sum_filter, sum_const, nsmul_eq_mul, mul_comm]; rfl
  simpa [Complex.re_sum] using congrArg Complex.re eq

/-- A tail-recursive stream. Only the next index and the running total
are needed between requests. -/
def gather (term : ℕ → ℤ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | n+1, acc => gather term n (acc+term n)

theorem gather_eq (term : ℕ → ℤ) (n : ℕ) (acc : ℤ) :
    gather term n acc = acc + ∑ a ∈ range n, term a := by
  induction n generalizing acc with
  | zero => simp [gather]
  | succ n ih => rw [gather, ih, sum_range_succ]; ring

def extract (q M : ℕ) (term : ℕ → ℤ) : ℤ :=
  (2*gather term q 0 + (M:ℤ)*q)/(2*(M:ℤ)*q)

/-- Uniform absolute accuracy includes a possible half-grid rounding
error in the supplied dyadics. No rounding convention at a tie is needed. -/
theorem recover (hq : 0<q) (hr : ∀ x ∈ S, (F x-label).natAbs < q)
    {M : ℕ} (hm : 0<M) (term : ℕ → ℤ)
    (acc : ∀ a<q, |(term a:ℝ)-(M:ℝ)*(inner S F label q a).re| ≤ (M:ℝ)/4) :
    extract q M term = (count S F label : ℤ) := by
  have total : |(∑ a ∈ range q, (term a:ℝ)) -
      (M:ℝ)*((q:ℝ)*count S F label)| ≤ (q:ℝ)*((M:ℝ)/4) := by
    rw [←exact_average S F label q hq hr, mul_sum, ←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (fun a ha => acc a (mem_range.mp ha))).trans ?_
    simp
  rw [extract, gather_eq, zero_add, Int.ediv_eq_iff_of_pos (by positivity)]
  have lt : (0:ℝ)<M*q := by positivity
  obtain ⟨dn,up⟩ := abs_le.mp total
  constructor
  · apply (Int.cast_le (R:=ℝ)).mp
    push_cast
    linarith
  · apply (Int.cast_lt (R:=ℝ)).mp
    push_cast
    linarith

theorem numerator_bound {M : ℕ} (term : ℕ → ℤ)
    (acc : ∀ a<q, |(term a:ℝ)-(M:ℝ)*(inner S F label q a).re| ≤ (M:ℝ)/4)
    (a : ℕ) (ha : a<q) :
    |term a| ≤ (M:ℤ)*(S.card+1) := by
  have bd : ‖inner S F label q a‖ ≤ (S.card:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have unit (x : α) : ‖phase q (F x-label) a‖ = 1 := by
      rw [phase, norm_exp]
      have eq : (a:ℂ)*(((F x-label:ℤ):ℂ)/q*(2*π*I)) =
          ((a:ℝ)*((F x-label:ℤ):ℝ)/q*(2*π) : ℝ) * I := by push_cast; ring
      rw [eq, Complex.mul_I_re, ofReal_im,neg_zero, Real.exp_zero]
    simp [unit]
  have re := (abs_re_le_norm _).trans bd
  have reb := mul_le_mul_of_nonneg_left re (show (0:ℝ)≤M by positivity)
  rw [←abs_of_nonneg (show (0:ℝ)≤M by positivity), ←abs_mul] at reb
  rw [abs_of_nonneg (show (0:ℝ)≤M by positivity)] at reb
  have u := abs_le.mp (acc a ha)
  have w := abs_le.mp reb
  apply (Int.cast_le (R:=ℝ)).mp
  push_cast
  rw [abs_le]
  constructor <;> linarith [(show (0:ℝ)≤M by positivity)]

theorem accumulation_bound (term : ℕ → ℤ) (B : ℤ)
    (bounded : ∀ a<q, |term a| ≤ B) {t : ℕ} (ht : t≤q) :
    |gather term t 0| ≤ (t:ℤ)*B := by
  rw [gather_eq,zero_add]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum (fun a h => bounded a (lt_of_lt_of_le (mem_range.mp h) ht))).trans
    (by simp)

end ECDLP.Histogram
