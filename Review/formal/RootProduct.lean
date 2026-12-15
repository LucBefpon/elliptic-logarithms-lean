import Review.formal.RootApprox

/-!
Only one final square root is needed for an entire Fourier word.
The exact rational product of reciprocal pivots is accompanied by a bit
tracking the branch of the square root. The comparisons at the negative
real axis follow the convention that the argument belongs to (−π,π].
-/

namespace ECDLP.Numerics
open Complex DLog.RationalInput DLog.Exponentials DLog.Precision
open scoped Real

def crossed (a b : Pair) : Bool := decide
  ((0 ≤ a.2 ∧ 0 ≤ b.2 ∧ (mul a b).2 < 0) ∨
    (a.2 < 0 ∧ b.2 < 0 ∧ 0 ≤ (mul a b).2))

theorem crossed_iff (a b : Pair) :
    crossed a b = true ↔
    (0 ≤ (value a).arg ∧ 0 ≤ (value b).arg ∧ (value a*value b).arg < 0) ∨
    ((value a).arg < 0 ∧ (value b).arg < 0 ∧ 0 ≤ (value a*value b).arg) := by
  rw [crossed,decide_eq_true_eq, ←value_mul]
  simp only [← not_le, arg_nonneg_iff, value, Rat.cast_nonneg]

theorem principal_product (a b : Pair) (ha : value a ≠ 0) (hb : 0 < (value b).re) :
    (value a)^(2⁻¹:ℂ)*(value b)^(2⁻¹:ℂ) =
    if crossed a b then -((value (mul a b))^(2⁻¹:ℂ)) else (value (mul a b))^(2⁻¹:ℂ) := by
  have hn : value b ≠ 0 := by intro e; simp [e] at hb
  have hπ : (value b).arg < π :=
    lt_of_le_of_ne (arg_le_pi _) (fun e => (not_lt.mpr hb.le) (arg_eq_pi_iff.mp e).1)
  have u := arg_le_pi (value a)
  have v := neg_pi_lt_arg (value a)
  have w := neg_pi_lt_arg (value b)
  rw [value_mul]
  by_cases high : π < (value a).arg + (value b).arg
  · have cut : crossed a b := by
      rw [crossed_iff,arg_mul_of_pi_lt high]
      left
      constructor <;> [linarith; constructor <;> linarith]
    rw [ite_eq_left cut, mul_cpow_of_pi_lt high,
      show (-2:ℂ)*π*I*2⁻¹ = -(π*I:ℂ) by ring,exp_neg,exp_pi_mul_I]
    simp
  by_cases low : (value a).arg + (value b).arg ≤ -π
  · have cut : crossed a b := by
      rw [crossed_iff,arg_mul_of_le_neg_pi low]
      right
      constructor <;> [linarith; constructor <;> linarith]
    rw [ite_eq_left cut, mul_cpow_of_le_neg_pi low,
      show (2:ℂ)*π*I*2⁻¹ = (π*I:ℂ) by ring,exp_pi_mul_I]
    simp
  have inRange : (value a).arg + (value b).arg ∈ Set.Ioc (-π) π :=
    ⟨lt_of_not_ge low, le_of_not_gt high⟩
  have cut : ¬crossed a b = true := by
    rw [crossed_iff,arg_mul ha hn inRange]
    rintro (⟨h,k,l⟩|⟨h,k,l⟩) <;> linarith
  rw [ite_eq_right cut,mul_cpow inRange]

abbrev Radical := Bool × Pair

def attach (w : Radical) (b : Pair) : Radical :=
  (if crossed w.2 b then !w.1 else w.1, mul w.2 b)

noncomputable def exactRoot (w : Radical) : ℂ :=
  if w.1 then -(value w.2)^(2⁻¹:ℂ) else (value w.2)^(2⁻¹:ℂ)

def approxRoot (w : Radical) (t : ℕ) : Pair :=
  if w.1 then -squareRoot w.2 t else squareRoot w.2 t

theorem value_neg (a : Pair) : value (-a) = -value a := by
  apply Complex.ext <;> simp [value]

theorem approxRoot_error (w : Radical) (t : ℕ) :
    ‖value (approxRoot w t) - exactRoot w‖ ≤ eps t := by
  unfold approxRoot exactRoot
  split
  · rw [value_neg,neg_sub_neg,norm_sub_rev]
    exact complex_error _ _
  · exact complex_error _ _

theorem exact_attach (w : Radical) (b : Pair) (hw : value w.2 ≠ 0) (hb : 0 < (value b).re) :
    exactRoot (attach w b) = exactRoot w * (value b)^(2⁻¹:ℂ) := by
  have e := principal_product _ b hw hb
  simp only [exactRoot,attach]
  rcases w with ⟨tag,z⟩
  cases tag <;> by_cases c : crossed z b = true <;> simp [c] at e ⊢ <;> simp [e]

def foldRoot (l : List Pair) := l.foldl attach (false,(1,0))

theorem fold_exact (l : List Pair) (pos : ∀ b ∈ l, 0 < (value b).re) (w : Radical)
    (nz : value w.2 ≠ 0) : exactRoot (l.foldl attach w) =
      exactRoot w * (l.map (fun b => (value b)^(2⁻¹:ℂ))).prod := by
  induction l generalizing w with
  | nil => simp
  | cons b l ih =>
    have hb := pos b (by simp)
    have ne : value b ≠ 0 := by intro h; simp [h] at hb
    have nb : value (attach w b).2 ≠ 0 := by
      simp only [attach,value_mul]; exact mul_ne_zero nz ne
    rw [List.foldl_cons,ih (fun x hx => pos _ (by simp [hx])) _ nb,exact_attach _ _ nz hb,
      List.map_cons,List.prod_cons,mul_assoc]

theorem approximate_product (l : List Pair) (pos : ∀ b ∈ l, 0 < (value b).re) (t : ℕ) :
    ‖value (approxRoot (foldRoot l) t) -
      (l.map (fun b => (value b)^(2⁻¹:ℂ))).prod‖ ≤ eps t := by
  have h := approxRoot_error (foldRoot l) t
  have one : value (1,0) = 1 := by apply Complex.ext <;> simp [value]
  rw [foldRoot,fold_exact l pos _ (by simp [one])] at h
  simpa [exactRoot,one,foldRoot] using h

end ECDLP.Numerics
