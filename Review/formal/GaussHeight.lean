import Review.formal.GaussPivots
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Uniform integral height bounds

After centering, every lower block and every row-replacement determinant
arising from Fourier swaps has absolute value at most d! times the previous
absolute lower determinant. This bound restarts from the strictly decreasing
determinants. It does not get iterated to the power d at each step.
-/

namespace ECDLP.Gauss
open Matrix
open scoped Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Move.Small (b : ℕ) (m : Move ι) : Prop :=
  match m with
  | .one _ | .all => True
  | .shear K _ => ∀ i j, |K i j| ≤ (b:ℤ)

namespace Frame

omit [Fintype ι] in
private theorem prod_bound (s : Finset ι) (g : ι → ℤ) (b : ℤ)
    (bound : ∀ i, |g i| ≤ b) : |∏ i ∈ s, g i| ≤ b^s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, abs_mul, pow_succ, mul_comm _ b]
    exact mul_le_mul (bound i) ih (abs_nonneg _) ((abs_nonneg _).trans (bound i))

theorem det_bound (M : Matrix ι ι ℤ) (b : ℤ) (h : ∀ i j, |M i j| ≤ b) :
    |M.det| ≤ (Nat.factorial (Fintype.card ι) : ℤ) * b^(Fintype.card ι) := by
  rw [Matrix.det_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have term (σ : Equiv.Perm ι) :
      |Equiv.Perm.sign σ • ∏ i, M (σ i) i| ≤ b^(Fintype.card ι) := by
    have hprod := prod_bound Finset.univ (fun i => M (σ i) i) b (fun i => h _ _)
    rw [Finset.card_univ] at hprod
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · rw [hs, one_smul]; exact hprod
    · rw [hs, Units.smul_def]
      simpa using hprod
  have e := Finset.sum_le_card_nsmul Finset.univ
    (fun σ : Equiv.Perm ι => |Equiv.Perm.sign σ • ∏ i, M (σ i) i|)
    (b^(Fintype.card ι)) (fun i _ => term i)
  rw [Finset.card_univ, Fintype.card_perm, nsmul_eq_mul] at e
  exact e

/-- Bounded linear combination of Q's rows after common multiplication by det Q. -/
def Row (Q : Matrix ι ι ℤ) (z : ι → ℤ) : Prop :=
  ∃ r : ι → ℤ, (∀ j, |r j| ≤ |Q.det|) ∧ r ᵥ* Q = Q.det • z

theorem Row.neg {Q : Matrix ι ι ℤ} {z : ι → ℤ} (hz : Row Q z) : Row Q (-z) := by
  obtain ⟨r,hr,e⟩ := hz
  refine ⟨-r,fun j => ?_,?_⟩
  · rw [Pi.neg_apply, abs_neg]; exact hr j
  · rw [neg_vecMul, e, smul_neg]

theorem det_row_bound (Q M : Matrix ι ι ℤ) (hn : Q.det ≠ 0)
    (h : ∀ i, Row Q (M i)) :
    |M.det| ≤ (Nat.factorial (Fintype.card ι) : ℤ) * |Q.det| := by
  unfold Row at h
  choose r hr he using h
  let T : Matrix ι ι ℤ := Matrix.of r
  have e : T*Q = Q.det • M := by
    ext i j
    exact congrFun (he i) j
  have de := congrArg Matrix.det e
  rw [det_mul, det_smul] at de
  apply le_of_mul_le_mul_left _ (pow_pos (abs_pos.mpr hn) (Fintype.card ι))
  calc
    _ = |Q.det^(Fintype.card ι) * M.det| := by rw [abs_mul, abs_pow]
    _ = |T.det| * |Q.det| := by rw [← de, abs_mul]
    _ ≤ ((Nat.factorial (Fintype.card ι) : ℤ) * |Q.det|^(Fintype.card ι)) * |Q.det| :=
      mul_le_mul_of_nonneg_right (det_bound T _ hr) (abs_nonneg _)
    _ = _ := by ring

def Rows (F : Frame ι) (Q : Matrix ι ι ℤ) : Prop :=
  ∀ i, Row Q (F.p i) ∧ Row Q (F.q i)

variable {F : Frame ι} {Q : Matrix ι ι ℤ}

theorem Centered.rows (h : F.Centered) : F.Rows F.q := by
  intro i
  refine ⟨⟨F.num i, fun j => ?_, F.num_mul_row i⟩, ?_⟩
  · have := h i j
    linarith [abs_nonneg (F.num i j)]
  · refine ⟨(F.q.det • (1 : Matrix ι ι ℤ)) i, fun j => ?_, ?_⟩
    · simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split
      · simp
      · simp [abs_nonneg]
    · have e : (F.q.det • (1 : Matrix ι ι ℤ)) * F.q = F.q.det • F.q := by
        rw [Matrix.smul_mul, one_mul]
      exact congrArg (fun M : Matrix ι ι ℤ => M i) e

theorem Rows.rotate (h : F.Rows Q) (i : ι) : (F.rotate i).Rows Q := by
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [Frame.rotate, updateRow_self] using
      (show Row Q (-F.q i) ∧ Row Q (F.p i) from ⟨(h i).2.neg,(h i).1⟩)
  · simp only [Frame.rotate, updateRow_ne hj]
    exact h j

theorem Rows.rotations (h : F.Rows Q) (l : List ι) : (F.walk (l.map Move.one)).Rows Q := by
  induction l generalizing F with
  | nil => exact h
  | cons i _ ih => exact ih (h.rotate i)

theorem Rows.num (h : F.Rows Q) (hn : Q.det ≠ 0) (i j : ι) :
    |F.num i j| ≤ (Nat.factorial (Fintype.card ι) : ℤ) * |Q.det| := by
  rw [num_det]
  apply det_row_bound Q _ hn
  intro k
  by_cases e : k = j
  · subst k; rw [updateRow_self]; exact (h i).1
  · rw [updateRow_ne e]; exact (h k).2

theorem nearest_bound (r n : ℤ) (hn : n ≠ 0) : |nearest r n| ≤ |r| := by
  have err := nearest_err r n hn
  have np : 0 < |n| := abs_pos.mpr hn
  have diff := abs_sub_abs_le_abs_sub (n*nearest r n) r
  rw [abs_sub_comm, abs_mul] at diff
  have ge : 1 ≤ |n| := np
  have ge' := mul_le_mul_of_nonneg_right ge (abs_nonneg r)
  have step : 2 * |nearest r n| ≤ 2*|r| + 1 := by
    apply le_of_mul_le_mul_left _ np
    linarith
  omega

/-- Maximum absolute entry bound. -/
def Bounded (F : Frame ι) (B : ℕ) : Prop :=
  ∀ i j, |F.p i j| ≤ (B:ℤ) ∧ |F.q i j| ≤ (B:ℤ)

/-- The stronger auxiliary bound on determinants needed at each re-centering. -/
def Height (F : Frame ι) (B : ℕ) : Prop :=
  |F.q.det| ≤ (B:ℤ) ∧ ∀ i j, |F.num i j| ≤ (Nat.factorial (Fintype.card ι) : ℤ)*B

omit [Fintype ι] in
theorem Bounded.rotate {B : ℕ} (h : F.Bounded B) (i : ι) :
    (F.rotate i).Bounded B := by
  intro j k
  by_cases e : j = i
  · subst j
    simp only [Frame.rotate, updateRow_self, Pi.neg_apply, abs_neg]
    exact (h i k).symm
  · simp only [Frame.rotate, updateRow_ne e]; exact h j k

theorem Bounded.rotations {B : ℕ} (h : F.Bounded B) (l : List ι) :
    (F.walk (l.map Move.one)).Bounded B := by
  induction l generalizing F with
  | nil => exact h
  | cons i _ ih => exact ih (h.rotate i)

def maxDet (d B : ℕ) : ℕ := d.factorial * B^d

theorem Bounded.height {B : ℕ} (h : F.Bounded B) :
    F.Height (maxDet (Fintype.card ι) B) := by
  constructor
  · rw [maxDet, Nat.cast_mul, Nat.cast_pow]
    exact det_bound _ _ (fun i j => (h i j).2)
  intro i j
  rw [num_det]
  have ge : (1:ℤ) ≤ Nat.factorial (Fintype.card ι) := by exact_mod_cast Nat.factorial_pos _
  apply le_trans _ (le_mul_of_one_le_left (Nat.cast_nonneg _) ge)
  rw [maxDet, Nat.cast_mul, Nat.cast_pow]
  apply det_bound
  intro k l
  by_cases e : k = j
  · subst k; rw [updateRow_self]; exact (h i l).1
  · rw [updateRow_ne e]; exact (h k l).2

theorem Height.correction {B : ℕ} (h : F.Height B) (hn : F.q.det ≠ 0)
    (i j : ι) : |F.correction i j| ≤ ((Nat.factorial (Fintype.card ι) * B : ℕ):ℤ) := by
  rw [Nat.cast_mul]
  exact (nearest_bound _ _ hn).trans (h.2 i j)

theorem Height.after {B : ℕ} (h : F.Height B) (hn : F.q.det ≠ 0) (l : List ι)
    (shrink : |(F.center.walk (l.map Move.one)).q.det| ≤ |F.q.det|) :
    (F.center.walk (l.map Move.one)).Height B := by
  refine ⟨shrink.trans h.1,fun i j => ?_⟩
  apply ((center_bound hn).rows.rotations l).num hn i j |>.trans
  exact mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg _)

end Frame
end ECDLP.Gauss
