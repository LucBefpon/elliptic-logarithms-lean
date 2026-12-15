import Review.formal.CorrTwistMoment
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# A deterministic greedy path with rational estimates

The oracle returns a rational approximation to the real component.
Ties keep the next bit zero. The path records its queries so the count
and validity of all the requested prefixes can be checked independently.
-/

namespace Correlation.Twist
set_option autoImplicit false
open Finset Complex

variable {d : ℕ} {m r b : Fin d → ℕ} {s : Finset (Fin d → ℤ)}
  {w : (Fin d → ℤ) → ℂ} {ε : ℝ}

abbrev Estimate (d : ℕ) := (Fin d → ℕ) → (Fin d → ℕ) → ℚ

def Accurate (m : Fin d → ℕ) (s : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℂ)
    (ε : ℝ) (e : Estimate d) : Prop :=
  ∀ r, r ≤ m → ∀ b, Fits r b → |(e r b : ℝ) - (correlation m s w r b).re| ≤ ε

/-- A norm bound for rational complex estimates suffices for the comparison. -/
theorem accurate_of_complex {e f : Estimate d}
    (h : ∀ r, r ≤ m → ∀ b, Fits r b →
      ‖(e r b : ℂ) + (f r b : ℂ) * I - correlation m s w r b‖ ≤ ε) :
    Accurate m s w ε e := by
  intro r hr b hb
  simpa using (Complex.abs_re_le_norm _).trans (h r hr b hb)

/-- The loss from the best child is at most `2ε`. From their *mean*
the loss is at most `ε`. -/
theorem compare_loss {a c : ℚ} {x y p : ℝ}
    (ha : |(a : ℝ) - x| ≤ ε) (hc : |(c : ℝ) - y| ≤ ε) (hp : x + y = 2 * p) :
    let z := if a < c then y else x
    max x y ≤ z + 2 * ε ∧ p ≤ z + ε := by
  have hε := le_trans (abs_nonneg _) ha
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  dsimp only
  split
  · next h =>
      have hac : (a : ℝ) < c := by exact_mod_cast h
      rw [max_le_iff]
      constructor
      · constructor <;> linarith
      · linarith
  · next h =>
      have hca : (c : ℝ) ≤ a := by exact_mod_cast le_of_not_gt h
      rw [max_le_iff]
      constructor
      · constructor <;> linarith
      · linarith

/-- Tied estimates can attain both losses simultaneously. -/
theorem compare_loss_tight {q : ℚ} (hq : 0 ≤ q) :
    let ε := (q : ℝ)
    let x := (0 : ℝ)
    let y := 2 * ε
    let z := if q < q then y else x
    |(q : ℝ) - x| ≤ ε ∧ |(q : ℝ) - y| ≤ ε ∧
      max x y = z + 2 * ε ∧ (x + y) / 2 = z + ε := by
  have he : (0 : ℝ) ≤ q := by exact_mod_cast hq
  simp [abs_le, max_eq_right (show (0 : ℝ) ≤ 2 * q by positivity)]
  exact ⟨hq, by linarith, hq⟩

def choose (e : Estimate d) (r b : Fin d → ℕ) (i : Fin d) : Fin d → ℕ :=
  let u := advance r i
  let c := setBit r b i
  if e u b < e u c then c else b

theorem choose_fits (e : Estimate d) (hb : Fits r b) (i : Fin d) :
    Fits (advance r i) (choose e r b i) := by
  unfold choose
  dsimp only
  split
  · exact (fits_children hb i).2
  · exact (fits_children hb i).1

theorem choose_loss {e : Estimate d} (he : Accurate m s w ε e)
    {i : Fin d} (hi : r i < m i) (hu : advance r i ≤ m) (hb : Fits r b) :
    let u := advance r i
    let v := (correlation m s w u (choose e r b i)).re
    max (correlation m s w u b).re (correlation m s w u (setBit r b i)).re ≤ v + 2 * ε ∧
      (correlation m s w r b).re ≤ v + ε := by
  obtain ⟨h₀, h₁⟩ := fits_children hb i
  have hp := congrArg Complex.re (correlation_split hi b s w)
  simp only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero] at hp
  have h := compare_loss (he _ hu _ h₀) (he _ hu _ h₁) hp
  simp only [choose, apply_ite (correlation m s w (advance r i)), apply_ite Complex.re]
  exact h

/-- A pair `(r,b)` identifies one restricted correlation. -/
abbrev Query (d : ℕ) := (Fin d → ℕ) × (Fin d → ℕ)

/-- Exactly two rational estimates are compared per listed coordinate.
The second component records the queries in order. -/
def run (e : Estimate d) : List (Fin d) → (Fin d → ℕ) → (Fin d → ℕ) →
    (Fin d → ℕ) × List (Query d)
  | [], _, b => (b, [])
  | i :: is, r, b =>
    let u := advance r i
    let rest := run e is u (choose e r b i)
    (rest.1, (u, b) :: (u, setBit r b i) :: rest.2)

theorem run_queries (e : Estimate d) (l : List (Fin d)) (r b : Fin d → ℕ) :
    (run e l r b).2.length = 2 * l.length := by
  induction l generalizing r b with
  | nil => simp [run]
  | cons i l ih => simp [run, ih, Nat.mul_succ]

/-- Changing estimates off the recorded path leaves the path and output
unchanged. In particular, the trace suffices to replay all decisions. -/
theorem run_congr {e f : Estimate d} {l : List (Fin d)}
    (h : ∀ q ∈ (run e l r b).2, e q.1 q.2 = f q.1 q.2) :
    run e l r b = run f l r b := by
  induction l generalizing r b with
  | nil => rfl
  | cons i l ih =>
    simp only [run, List.mem_cons] at h
    have h₀ : e (advance r i) b = f (advance r i) b := h _ (Or.inl rfl)
    have h₁ : e (advance r i) (setBit r b i) = f (advance r i) (setBit r b i) :=
      h _ (Or.inr (Or.inl rfl))
    have hc : choose e r b i = choose f r b i := by simp only [choose, h₀, h₁]
    have ht := ih (r := advance r i) (b := choose e r b i)
      (fun q hq => h q (Or.inr (Or.inr hq)))
    simp only [run, ← hc, ht]

/-- A schedule has one entry for every bit that still has to be fixed. -/
def Remaining (m r : Fin d → ℕ) (l : List (Fin d)) : Prop :=
  ∀ i, r i + l.count i = m i

theorem remaining_cons {i : Fin d} {l : List (Fin d)} (h : Remaining m r (i :: l)) :
    r i < m i ∧ advance r i ≤ m ∧ Remaining m (advance r i) l := by
  have hi := h i
  simp only [List.count_cons, beq_self_eq_true, ite_true] at hi
  have h' : Remaining m (advance r i) l := by
    intro j
    by_cases e : j = i
    · subst j
      rw [advance, Function.update_self]
      omega
    · simpa [advance, e, List.count_cons, Ne.symm e] using h j
  exact ⟨by omega, fun j => Nat.le.intro (h' j), h'⟩

/-- The trace consists only of legal prefixes and the resulting frequency
preserves the initial mean up to one unit of estimation error per bit. -/
theorem run_spec {e : Estimate d} (he : Accurate m s w ε e) {l : List (Fin d)}
    (hl : Remaining m r l) (hb : Fits r b) :
    Fits m (run e l r b).1 ∧
    (∀ q ∈ (run e l r b).2, q.1 ≤ m ∧ Fits q.1 q.2) ∧
    (correlation m s w r b).re ≤ ‖amplitude m s w (run e l r b).1‖ ^ 2 + l.length * ε := by
  induction l generalizing r b with
  | nil =>
    have h : r = m := by
      funext i
      simpa using hl i
    subst r
    rw [correlation_final, ofReal_re]
    simp [run, hb]
  | cons i l ih =>
    obtain ⟨hi, hu, hl'⟩ := remaining_cons hl
    obtain ⟨hf, hq, ha⟩ := ih hl' (choose_fits e hb i)
    refine ⟨hf, ?_, ?_⟩
    · intro q hq'
      simp only [run, List.mem_cons] at hq'
      rcases hq' with rfl | rfl | h
      · exact ⟨hu, (fits_children hb i).1⟩
      · exact ⟨hu, (fits_children hb i).2⟩
      · exact hq q h
    · have bound := (choose_loss he hi hu hb).2
      simp only [run, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

/-- Visit coordinates in increasing order, fixing their bits from low to high. -/
def schedule (m : Fin d → ℕ) : List (Fin d) :=
  (List.finRange d).flatMap fun i => List.replicate (m i) i

theorem schedule_remaining (m : Fin d → ℕ) : Remaining m 0 (schedule m) := by
  intro i
  have aux (l : List (Fin d)) :
      (l.flatMap (fun j => List.replicate (m j) j)).count i = l.count i * m i := by
    induction l with
    | nil => simp
    | cons j l ih =>
      by_cases h : j = i
      · subst j
        simp [ih, Nat.add_mul, Nat.add_comm]
      · simp [List.count_replicate, h, ih]
  simp [schedule, aux, List.count_finRange]

theorem schedule_length (m : Fin d → ℕ) : (schedule m).length = ∑ i, m i := by
  rw [← List.sum_ofFn, List.ofFn_eq_map]
  have aux (l : List (Fin d)) :
      (l.flatMap (fun j => List.replicate (m j) j)).length = (l.map m).sum := by
    induction l <;> simp_all
  exact aux _

/-- The selected frequency and the exact trace of child queries. -/
def select (m : Fin d → ℕ) (e : Estimate d) := run e (schedule m) 0 0

theorem select_queries (m : Fin d → ℕ) (e : Estimate d) :
    (select m e).2.length = 2 * ∑ i, m i := by
  rw [select, run_queries, schedule_length]

theorem select_spec {e : Estimate d} (he : Accurate m s w ε e) (hs : Separates m s) :
    Fits m (select m e).1 ∧
    (∀ q ∈ (select m e).2, q.1 ≤ m ∧ Fits q.1 q.2) ∧
    (∑ x ∈ s, ‖w x‖ ^ 2) ≤ ‖amplitude m s w (select m e).1‖ ^ 2 + (∑ i, m i : ℕ) * ε := by
  have hb : Fits (0 : Fin d → ℕ) 0 := by simp [Fits]
  have h := run_spec he (schedule_remaining m) hb
  rw [correlation_initial hs, ofReal_re, schedule_length] at h
  exact h

end Correlation.Twist
