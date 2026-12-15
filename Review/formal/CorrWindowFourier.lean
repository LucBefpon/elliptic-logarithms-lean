import Review.formal.CorrWindowMask
import Review.formal.CorrWindowCharacters

/-!
# Exact finite Fourier coefficients and synthesis

The inverse formula first holds directly on an integer strip. Its values on one
period give the normalized forward transform by finite orthogonality.
-/

noncomputable section
namespace Correlation.Window

set_option autoImplicit false
open Finset Complex

def boxFactor (P B : ℕ) (a k : ℤ) : ℂ :=
  (∑ j ∈ range B, wave P (-k) (a + j)) / P

def stepFactor (P s : ℕ) (k : ℤ) : ℂ :=
  (∑ j ∈ range s, wave P (-k) j) / s

/-- Closed product of two normalized geometric sums. -/
def coefficient (P p s B : ℕ) (a k : ℤ) : ℂ :=
  boxFactor P B a k * stepFactor P s k ^ p

def synthesis (P p s B : ℕ) (a x : ℤ) : ℂ :=
  ∑ k ∈ frequencies P, coefficient P p s B a k * wave P k x

private theorem sharp_count (B : ℕ) (a x : ℤ) :
    (∑ j ∈ range B, if x - (a + (j : ℤ)) = 0 then (1 : ℂ) else 0) =
      (sharp B a x : ℂ) := by
  unfold sharp
  split
  · rw [sum_eq_single (x - a).toNat]
    · rw [ite_eq_left (by omega), ofReal_one]
    · intro j _ jne
      rw [ite_eq_right (by omega)]
    · intro h
      rw [mem_range] at h
      omega
  · rw [ofReal_zero]
    exact sum_eq_zero fun j hj => by
      rw [mem_range] at hj
      rw [ite_eq_right (by omega)]

theorem sharp_fourier {P B : ℕ} {a x : ℤ} (hP : 0 < P)
    (hl : a + B - P ≤ x) (hr : x < a + P) :
    (∑ k ∈ frequencies P, boxFactor P B a k * wave P k x) = (sharp B a x : ℂ) := by
  have hn : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  simp only [boxFactor, div_mul_eq_mul_div, sum_mul, sum_div]
  rw [sum_comm, ← sharp_count]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  have hsmall : (x - (a + (j : ℤ))).natAbs < P := by omega
  simp_rw [mul_comm (wave P _ (a + j)) (wave P _ x), ← wave_sub, ← sum_div]
  rw [sum_centered_small hP hsmall]
  split <;> simp [hn]

/-- No translate of a supported point by a nonzero multiple of `P` enters this
strip. This holds for negative origins and for `x < a` as well. -/
theorem synthesis_eq_mask {P p s B : ℕ} {a x : ℤ} (hP : 0 < P)
    (hl : a + ↑(p * (s - 1)) + B - P ≤ x) (hr : x < a + P) :
    synthesis P p s B a x = (mask p s B a x : ℂ) := by
  induction p generalizing x with
  | zero =>
    simpa [synthesis, coefficient, mask] using
      sharp_fourier (B := B) (a := a) (x := x) hP (by omega) hr
  | succ p ih =>
    rw [Nat.succ_mul, Int.natCast_add] at hl
    have eq : ∀ i ∈ range s, (mask p s B a (x - i) : ℂ) = synthesis P p s B a (x - i) := by
      intro i hi
      rw [mem_range] at hi
      exact (ih (by omega) (by omega)).symm
    rw [mask, ofReal_div, ofReal_natCast, ofReal_sum, sum_congr rfl eq]
    unfold synthesis
    rw [sum_comm (s := range s), sum_div]
    refine sum_congr rfl fun k _ => ?_
    simp only [wave_sub, coefficient, ← mul_sum, pow_succ, stepFactor]
    ring

/-- Extract one coefficient by orthogonality on any complete period. -/
theorem extract_mode {P : ℕ} {k : ℤ} (hP : 0 < P) (hk : k ∈ frequencies P)
    (f : ℤ → ℂ) (a : ℤ) :
    (∑ j ∈ range P, (∑ l ∈ frequencies P, f l * wave P l (a + j)) *
        wave P (-k) (a + j)) / P = f k := by
  have hn : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  simp only [sum_mul, mul_assoc, wave_diff]
  rw [sum_comm, sum_div, sum_eq_single k]
  · rw [← mul_sum, sum_wave_small hP (centered_gap hk hk)]
    simp [hn]
  · intro l hl hne
    rw [← mul_sum, sum_wave_small hP (centered_gap hl hk)]
    simp [hne, sub_eq_zero]
  · exact fun h => (h hk).elim

/-- The normalized forward transform over the entire period agrees with the
explicit product formula. -/
theorem coefficient_formula {P p s B : ℕ} {k : ℤ} (a : ℤ) (hP : 0 < P)
    (hwidth : p * (s - 1) + B ≤ P) (hk : k ∈ frequencies P) :
    (∑ j ∈ range P, (mask p s B a (a + j) : ℂ) * wave P (-k) (a + j)) / P =
      boxFactor P B a k * stepFactor P s k ^ p := by
  have eq : ∀ j ∈ range P, (mask p s B a (a + j) : ℂ) * wave P (-k) (a + j) =
      synthesis P p s B a (a + j) * wave P (-k) (a + j) := by
    intro j hj
    rw [mem_range] at hj
    rw [synthesis_eq_mask hP (by omega) (by omega)]
  rw [sum_congr rfl eq]
  exact extract_mode hP hk (coefficient P p s B a) a

end Correlation.Window
end
