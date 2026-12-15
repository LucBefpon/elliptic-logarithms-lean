import Review.formal.GroupConvolution
import Review.formal.GroupSolver

/-! Explicit size bounds for each affine index, before and after evaluation.
The original digit vector is the only box variable here. -/
namespace ECDLP.GroupReduction.RadixBox
open ECDLP.Parameters Finset

variable {d D b p n : ℕ} {δ : ℤ} {x : Fin d → ℤ} {f : LinearIndex (Fin d)}

def budget (d D : ℕ) := D + 3 + d * D^2

def Narrow (D : ℕ) (f : LinearIndex (Fin d)) : Prop :=
  f.base.natAbs ≤ D+3 ∧ ∀ i, (f.coeff i).natAbs ≤ D

lemma Narrow.bounded (h : Narrow D f) : f.Bounded (D+3) :=
  ⟨h.1, fun i => (h.2 i).trans (by omega)⟩

lemma Narrow.evaluated (h : Narrow D f) (hx : Valid D x) :
    (f.eval x).natAbs ≤ budget d D := by
  apply (Int.natAbs_add_le _ _).trans
  refine Nat.add_le_add h.1 ((Int.natAbs_sum_le _ _).trans ?_)
  rw [show d * D^2 = (univ : Finset (Fin d)).card • D^2 by simp]
  apply sum_le_card_nsmul
  intro i _
  rw [Int.natAbs_mul, pow_two]
  have b := hx i
  exact Nat.mul_le_mul (h.2 i) (by omega)

lemma conv_narrow {e : Fin d → ℤ} (he : ∀ i, (e i).natAbs < D)
    {offset : ℤ} (off : offset.natAbs ≤ 1) (hd : δ.natAbs ≤ 3) (k : Axis d) :
    Narrow D (conv e offset δ k) := by
  refine ⟨(Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ?_),
    fun i => shift_bound he i.val k⟩
  · rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul off (shift_bound he 0 k)).trans (by simp)
  · unfold pulse
    split
    · exact hd
    · simp

theorem order_narrow (pos : 0 < D) (hd : δ.natAbs ≤ 3) (j : ℤ) (k : Axis d) :
    Narrow D (orderForm d D j δ k) :=
  conv_narrow (signedDigits_lt pos j) (by decide) hd k

theorem log_narrow (pos : 0 < D) (hd : δ.natAbs ≤ 3) (j : ℤ) (k : Axes d) :
    Narrow D (logForm d D j δ k) := by
  cases k with
  | inl k => exact conv_narrow (signedDigits_lt pos j) (by decide) hd k
  | inr k =>
    have e := shift_bound (d := d) (signedDigits_lt pos j) 0 k
    simp only [logForm, Sum.elim_inr, Narrow, targetForm, Int.natAbs_neg]
    exact ⟨by omega, fun _ => by simp⟩

lemma budget_bound (hd : 0 < d) (pos : 0 < D) : budget d D ≤ 5 * d * D^2 := by
  have e : D ≤ d * D^2 :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) D).trans (Nat.le_mul_of_pos_left _ hd)
  rw [budget, Nat.mul_assoc]
  omega

theorem budget_bits (hb : 0 < b) (radix : RadixData b p n D) :
    budget (dim b) D ≤ 2^(5*width b+21) := by
  have m : dim b ≤ 2^width b := by
    have a := horizon_le hb
    unfold horizon at a
    exact (show dim b ≤ b+1 by omega).trans ((Parameters.floor b).trans
      (Nat.pow_le_pow_right (by decide) (Parameters.long hb)))
  have pos := (Nat.two_pow_pos _).trans radix.lower
  calc
    _ ≤ 5 * dim b * D^2 := budget_bound (Nat.succ_pos _) pos
    _ ≤ 2^3 * 2^width b * (2^(2*width b + 9))^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by decide) m) (Nat.pow_le_pow_left radix.upper.le _)
    _ = _ := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega

end ECDLP.GroupReduction.RadixBox
