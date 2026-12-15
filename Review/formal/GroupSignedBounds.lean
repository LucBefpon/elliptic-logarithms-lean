import Review.formal.GroupSignedSearch

/-!
The stronger signed tests still fit the original bit-size allowance for
the radix. Their trial-division cutoff is larger, but it is bounded by
an explicit single exponential in the chosen width.
-/
namespace ECDLP.GroupReduction.Signed
open ECDLP.Parameters Finset

variable {b p m n D j : ℕ}

private theorem dimension_bound (b : ℕ) : (dim b - 1) * bits b < width b := by
  have t := Nat.mul_le_mul_right (bits b) (Nat.div_mul_le_self b (width b))
  rw [Nat.mul_right_comm] at t
  have s := t.trans_lt (Parameters.low b)
  exact Nat.lt_of_mul_lt_mul_right s

theorem pattern_exponent (hb : 0 < b) :
    2*horizon b + 2*bits b ≤ 2*width b + 6 := by
  by_cases small : bits b ≤ 1
  · have h := (Parameters.floor b).trans (Nat.pow_le_pow_right (by decide : 0 < 2) small)
    have dimBound := horizon_le hb
    omega
  have hu := Parameters.long hb
  have hd := dimension_bound b
  unfold horizon
  by_cases tiny : dim b ≤ 1
  · omega
  have mul := Nat.mul_le_mul_right (dim b - 2) (show 2 ≤ bits b by omega)
  have e : (dim b - 1) * bits b = (dim b - 2) * bits b + bits b := by
    rw [← Nat.succ_mul, show (dim b - 2).succ = dim b - 1 by omega]
  rw [e] at hd
  rw [Nat.mul_comm (bits b)] at mul
  omega

theorem signed_trials_bound (hb : 0 < b) :
    trials b (horizon b) ≤ 128 * (2^width b)^2 + 1 := by
  have h : b ≤ 2^bits b := (Nat.le_succ _).trans (Parameters.floor b)
  have hm := (horizon_le hb).trans (Nat.mul_le_mul_left 2 h)
  apply Nat.add_le_add_right
  calc
    b * (2^(2*horizon b) * horizon b) = 2^(2*horizon b) * (b * horizon b) := by ring
    _ ≤ 2^(2*horizon b) * (2^bits b * (2 * 2^bits b)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul h hm)
    _ = 2^(2*horizon b + 2*bits b + 1) := by
      rw [pow_succ, pow_add, Nat.mul_comm 2 (bits b), pow_mul]
      ring
    _ ≤ 2^(2*width b + 7) :=
      Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (pattern_exponent hb) 1)
    _ = 128 * (2^width b)^2 := by
      rw [pow_add, Nat.mul_comm 2 (width b), pow_mul, Nat.mul_comm]
      rfl

theorem signed_threshold_bound (hb : 0 < b) :
    threshold b (horizon b) ≤ 2^(2*width b+10) := by
  have size := (Parameters.floor b).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Parameters.long hb))
  have h : b+2 ≤ 2*(2^width b) := by omega
  have sq := Nat.mul_le_mul h h
  have trial := signed_trials_bound hb
  rw [threshold, cutoff, pow_add, Nat.mul_comm 2 (width b), pow_mul]
  change 2 * trials b (horizon b) + 100 * (b+2)^2 ≤ (2^width b)^2 * 1024
  nlinarith [Nat.two_pow_pos (width b)]

theorem signed_candidate_size (hb : 0 < b) (hj : j < trials b (horizon b)) :
    Odd (candidate (2^width b+1) j) ∧ 2^width b < candidate (2^width b+1) j ∧
      candidate (2^width b+1) j < 2^(2*width b+9) := by
  unfold candidate
  refine ⟨?_, by omega, ?_⟩
  · obtain ⟨w, hw⟩ := Nat.exists_eq_succ_of_ne_zero (width_pos b).ne'
    refine ⟨2^w+j, ?_⟩
    rw [hw, pow_succ]
    omega
  · have short := signed_trials_bound hb
    rw [pow_add, Nat.mul_comm 2 (width b), pow_mul]
    change 2^width b+1 + 2*j < (2^width b)^2 * 512
    nlinarith [Nat.two_pow_pos (width b)]

theorem Safe.coprime (safe : Safe m n D) (hm : 1 < m) : D.Coprime n := by
  have h := safe ({1}, ∅) (by simp [Valid, hm])
  simpa [weight, unsigned, Nat.coprime_add_self_left] using h

theorem choose_data (hb : 0 < b) (pos : 0 < n) (size : n ≤ 2^b) (away : ¬p ∣ n)
    (rough : Rough (threshold b (horizon b)) n) :
    ∃ D, choose b (horizon b) (2^width b+1) n = some D ∧
      RadixData b p n D ∧ Safe (horizon b) n D := by
  obtain ⟨j, hj, found, safe⟩ := choose_correct (2^width b+1) pos size rough
  obtain ⟨odd, lo, hi⟩ := signed_candidate_size hb hj
  have small : Rough (cutoff b) n := by
    intro q hq dvd
    exact lt_of_le_of_lt (Nat.le_add_left _ _) (rough q hq dvd)
  have hd : 0 < dim b := Nat.succ_pos _
  have horizonBig : 1 < horizon b := by unfold horizon; omega
  exact ⟨_, found, ⟨pos, size, away, small, safe.coprime horizonBig, odd, lo, hi,
    radix_room hd (Parameters.cover b).le lo⟩, safe⟩

end ECDLP.GroupReduction.Signed
