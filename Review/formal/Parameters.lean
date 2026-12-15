import Std

/-!
An integer-only choice of the digit width. All bounds are pointwise. In
particular there is a threshold for each requested exponential rate.
-/

namespace ECDLP.Parameters

def bits (b : Nat) := b.log2 + 1
def width (b : Nat) := (b * bits b).sqrt + 1
def dim (b : Nat) := b / width b + 1

theorem cover (b : Nat) : b < width b * dim b :=
  Nat.lt_mul_div_succ b (Nat.succ_pos _)

theorem small_bits {b : Nat} (hb : 0 < b) : bits b ≤ b :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.log2_self_le (Nat.ne_of_gt hb))

theorem floor (b : Nat) : b+1 ≤ 2^bits b := Nat.lt_log2_self

theorem width_pos (b : Nat) : 0 < width b := Nat.succ_pos _

theorem low (b : Nat) : b * bits b < width b * width b :=
  Nat.lt_succ_sqrt _

private theorem square_mono {x y : Nat} (h : x*x < y*y) : x < y := by
  exact Nat.lt_of_not_ge (fun hy => Nat.not_le.mpr h (Nat.mul_le_mul hy hy))

theorem long {b : Nat} (hb : 0 < b) : bits b ≤ width b :=
  Nat.le_of_lt (square_mono (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (small_bits hb)) (low b)))

theorem width_le {b : Nat} (hb : 0 < b) : width b ≤ b+1 := by
  have h := Nat.le_trans (Nat.sqrt_le (b * bits b)) (Nat.mul_le_mul_left _ (small_bits hb))
  have h1 : (b * bits b).sqrt ≤ b := by
    apply Classical.byContradiction
    intro e
    have l := Nat.lt_of_not_ge e
    exact Nat.not_lt.mpr h (Nat.mul_lt_mul_of_lt_of_lt l l)
  exact Nat.succ_le_succ h1

theorem high {b : Nat} (hb : 0 < b) :
    width b * width b ≤ 4 * (b * bits b) := by
  let m := (b*bits b).sqrt
  have h : 1 ≤ m := by
    have u : 0 < b * bits b := Nat.mul_pos hb (Nat.succ_pos _)
    have l : b * bits b < (m+1) * (m+1) := Nat.lt_succ_sqrt _
    apply Classical.byContradiction
    intro e
    rw [show m = 0 by omega] at l
    omega
  have bd : width b ≤ 2*m := by change m+1 ≤ 2*m; omega
  exact Nat.le_trans (Nat.mul_le_mul bd bd)
    (calc
      2*m * (2*m) = 4*(m*m) := by grind
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le _))

theorem dimension {b : Nat} (hb : 0 < b) :
    dim b * bits b ≤ 2 * width b := by
  have h := Nat.mul_le_mul_right (bits b) (Nat.div_mul_le_self b (width b))
  rw [Nat.mul_right_comm] at h
  have a := Nat.le_of_mul_le_mul_right (Nat.le_trans h (Nat.le_of_lt (low b))) (width_pos b)
  unfold dim
  rw [Nat.add_mul, Nat.one_mul]
  have := long hb
  omega

/-- Explicit absorption of fixed-height loops and dimension-dependent sweeps. -/
theorem absorb {b : Nat} (hb : 0 < b) (a c : Nat) :
    2^(a*width b) * (b+1)^(c*dim b) ≤ 2^((a+2*c)*width b) := by
  refine Nat.le_trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (floor b) (c*dim b))) ?_
  rw [←Nat.pow_mul, ←Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h := Nat.mul_le_mul_left c (dimension hb)
  calc
    a * width b + bits b * (c * dim b) =
        a * width b + c * (dim b * bits b) := by grind
    _ ≤ a * width b + c * (2 * width b) := Nat.add_le_add_left h _
    _ = (a + 2 * c) * width b := by grind

private theorem quadratic (n : Nat) : n*n ≤ 2 * 2^n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 | 3 => decide
    | m+4 =>
      have h := ih (m+3) (by omega)
      rw [Nat.pow_succ]
      have e : (m+4)*(m+4) + (m*m+4*m+2) = 2*((m+3)*(m+3)) := by grind
      omega

/-- Consequently every fixed multiple of the width is sublinear. -/
theorem sublinear (k b : Nat) (large : 2^(16*k*k+2) ≤ b) :
    k * width b ≤ b := by
  let n := b.log2
  have hb : 0 < b := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) large
  have hn : 16*k*k+2 ≤ n := (Nat.le_log2 (Nat.ne_of_gt hb)).mpr large
  have hb2 : n*n ≤ 2*b :=
    Nat.le_trans (quadratic n) (Nat.mul_le_mul_left _ (Nat.log2_self_le (Nat.ne_of_gt hb)))
  have h : 4*(k*k)*(n+1) ≤ b := by
    have z := Nat.mul_le_mul_right n hn
    rw [Nat.add_mul] at z
    have t := Nat.mul_le_mul_left (16*k*k) (show 1 ≤ n by omega)
    rw [Nat.mul_one] at t
    have id : 4*(4*(k*k)*(n+1)) = 16*k*k*n + 16*k*k := by grind
    omega
  have hs : k * width b * (k * width b) ≤ b*b := by
    calc
      _ = k*k * (width b * width b) := by grind
      _ ≤ k*k * (4*(b*bits b)) := Nat.mul_le_mul_left _ (high hb)
      _ = 4*(k*k)*(n+1)*b := by unfold bits n; grind
      _ ≤ b*b := Nat.mul_le_mul_right _ h
  apply Classical.byContradiction
  intro e
  have lt := Nat.lt_of_not_ge e
  exact Nat.not_lt.mpr hs (Nat.mul_lt_mul_of_lt_of_lt lt lt)

theorem rate {b : Nat} (k a c : Nat)
    (large : 2^(16*(k*(a+2*c))*(k*(a+2*c))+2) ≤ b) :
    (2^(a*width b) * (b+1)^(c*dim b))^k ≤ 2^b := by
  have hb := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) large
  refine Nat.le_trans (Nat.pow_le_pow_left (absorb hb a c) k) ?_
  rw [←Nat.pow_mul, Nat.mul_comm _ k, ←Nat.mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (sublinear _ _ large)

end ECDLP.Parameters
