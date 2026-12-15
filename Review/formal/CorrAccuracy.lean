import Review.formal.CorrPair
import Mathlib.Data.Nat.Sqrt

/-!
# Absolute precision of the finite correlation algorithm

The estimator need only cover the short masks at the specified order
and budget. Its data, including estimates used in the adaptive choices,
have rational components.
-/
namespace Correlation.Reduction
open Finset Window
set_option autoImplicit false

variable {d L R t : ℕ}

theorem side_budget {B : Fin d → ℕ} (he : ∀ i, Nat.clog 2 (B i) ≤ L) (i : Fin d) :
    16*order L*2^Nat.clog 2 (B i) ≤ 2^(2*Nat.sqrt (budget L)) := by
  rw [budget, Nat.sqrt_eq', two_mul, pow_add]
  exact Nat.mul_le_mul (caps L).2.1 (Nat.pow_le_pow_right (by decide)
    ((he i).trans (Nat.le_add_right _ 32)))

theorem accuracy_arithmetic (hL : L ≤ R) (hr : 2 ≤ R) (ht : t ≤ R) :
    (2:ℝ)^R * ((Twist.tolerance R : ℝ) + stageError R L) ≤ 1 / (2:ℝ)^t := by
  have ha : (1:ℝ) ≤ 2^R := one_le_pow₀ (by norm_num)
  have hb : (L:ℝ) ≤ 2^R := by exact_mod_cast hL.trans (Nat.lt_two_pow_self (n:=R)).le
  have hm : 5 + 8*(L:ℝ)*2^R ≤ 2^(2*R+4) := by
    rw [pow_add, two_mul, pow_add]
    nlinarith [mul_le_mul_of_nonneg_right hb (by positivity)]
  have he : R + (2*R + 4) + t ≤ 10 * R := by omega
  have hp := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) he
  rw [pow_add _ _ t, pow_add _ R] at hp
  have hu : 2^R*(5 + 8*(L:ℝ)*2^R)*2^t ≤ 2^(10*R) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity))
      (by positivity)).trans hp
  simp only [stageError, Twist.tolerance, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
  rw [show 1/(2:ℝ)^(10*R)+(4+8*(L:ℝ)*2^R)*(1/2^(10*R)) =
    (5+8*(L:ℝ)*2^R)/2^(10*R) by ring, ← mul_div_assoc]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by rw [one_mul]; exact hu)

theorem accurate_combination {A : Form d} {o : Estimator d}
    (ho : Reliable (order L) (budget L) A o)
    (a : Vec d) (v : Fin d → ℚ) (c : ℚ) {B : Fin d → ℕ} (hb : ∀ i, 0 < B i)
    (hd : d ≤ L) (he : (∑ i, Nat.clog 2 (B i)) ≤ L) (ht : t ≤ L) :
    ‖SharpQuadraticSum.exactValue A v c a (fun i => B i) -
      pairVal (algorithm (order L) L (budget L) o a B v c)‖ ≤ 1 / (2:ℝ)^t := by
  have hdepth (i : Fin d) : Nat.clog 2 (B i) ≤ L :=
    (single_le_sum (f := fun j => Nat.clog 2 (B j)) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans he
  have hr := (sizes hd).1
  have h1 := combine_error (caps L).1 ho hr a v c hb hdepth (period_budget hd he)
    (side_budget hdepth)
  have h2 := rounded_combination (order L) L (budget L) o a B v c hdepth
  rw [norm_sub_rev]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (combine (order L) L o a B v c) _).trans
  refine (add_le_add h2 h1).trans ?_
  rw [← mul_add]
  have h3 : 2 ≤ budget L := by
    unfold budget height
    nlinarith
  have hm : 0 ≤ (Twist.tolerance (budget L) : ℝ) + stageError (budget L) L := by
    have h := Twist.tolerance_pos (budget L)
    unfold stageError
    positivity
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast outer_budget hd) hm).trans
    (accuracy_arithmetic (Nat.le_of_succ_le hr) h3 (ht.trans (Nat.le_of_succ_le hr)))

theorem input_accuracy (t : ℕ) (A : Form d) (v : Fin d → ℚ) (c : ℚ)
    (a B : Vec d) (hb : ∀ i, 0 < B i) {o : Estimator d}
    (ho : Reliable (order (charge t A v c a B)) (budget (charge t A v c a B)) A o) :
    let L := charge t A v c a B
    let out := algorithm (order L) L (budget L) o a (fun i => (B i).toNat) v c
    ‖SharpQuadraticSum.exactValue A v c a B - asComplex out‖ ≤ 1 / (2:ℝ)^t := by
  let L := charge t A v c a B
  have h : d + (∑ i, Nat.clog 2 (B i).toNat) + t + 2 ≤ L := depth_budget t A v c a B
  have hp (i : Fin d) : 0 < (B i).toNat := by have := hb i; omega
  have he : (fun i => ((B i).toNat:ℤ)) = B :=
    funext fun i => Int.toNat_of_nonneg (hb i).le
  have res := accurate_combination (t:=t) ho a v c hp (by omega) (by omega) (by omega)
  rw [he] at res
  dsimp only
  rw [as_pair]
  exact res

#print axioms input_accuracy

end Correlation.Reduction
