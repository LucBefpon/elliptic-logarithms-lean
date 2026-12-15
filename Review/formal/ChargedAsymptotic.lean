import Review.formal.NumericalCallback
import Review.formal.GroupPolynomialComplete

/-!
# Uniform arithmetic and storage bounds over the original field bit length
One padding bit suffices for the Hasse-free bound. We remove it from
the exponent and polynomial before stating the result for input fields.
-/
namespace ECDLP.Certification
set_option autoImplicit false
open Gauss.Growth Parameters GroupReduction
open Numerics.Cost
open Tate.Schedule.LaurentReader (duration hold)

def scale : Scale ℕ := Scale.standard Nat.succ (fun _ => Nat.succ_pos _)

theorem shift (b : ℕ) (p : 0 < b) : width (b+1) ≤ 2*width b := by
  have h : bits (b+1) ≤ bits b+1 := bits_le (Parameters.floor b)
  have u : bits (b+1) ≤ 2*bits b := by
    have : 0 < bits b := Nat.succ_pos _
    omega
  have q := Nat.mul_le_mul (show b+1 ≤ 2*b by omega) u
  have e : (b+1)*bits (b+1) < 2*width b*(2*width b) := by
    apply q.trans_lt
    rw [mul_mul_mul_comm,mul_mul_mul_comm 2 (width b)]
    exact Nat.mul_lt_mul_of_pos_left (low b) (by decide)
  by_contra! m
  have r : 2*width b ≤ ((b+1)*bits (b+1)).sqrt := by
    change 2*width b < ((b+1)*bits (b+1)).sqrt+1 at m
    omega
  exact e.not_ge ((Nat.mul_le_mul r r).trans (Nat.sqrt_le _))

theorem poly_shift {a : ℕ → ℕ} (h : Poly scale (fun i => a (i+1))) :
    ∃ k : ℕ, ∀ b : ℕ, 0 < b → a (b+1) ≤ (b+1)^k := by
  obtain ⟨k,t⟩ := h
  refine ⟨2*k,fun b hb => ?_⟩
  rw [pow_mul]
  apply (t b).trans
  exact Nat.pow_le_pow_left (show b+1+1 ≤ (b+1)^2 by nlinarith) _

variable (D : Reduction)

def time (b : ℕ) := Work.totalTime b (duration b (callback D b))
def space (b : ℕ) := Work.totalLive b (hold b (callback D b))

theorem time_growth :
    Subexp scale (fun i => time D (i+1)) := by
  obtain ⟨k,t⟩ := (callback_growth D scale).1.explicit
  refine ⟨k+154,fun i => ?_⟩
  change time D (i+1) ≤ (2^width (i+1))^(k+154)
  rw [←pow_mul,mul_comm (width _)]
  exact Work.total_time (Nat.succ_pos _) (t i)

theorem space_growth : Poly scale (fun i => space D (i+1)) := by
  have q := (callback_growth D scale).2.1
  have g : Poly scale (fun i => i+1+1) := scale.input.add (Bound.lit _ 1)
  exact (((Bound.lit scale.poly (2^136)).mul (g.pow 18)).add q).down
    (fun i => Work.total_live (Nat.succ_pos i) _)

theorem uniform_field :
    ∃ k h : ℕ, ∀ b : ℕ, 0 < b →
      time D (b+1) ≤ 2^(k*width b) ∧ space D (b+1) ≤ (b+1)^h := by
  obtain ⟨k,t⟩ := (time_growth D).explicit
  obtain ⟨h,r⟩ := poly_shift (a:=space D) (space_growth D)
  refine ⟨k*2,h,fun b hb => ⟨(t b).trans ?_,r b hb⟩⟩
  rw [Nat.mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (shift b hb))

end ECDLP.Certification
