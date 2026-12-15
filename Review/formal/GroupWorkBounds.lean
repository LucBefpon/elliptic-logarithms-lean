import Review.formal.GroupWorkController

/-!
Explicit controller estimates. The parameter b is any bit budget
covering the characteristic and a common annihilator. Arithmetic is on
polynomial-size words. Callback prices enter linearly.
-/
namespace ECDLP.GroupReduction.Work
open ECDLP.Parameters Signed

variable {b : ℕ}

def envelope (x : ℕ) :=
  overhead x + ((x+1)*peelTime x x +
    (overhead x + (x*(x*(8*overhead x)+6)+7) +
      (2*seekTime x (boxTime x 0) + x^2*(12*overhead x+16*x+38) + 8*x+40)))

lemma envelope_bound (x : ℕ) (pos : 0<x) : envelope x ≤ 2^18*x^4 := by
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  unfold envelope overhead peelTime projectTime stride digitTime seekTime boxTime overhead
  nlinarith only [Nat.zero_le y,Nat.zero_le (y^2),Nat.zero_le (y^3),Nat.zero_le (y^4)]

lemma dim_le (hb : 0<b) : dim b ≤ b := by
  have := horizon_le hb
  unfold horizon at this
  omega

lemma envelope_covers (hb : 0<b) : controllerTime b 0 ≤ envelope (2^(2*width b+10)) := by
  let x := 2^(2*width b+10)
  have w := Parameters.width_pos b
  have bx : b+1 ≤ 2^width b :=
    (Parameters.floor b).trans (Nat.pow_le_pow_right (by decide) (Parameters.long hb))
  have twice : 2*b ≤ x := by
    have : 2^(width b+1) ≤ x := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at this
    omega
  have small : b ≤ x := by omega
  have m := (horizon_le hb).trans twice
  have d := (dim_le hb).trans small
  have cutoff : threshold b (horizon b) ≤ x := signed_threshold_bound hb
  have tr : trials b (horizon b) ≤ x := by unfold threshold at cutoff; omega
  have exp := pattern_exponent hb
  have one : 2^(2*horizon b) ≤ x := Nat.pow_le_pow_right (by decide) (by omega)
  have two : 2^(4*horizon b) ≤ x^2 := by
    rw [show 4*horizon b = 2*horizon b*2 by omega,pow_mul]
    exact Nat.pow_le_pow_left one 2
  change controllerTime b 0 ≤ envelope x
  unfold controllerTime residualTime finishTime mixedTime testTime envelope
    peelTime projectTime stride digitTime seekTime boxTime overhead
  gcongr

theorem controller_time (hb : 0<b) : controllerTime b 0 ≤ 2^(37*width b) := by
  have w : 2 ≤ width b := by
    have h := Parameters.low b
    have := Nat.mul_pos hb (show 0 < bits b from Nat.succ_pos _)
    by_contra! bad
    have := Nat.mul_le_mul (show width b ≤ 1 by omega) (show width b ≤ 1 by omega)
    omega
  apply (envelope_covers hb).trans
  apply (envelope_bound _ (Nat.two_pow_pos _)).trans
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem controller_live (hb : 0<b) : controllerLive b 0 ≤ 2^15*(b+1)^3 := by
  have m := horizon_le hb
  have d := dim_le hb
  have intermediate : controllerLive b 0 ≤
      overhead b + ((b+1)*peelLive b +
        (overhead b + (testLive (2*b)+14) + (seekLive b (boxLive b 0) +
          mixedLive b (2*b) + 4*b+40))) := by
    unfold controllerLive residualLive finishLive seekLive boxLive mixedLive testLive overhead
    gcongr
  apply intermediate.trans
  unfold peelLive projectLive slot testLive seekLive boxLive mixedLive overhead
  nlinarith only [Nat.zero_le b, Nat.zero_le (b^2), Nat.zero_le (b^3)]

lemma callback_count (hb : 0<b) : (4*b+2)*dim b ≤ 2^(4*width b) := by
  have w := width_pos b
  have small := (Parameters.floor b).trans (Nat.pow_le_pow_right (by decide) (Parameters.long hb))
  have m := dim_le hb
  have le : 4*b+2 ≤ 2^(width b+2) := by rw [pow_add]; omega
  have d : dim b ≤ 2^width b := by omega
  apply (Nat.mul_le_mul le d).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- A 2^(k w) bound for each callback gives a 2^((k+38) w) bound for
the full group computation with a supplied annihilator. -/
theorem controller_budget (hb : 0<b) {t s k : ℕ} (budget : t ≤ 2^(k*width b)) :
    controllerTime b t ≤ 2^((k+38)*width b) ∧
    controllerLive b s ≤ 2^15*(b+1)^3+s := by
  obtain ⟨time,live⟩ := controller_accounting b t s
  rw [time,live]
  refine ⟨?_,Nat.add_le_add_right (controller_live hb) s⟩
  have w := width_pos b
  have a := controller_time hb
  have c := Nat.mul_le_mul (callback_count hb) budget
  rw [← pow_add] at c
  let e := k*width b+37*width b
  have first : controllerTime b 0 ≤ 2^e :=
    a.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  have second : (4*b+2)*dim b*t ≤ 2^e :=
    c.trans (Nat.pow_le_pow_right (by decide) (by unfold e; omega))
  apply (Nat.add_le_add first second).trans
  rw [← two_mul, ← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by unfold e; rw [Nat.add_mul k]; omega)

theorem pattern_word_width (hb : 0<b) :
    wordWidth b (horizon b) (2*width b+9) ≤ 32*(b+1)^2 := by
  have m := horizon_le hb
  have w := Parameters.width_le hb
  have le := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 w) 9) m
  unfold wordWidth
  nlinarith

end ECDLP.GroupReduction.Work
