import Review.formal.GroupWorkBounds
import Review.formal.GroupWorkSchoof

/-!
Combined arithmetic and storage theorem, including construction of a
common annihilator. The only open resource parameter is the charge for
one box read. Correctness of its output is independent of its budget.
-/
namespace ECDLP.GroupReduction.Work
open ECDLP.Parameters Trace Trace.Auxiliary WeierstrassCurve

lemma limit_bound (b : ℕ) : limit b+1 ≤ 2^10*(b+1)^2 := by
  rw [limit_eq]
  nlinarith only [Nat.zero_le b,Nat.zero_le (b^2)]

lemma rank_bound (b : ℕ) : rankBound b ≤ 2^21*(b+1)^4 := by
  have low := (Nat.le_succ _).trans (limit_bound b)
  unfold rankBound
  apply (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left low 2)).trans
  exact le_of_eq (by ring)

lemma queries_bound (b : ℕ) : queries b+1 ≤ 2^6*(b+1) := by
  unfold queries
  omega

lemma trial_time (b : ℕ) :
    Auxiliary.trialTime (rankBound b) (queries b) ≤ 2^103*(b+1)^14 := by
  unfold Auxiliary.trialTime
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (queries_bound b) 2))
    (Nat.pow_le_pow_left (rank_bound b) 3)).trans
  exact le_of_eq (by ring)

theorem schoof_time (b : ℕ) : schoofTime b ≤ 2^134*(b+1)^18 := by
  apply (CRT.recoverTime_bound ..).trans
  have le : limit b+1 ≤ 2^103*(b+1)^14 := (limit_bound b).trans
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide)))
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (limit_bound b) 2))
    (Nat.add_le_add (trial_time b) le)).trans
  exact le_of_eq (by ring)

variable {K : Type} [Field K] [DecidableEq K] {W : Affine K} [W.IsElliptic]
  {p b q t s k : ℕ} {A : PaidBoxes b W} {B : RadixBox.BoxBackend b W}

def solve (p q : ℕ) (decode : K → ℕ) (A : PaidBoxes b W) (P Q : W.Point) : Run Answer :=
  ((schoof W p q b).run.next fun n => controller p n decode A P Q).frame 8 8

def totalTime (b t : ℕ) := 8+(schoofTime b+controllerTime b t)
def totalLive (b s : ℕ) := 8+max (schoofTime b) (controllerLive b s)

lemma solve_detailed [Finite K] [CharP K p]
    (size : Nat.card K = q) (room : 2*(q+1) ≤ 2^b) (decode : K → ℕ)
    (budget : BoxFits p t s A B) (P Q : W.Point) :
    Fits (solve p q decode A P Q) (RadixBox.solve p q decode B P Q)
      (totalTime b t) (totalLive b s) :=
  (Fits.next (f:=fun n => controller p n decode A P Q) (schoof_bound W p room).fits
    (controller_after_schoof size room decode budget P Q)).frame 8 8

lemma preliminary_time {b : ℕ} (hb : 0<b) : schoofTime b ≤ 2^(152*width b) := by
  have low := (Parameters.floor b).trans (Nat.pow_le_pow_right (by decide) (Parameters.long hb))
  apply (schoof_time b).trans
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low 18)).trans
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := width_pos b; omega)

lemma total_time (hb : 0<b) (price : t ≤ 2^(k*width b)) :
    totalTime b t ≤ 2^((k+154)*width b) := by
  let e := (k+152)*width b
  have first := (preliminary_time hb).trans (show 2^(152*width b) ≤ 2^e from
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
  have second := (controller_budget (s:=0) hb price).1.trans
    (show 2^((k+38)*width b) ≤ 2^e from
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
  have w := width_pos b
  have enough : 8 ≤ 2^e := by
    change 2^3 ≤ _
    apply Nat.pow_le_pow_right (by decide)
    unfold e
    rw [Nat.add_mul]; omega
  unfold totalTime
  apply le_trans (show 8+(schoofTime b+controllerTime b t) ≤ 2^(e+2) by rw [pow_add]; omega)
  apply Nat.pow_le_pow_right (by decide)
  unfold e
  rw [Nat.add_mul k 152,Nat.add_mul k 154]
  omega

lemma total_live (hb : 0<b) (s : ℕ) : totalLive b s ≤ 2^136*(b+1)^18+s := by
  have first := schoof_time b
  have low : (b+1)^3 ≤ (b+1)^18 := Nat.pow_le_pow_right (by omega) (by decide)
  have live := (controller_accounting b 0 s).2
  have bound := controller_live hb
  have pos : 0 < (b+1)^18 := by positivity
  unfold totalLive
  omega

/-- Arithmetic on bounded integers, field elements and points. The
charged box implementation must be uniform even on nonmembers. -/
theorem solve_bound [Finite K] [CharP K p]
    (size : Nat.card K = q) (room : 2*(q+1) ≤ 2^b) (decode : K → ℕ)
    (budget : BoxFits p t s A B) (price : t ≤ 2^(k*width b)) (P Q : W.Point) :
    Fits (solve p q decode A P Q) (RadixBox.solve p q decode B P Q)
      (2^((k+154)*width b)) (2^136*(b+1)^18+s) := by
  have hb : 0<b := by
    by_contra! bad
    rw [show b=0 by omega,pow_zero] at room
    omega
  exact (solve_detailed size room decode budget P Q).weaken
    (total_time hb price) (total_live hb s)

/-- Correctness and cost for the same charged algorithm. -/
theorem solve_contract [Finite K] [CharP K p]
    (size : Nat.card K = q) (room : 2*(q+1) ≤ 2^b) {decode : K → ℕ}
    (constants : ∀ j<p, decode (j:K) = j) (ok : RadixBox.ExactBoxes p B)
    (budget : BoxFits p t s A B) (price : t ≤ 2^(k*width b)) (P Q : W.Point) :
    let run := solve p q decode A P Q
    RadixBox.Solved P Q run.value ∧ run.time ≤ 2^((k+154)*width b) ∧
      run.live ≤ 2^136*(b+1)^18+s := by
  have h := solve_bound size room decode budget price P Q
  refine ⟨?_,h.time,h.live⟩
  rw [h.value]
  exact RadixBox.solve_contract size room constants ok P Q

end ECDLP.GroupReduction.Work
