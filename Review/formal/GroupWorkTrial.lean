import Review.formal.GroupWorkPoint

/-! Complete arithmetic and decision budgets for one symbolic test. -/
namespace ECDLP.GroupReduction.Work.Symbolic
open Trace WeierstrassCurve

variable {A : Type*} [CommRing A] {E : Engine A} {a m : ℕ}

def squareMultiply (E : Engine A) (x : A) : ℕ → ℕ → Bill A
  | 0, _ => E.one
  | j+1, n =>
    ((squareMultiply E x j (n/2)).next fun t =>
      (E.mul t t).next fun v =>
        if n%2=0 then .atom v 1 else E.mul v x).pay 8

lemma squareMultiply_bound (price : Prices E a m) (x : A) (j n : ℕ) :
    Within (squareMultiply E x j n) (Raw.squareMultiply x j n) (j*(2*m+8)+a) := by
  induction j generalizing n with
  | zero =>
    rw [squareMultiply,Raw.squareMultiply,zero_mul,zero_add]
    exact price.one
  | succ j ih =>
    rw [squareMultiply,Raw.squareMultiply,Nat.succ_mul j]
    refine Within.weaken (Within.pay (Within.next (ih _) (Within.next (price.mul ..)
      (s:=m) ?_)) 8) (by omega)
    split
    · exact (Within.atom ..).weaken (price.pos.trans_le price.le)
    · exact price.mul ..

def power (E : Engine A) (q : ℕ) : Raw A → Bill (Raw A)
  | .zero => .atom .zero 4
  | .xy x y =>
    ((squareMultiply E x (Raw.bits q) q).next fun u =>
      (squareMultiply E y (Raw.bits q) q).map (Raw.xy u)).pay 4

def powerTime (m q : ℕ) := 4+2*(Raw.bits q*(2*m+8)+m)

lemma power_bound (price : Prices E a m) (q : ℕ) (P : Raw A) :
    Within (power E q P) (Raw.power q P) (powerTime m q) := by
  cases P with
  | zero => exact (Within.atom ..).weaken (by unfold powerTime; omega)
  | xy x y =>
    unfold powerTime
    have le := price.le
    exact ((Within.next (squareMultiply_bound price x _ _)
      ((squareMultiply_bound price y _ _).map _)).pay 4).weaken (by omega)

def times (E : Engine A) (W : Affine A) (P : Raw A) : ℕ → ℕ → Task A (Raw A)
  | 0, _ => .spend 1 (.done .zero)
  | j+1, n =>
    .spend 8 ((times E W P j (n/2)).bind fun x =>
      (plus E W x x).bind fun y =>
        if n%2=0 then .done y else plus E W y P)

def timesTime (m j : ℕ) := j*(2*pointTime m+8)+1

lemma times_bound (price : Prices E a m) (W : Affine A) (P : Raw A) (j n : ℕ) :
    Implements (times E W P j n) (Raw.times W P j n) (timesTime m j) (4*j) := by
  induction j generalizing n with
  | zero =>
    rw [times,Raw.times,timesTime,zero_mul,mul_zero]
    exact (Implements.done _).spend 1
  | succ j ih =>
    rw [times,Raw.times]
    refine Implements.weaken (Implements.spend (Implements.bind (ih _)
      (s:=pointTime m+pointTime m) (q:=2+2) ?_) 8)
      (by unfold timesTime; rw [Nat.succ_mul j]; omega) (by omega)
    intro x
    apply (plus_bound price W x x).bind
    intro y
    split
    · exact (Implements.done _).weaken (Nat.zero_le _) (Nat.zero_le _)
    · exact plus_bound price .. 

def test (E : Engine A) (W : Affine A) (q j : ℕ) (P : Raw A) : Task A Bool :=
  (Task.perform (power E q P)).bind fun R =>
  (Task.perform (power E q R)).bind fun S =>
  (times E W P (Raw.bits q) q).bind fun U =>
  (plus E W S U).bind fun V =>
  (times E W R (Raw.bits j) j).bind fun X =>
  (plus E W V X).bind fun Y =>
  (times E W R (Raw.bits (q+1)) (q+1)).bind fun Z =>
  equal E Y Z

def testTime (m r : ℕ) := (r+1)*(2048*(m+4))

lemma test_bound (price : Prices E a m) (W : Affine A) (q j : ℕ) (P : Raw A) :
    Implements (test E W q j P) (Raw.test W q j P)
      (testTime m (Raw.maxQueries q j)) (Raw.maxQueries q j) := by
  simp only [test,Raw.test,Raw.scale,Raw.maxQueries]
  refine Implements.weaken
    (Implements.thenCalc (power_bound price q P)
    (Implements.thenCalc (power_bound price q _)
    (Implements.bind (times_bound price W P _ _) (fun _ =>
    Implements.bind (plus_bound price W _ _) (fun _ =>
    Implements.bind (times_bound price W _ _ _) (fun _ =>
    Implements.bind (plus_bound price W _ _) (fun _ =>
    Implements.bind (times_bound price W _ _ _) (fun _ =>
    equal_bound price _ _)))))))) ?_ le_rfl
  unfold powerTime timesTime pointTime testTime
  nlinarith only [Nat.zero_le m,Nat.zero_le (Raw.bits q),Nat.zero_le (Raw.bits j),
    Nat.zero_le (Raw.bits (q+1)),Nat.zero_le (Raw.bits q*m),Nat.zero_le (Raw.bits j*m),
    Nat.zero_le (Raw.bits (q+1)*m)]

end ECDLP.GroupReduction.Work.Symbolic
