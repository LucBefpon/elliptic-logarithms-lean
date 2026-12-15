import Review.formal.GroupWorkSetup
import Review.formal.GroupWorkTrial

/-!
Arithmetic cost of a residue test, including preparation of the two
algebra layers, the symbolic point test and every Gaussian decision.
-/
namespace ECDLP.GroupReduction.Work.Auxiliary
open Trace Trace.Auxiliary Gauss WeierstrassCurve Setup

variable {K : Type*} [Field K] [DecidableEq K] {q j n l b r h : ℕ}

def raw {A ι : Type*} [CommRing A] [Algebra K A] [Fintype ι] {F : Frame ι K A}
    (M : Matrix F) (is : List ι) (V : Affine A) (x y : A) (q j : ℕ) : Bill Bool :=
  (((Symbolic.test M.ring V q j (.xy x y)).execute (M.solve is) []).map Prod.fst)

def rawTime (r h : ℕ) :=
  Symbolic.testTime (16384*r^2) h + h*(2^18*(h+1)*r^3)+1

lemma raw_bound (W : Affine K) (c : Vector K (n+1))
    (rank : 2*(n+1) ≤ r) (depth : Raw.maxQueries q j ≤ h) :
    Within (raw (Matrix.dense W c) (Dense.indices n) (W⁄(Dense.Extension W c))
      (Dense.T W c) (Dense.Y W c) q j) (Dense.execute W c q j) (rawTime r h) := by
  have paid := Matrix.dense_prices W c
  have trial := Symbolic.test_bound paid.arithmetic (W⁄(Dense.Extension W c)) q j
    (.xy (Dense.T W c) (Dense.Y W c))
  have first : Symbolic.testTime (Matrix.quadratic n) (Raw.maxQueries q j)
      ≤ Symbolic.testTime (16384*r^2) h := by
    have le := Matrix.quadratic_le (show n+1 ≤ r by omega)
    unfold Symbolic.testTime
    gcongr
  have cost := Task.execute_bound (trial.bound.mono first depth)
    (J:=[]) (q:=h) (by simp) (Matrix.dense_solve_bound W c rank)
  rw [trial.erase] at cost
  exact cost.map Prod.fst

def core (c : Vector K (n+1)) (d : Vector (Block c) 2) (V : Affine (Block c))
    (z : Block c) (q j : ℕ) : Bill Bool :=
  let H := (Engine.ground K).block c
  (Setup.baseChange H d V).next fun U =>
  (embed H d z).next fun x =>
  (root H d).next fun y =>
  raw ((Matrix.standard c).extend d) (Dense.indices n) U x y q j

def coreTime (n : ℕ) := 5*(2*(16*(n+1)*1+4))+8 +
  (2*(16*(n+1)*1+4) + rootTime 1 (16*(n+1)*1) (64*(n+1)^2*1))

lemma core_bound (W : Affine K) (c : Vector K (n+1))
    (rank : 2*(n+1) ≤ r) (depth : Raw.maxQueries q j ≤ h) :
    Within (core c (Dense.ordinateRule W c) (W⁄(Block c)) (Block.root c) q j)
      (Dense.execute W c q j) (coreTime n + rawTime r h) := by
  let d := Dense.ordinateRule W c
  have lift := Engine.block_prices (Engine.ground_prices K) c
  have tower : (W⁄(Block c)).map (algebraMap (Block c) (Block d)) = W⁄(Dense.Extension W c) := by
    ext <;> simp [WeierstrassCurve.baseChange,
      Dense.Extension,d,← Block.tower]
  simp only [core]
  refine Within.weaken (Within.next ((baseChange_bound lift d (W⁄(Block c))).result tower)
    (Within.next (embed_bound lift d (Block.root c))
    (Within.next (root_bound lift d) (raw_bound W c rank depth)))) ?_
  unfold coreTime
  omega

def execute (W : Affine K) (c : Vector K (n+1)) (q j : ℕ) : Bill Bool :=
  let E := Engine.ground K
  ((Setup.baseChange E c W).next fun V =>
    (root E c).next fun z =>
    (rule (E.block c) V z).next fun d =>
    core c d V z q j).pay (8*(n+1)^2+8)

def setupTime (n : ℕ) :=
  8*(n+1)^2+8 + (5*((n+1)*(1+4))+8 +
    (rootTime n 1 1 + (64*(64*(n+1)^2*1+4) + coreTime n)))

lemma execute_bound (W : Affine K) (c : Vector K (n+1))
    (rank : 2*(n+1) ≤ r) (depth : Raw.maxQueries q j ≤ h) :
    Within (execute W c q j) (Dense.execute W c q j) (setupTime n + rawTime r h) := by
  have price := Engine.ground_prices K
  have H := Engine.block_prices price c
  simp only [execute]
  refine Within.weaken (Within.pay
    (Within.next (baseChange_bound price c W) (Within.next (root_bound price c)
    (Within.next (rule_bound H _ _) (core_bound W c rank depth)))) _) ?_
  unfold setupTime
  omega

def trial (W : Affine K) (q l j : ℕ) : Bill Bool :=
  (relation W l).next fun c => execute W c q j

def trialTime (r h : ℕ) := 2^28*(h+1)^2*r^3

lemma cost_bound (positive : 0<r) (square : l^2+1 ≤ r) :
    2^18*(l^2+1)^3+(setupTime (l^2-2)+rawTime r h) ≤ trialTime r h := by
  have size : setupTime (l^2-2) ≤ setupTime r := by
    have : l^2-2 ≤ r := by omega
    unfold setupTime coreTime rootTime
    gcongr
  have price := Nat.mul_le_mul_left (2^18) (Nat.pow_le_pow_left square 3)
  apply (Nat.add_le_add price (Nat.add_le_add_right size _)).trans
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  unfold setupTime coreTime rootTime rawTime Symbolic.testTime trialTime
  nlinarith only [Nat.zero_le d,Nat.zero_le (d^2),Nat.zero_le (d^3),
    Nat.zero_le h,Nat.zero_le (h*d),Nat.zero_le (h*d^2),Nat.zero_le (h*d^3),
    Nat.zero_le (h^2),Nat.zero_le (h^2*d),Nat.zero_le (h^2*d^2),Nat.zero_le (h^2*d^3)]

lemma trial_bound (W : Affine K) (room : 2*(q+1) ≤ 2^b)
    (large : 1<l) (hi : l < limit b) (hj : j<l) :
    Within (trial W q l j) (Dense.trial W q l j) (trialTime (rankBound b) (queries b)) := by
  have square : l^2+1 ≤ rankBound b := by
    have lt := Nat.pow_lt_pow_left hi (by decide : (2:ℕ) ≠ 0)
    unfold rankBound
    omega
  have rank : 2*(l^2-2+1) ≤ rankBound b := by
    have sq : 1 < l^2 := one_lt_pow₀ large (by decide : (2:ℕ) ≠ 0)
    exact Nat.mul_le_mul_left _ ((show l^2-2+1 ≤ l^2 by omega).trans (Nat.pow_le_pow_left hi.le _))
  exact (Within.next (relation_bound W (by omega : 0<l))
    (execute_bound W _ rank (depth_bound room hi hj))).weaken
      (cost_bound (by omega) square)

end ECDLP.GroupReduction.Work.Auxiliary
