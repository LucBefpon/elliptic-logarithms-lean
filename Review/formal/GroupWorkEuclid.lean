import Review.formal.GroupWorkBill

/-!
A uniform signed-word implementation of extended Euclid. The loop is
padded to two steps per input bit. Explicit coefficient growth bounds
hold throughout, not just for the returned Bézout coefficients.
-/
namespace ECDLP.GroupReduction.Work.Euclid

structure State where
  r : ℕ
  u : ℤ
  v : ℤ
  s : ℕ
  x : ℤ
  y : ℤ

def start (a b : ℕ) : State := ⟨a,1,0,b,0,1⟩

def step (z : State) : State :=
  if z.r=0 then z else
  let q := z.s/z.r
  ⟨z.s%z.r,z.x-q*z.u,z.y-q*z.v,z.r,z.u,z.v⟩

def output (z : State) := (z.s,z.x,z.y)
def exact (z : State) := Nat.xgcdAux z.r z.u z.v z.s z.x z.y

lemma step_eq (z : State) : exact (step z) = exact z := by
  unfold step
  split
  · rfl
  · exact (Nat.xgcdAux_rec (r:=z.r) (by omega)).symm

lemma twice (z : State) : 2*(step (step z)).r ≤ z.r := by
  by_cases stop : z.r=0
  · simp [step,stop]
  have lt := Nat.mod_lt z.s (Nat.pos_of_ne_zero stop)
  by_cases last : z.s%z.r=0
  · simp [step,stop,last]
  change 2*(step (step z)).r ≤ z.r
  simp only [step,ite_eq_right stop,ite_eq_right last]
  by_cases short : 2*(z.s%z.r) ≤ z.r
  · have := Nat.mod_lt z.r (Nat.pos_of_ne_zero last)
    omega
  · rw [Nat.mod_eq_sub_mod lt.le,Nat.mod_eq_of_lt (by omega)]
    omega

def state : ℕ → State → State
  | 0, z => z
  | i+1, z => step (state i z)

lemma unchanged (i : ℕ) (z : State) : exact (state i z) = exact z := by
  induction i with
  | zero => rfl
  | succ i ih => rw [state,step_eq,ih]

lemma contraction (k : ℕ) (z : State) : 2^k*(state (2*k) z).r ≤ z.r := by
  induction k with
  | zero => simp [state]
  | succ k ih =>
    rw [pow_succ 2 k, Nat.mul_assoc, show 2*(k+1)=2*k+1+1 by omega, state,state]
    exact (Nat.mul_le_mul_left _ (twice _)).trans ih

lemma done {k : ℕ} {z : State} (small : z.r < 2^k) :
    output (state (2*k) z) = exact z := by
  have h : (state (2*k) z).r=0 := by
    by_contra! bad
    have := Nat.le_mul_of_pos_right (2^k) (Nat.pos_of_ne_zero bad)
    exact small.not_ge (this.trans (contraction k z))
  rw [← unchanged (2*k) z]
  unfold exact
  rw [h,Nat.xgcd_zero_left]
  rfl

structure Bounded (z : State) (b d : ℕ) : Prop where
  r : z.r ≤ 2^b
  s : z.s ≤ 2^b
  u : z.u.natAbs ≤ 2^d
  v : z.v.natAbs ≤ 2^d
  x : z.x.natAbs ≤ 2^d
  y : z.y.natAbs ≤ 2^d

variable {z : State} {a b k d : ℕ}

lemma one_update {x y : ℤ} {q : ℕ} (hx : x.natAbs ≤ 2^d) (hy : y.natAbs ≤ 2^d)
    (hq : q ≤ 2^b) : (x-q*y).natAbs ≤ 2^(d+(b+1)) := by
  apply (Int.natAbs_sub_le _ _).trans
  rw [Int.natAbs_mul,Int.natAbs_natCast,pow_add,pow_succ]
  have h := Nat.mul_le_mul hq hy
  have t := Nat.le_mul_of_pos_left (2^d) (Nat.two_pow_pos b)
  nlinarith

lemma Bounded.step (h : Bounded z b d) : Bounded (Euclid.step z) b (d+(b+1)) := by
  have inc : 2^d ≤ 2^(d+(b+1)) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold Euclid.step
  split
  · exact ⟨h.r,h.s,h.u.trans inc,h.v.trans inc,h.x.trans inc,h.y.trans inc⟩
  · have q := (Nat.div_le_self z.s z.r).trans h.s
    exact ⟨(Nat.mod_le _ _).trans h.s,h.r,one_update h.x h.u q,one_update h.y h.v q,
      h.u.trans inc,h.v.trans inc⟩

lemma intermediate (x y i : ℕ) (hx : x ≤ 2^b) (hy : y ≤ 2^b) :
    Bounded (state i (start x y)) b (i*(b+1)) := by
  induction i with
  | zero =>
    rw [state,zero_mul]
    exact ⟨hx,hy,le_rfl,Nat.zero_le _,Nat.zero_le _,le_rfl⟩
  | succ i ih =>
    rw [state,Nat.succ_mul i]
    exact ih.step

lemma advance (i : ℕ) (z : State) : state i (step z) = state (i+1) z := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg step ih

def loop : ℕ → State → Run State
  | 0, z => .atom z 1 6
  | i+1, z => (loop i (step z)).tail 24 16

lemma loop_bound (i : ℕ) (z : State) : Fits (loop i z) (state i z) (24*i+1) 16 := by
  induction i generalizing z with
  | zero => exact (Fits.atom ..).weaken le_rfl (by decide)
  | succ i ih =>
    rw [loop,← advance]
    exact ((ih _).tail 24 16).weaken (by omega) (by decide)

def extended (b x y : ℕ) : Run (ℕ × ℤ × ℤ) :=
  ((loop (2*(b+1)) (start x y)).map output).tail 6 16

lemma extended_bound {x y : ℕ} (hx : x ≤ 2^b) :
    Fits (extended b x y) (Nat.gcd x y,Nat.gcdA x y,Nat.gcdB x y) (48*b+55) 16 := by
  have small : (start x y).r < 2^(b+1) := by
    rw [pow_succ]
    change x < _
    have := Nat.two_pow_pos b
    omega
  refine Fits.weaken (Fits.tail (((loop_bound _ _).map output).result ?_) 6 16)
    (by omega) (by decide)
  rw [done small,exact,start]
  exact (Nat.xgcdAux_val ..).trans (by rw [Nat.xgcd_val])

lemma coefficients {x y : ℕ} (hx : x ≤ 2^b) (hy : y ≤ 2^b) :
    (Nat.gcdA x y).natAbs ≤ 2^(2*(b+1)^2) ∧
      (Nat.gcdB x y).natAbs ≤ 2^(2*(b+1)^2) := by
  have small : (start x y).r < 2^(b+1) := by
    rw [pow_succ]
    change x < _
    have := Nat.two_pow_pos b
    omega
  have e := done small
  unfold exact start at e
  rw [Nat.xgcdAux_val,Nat.xgcd_val] at e
  have u := congrArg (fun z => z.2.1) e
  have v := congrArg (fun z => z.2.2) e
  have h := intermediate x y (2*(b+1)) hx hy
  rw [show 2*(b+1)*(b+1)=2*(b+1)^2 by ring] at h
  change (state (2*(b+1)) (start x y)).x = Nat.gcdA x y at u
  change (state (2*(b+1)) (start x y)).y = Nat.gcdB x y at v
  rw [← u,← v]
  exact ⟨h.x,h.y⟩

end ECDLP.GroupReduction.Work.Euclid
