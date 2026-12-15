import Review.formal.GaussInverseCost

/-!
# Binary scalar kernels for pricing exact arithmetic

Reference implementations of unsigned multiplication, division with
remainder and integer square root. These read one bit (two bits for
square root) per round. Operations inside a round are doubling, halving,
low-bit extraction, addition, comparison and subtraction. The measured
fields give the actual round count and an upper envelope for register
magnitudes. No machine multiplication, division by an input-dependent
divisor, or square root is used in these three scans.
-/

namespace ECDLP.Gauss.Quotient.Recursion.Binary

variable {x y k a b d : ℕ}


structure Scan (α : Type) where
  out : α
  rounds : ℕ
  peak : ℕ

def times : ℕ → ℕ → ℕ → Scan ℕ
  | 0,x,y => ⟨0,0,max x y⟩
  | k+1,x,y =>
    let t := times k x (y/2)
    let u := 2*t.out
    let r := if y%2 = 0 then u else u + x
    ⟨r,t.rounds+1,max t.peak (max (max x y) r)⟩

theorem times_spec (k x y : ℕ) (p : y < 2^k) :
    (times k x y).out = x*y ∧ (times k x y).rounds = k ∧
    (times k x y).peak ≤ max (max x y) (x*y) := by
  induction k generalizing y with
  | zero =>
    have z : y = 0 := by omega
    simp [z,times]
  | succ k ih =>
    rw [pow_succ] at p
    obtain ⟨e,t,m⟩ := ih (y/2) (by omega)
    have r : (if y%2 = 0 then 2*(x*(y/2)) else 2*(x*(y/2))+x) = x*y := by
      have q := congrArg (x * ·) (Nat.div_add_mod y 2)
      by_cases z : y%2 = 0
      · rw [ite_eq_left z,← q]
        rw [z]
        ring
      · rw [ite_eq_right z,← q]
        rw [show y%2 = 1 by omega]
        ring
    rw [times]
    simp only [e,t,r,true_and]
    have d := Nat.mul_le_mul_left x (Nat.div_le_self y 2)
    omega

def divide : ℕ → ℕ → ℕ → Scan (ℕ × ℕ)
  | 0,x,d => ⟨(0,0),0,max x d⟩
  | k+1,x,d =>
    let t := divide k (x/2) d
    let u := 2*t.out.2 + x%2
    let r := if d ≤ u then (2*t.out.1+1,u-d) else (2*t.out.1,u)
    ⟨r,t.rounds+1,max t.peak (max (max x d) (max u r.1))⟩

theorem divide_step (x d : ℕ) (h : 0 < d) :
    let u := 2*(x/2%d) + x%2
    (if d ≤ u then (2*(x/2/d)+1,u-d) else (2*(x/2/d),u)) = (x/d,x%d) := by
  have r := Nat.div_add_mod (x/2) d
  have q := Nat.mod_lt (x/2) h
  dsimp only
  split
  · have p : x/d = 2*(x/2/d)+1 ∧ x%d = 2*(x/2%d)+x%2-d := by
      rw [Nat.div_mod_unique h]
      rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm d 2,Nat.mul_assoc]
      omega
    exact Prod.ext p.1.symm p.2.symm
  · have p : x/d = 2*(x/2/d) ∧ x%d = 2*(x/2%d)+x%2 := by
      rw [Nat.div_mod_unique h,←Nat.mul_assoc,Nat.mul_comm d 2,Nat.mul_assoc]
      omega
    exact Prod.ext p.1.symm p.2.symm

theorem divide_spec (k x d : ℕ) (p : x < 2^k) (h : 0 < d) :
    (divide k x d).out = (x/d,x%d) ∧ (divide k x d).rounds = k ∧
    (divide k x d).peak ≤ max x d := by
  induction k generalizing x with
  | zero =>
    have z : x = 0 := by omega
    simp [z,divide]
  | succ k ih =>
    rw [pow_succ] at p
    obtain ⟨e,t,m⟩ := ih (x/2) (by omega)
    have r := divide_step x d h
    dsimp only at r
    rw [divide]
    simp only [e,t,r,true_and]
    have u := Nat.mod_le (x/2) d
    have v := Nat.div_le_self x d
    omega

def root : ℕ → ℕ → Scan (ℕ × ℕ)
  | 0,x => ⟨(0,0),0,x⟩
  | k+1,x =>
    let t := root k (x/4)
    let r := 2*t.out.1
    let s := 4*t.out.2
    let test := s+2*r+1
    let z := if test ≤ x then (r+1,test) else (r,s)
    ⟨z,t.rounds+1,max t.peak (max x test)⟩

theorem root_step (x : ℕ) :
    let u := Nat.sqrt (x/4)
    let r := 2*u
    let s := 4*(u*u)
    let t := s+2*r+1
    (if t ≤ x then (r+1,t) else (r,s)) = (Nat.sqrt x,Nat.sqrt x*Nat.sqrt x) := by
  let u := Nat.sqrt (x/4)
  have l : 4*(u*u) ≤ x := by have := Nat.sqrt_le (x/4); unfold u; omega
  have h : x < 4*((u+1)*(u+1)) := by
    have z : x/4 < (u+1)*(u+1) := Nat.lt_succ_sqrt (x/4)
    omega
  have p := Nat.sqrt_le x
  have q := Nat.lt_succ_sqrt x
  have z : 2*u ≤ Nat.sqrt x := by
    by_contra! g
    have b := Nat.mul_le_mul g g
    nlinarith
  have f : Nat.sqrt x < 2*u+2 := by
    by_contra! g
    have b := Nat.mul_le_mul g g
    nlinarith
  change (if 4*(u*u)+2*(2*u)+1 ≤ x then (2*u+1,4*(u*u)+2*(2*u)+1)
    else (2*u,4*(u*u))) = _
  split
  · have e : Nat.sqrt x = 2*u+1 := by
      by_contra! m
      rw [show Nat.sqrt x = 2*u by omega] at q
      nlinarith
    rw [e]
    congr 1
    ring
  · have e : Nat.sqrt x = 2*u := by
      by_contra! m
      rw [show Nat.sqrt x = 2*u+1 by omega] at p
      nlinarith
    rw [e]
    congr 1
    ring

theorem root_spec (k x : ℕ) (p : x < 4^k) :
    (root k x).out = (Nat.sqrt x,Nat.sqrt x*Nat.sqrt x) ∧ (root k x).rounds = k ∧
    (root k x).peak ≤ 2*x+1 := by
  induction k generalizing x with
  | zero =>
    have z : x = 0 := by omega
    simp [z,root]
  | succ k ih =>
    rw [pow_succ] at p
    obtain ⟨e,t,m⟩ := ih (x/4) (by omega)
    have r := root_step x
    dsimp only at r
    rw [root]
    simp only [e,t,r,true_and]
    have u := Nat.sqrt_le_self (x/4)
    have v := Nat.sqrt_le (x/4)
    omega

end ECDLP.Gauss.Quotient.Recursion.Binary
