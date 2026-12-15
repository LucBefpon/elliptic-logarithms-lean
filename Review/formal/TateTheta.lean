import Review.formal.TateFinite

/-!
# A finite Laurent identity for theta
The signed, two-sided q-binomial coefficients admit two shift recurrences.
No infinite product, convergence principle or division at a theta zero is used.
-/
namespace ECDLP.Tate.Trunc
open Lean.Grind
set_option autoImplicit false
variable {R : Type} [CommRing R] (t : Trunc R)

/-- The normalized coefficient, supported on -m ≤ i ≤ n. -/
def weight (m n : Nat) (i : Int) : R :=
  eps i * t.q ^ tri i * t.invAt ((m:Int)+i) * t.invAt ((n:Int)-i)

theorem left_zero {m n : Nat} {i : Int} (hi : i < -(m:Int)) : t.weight m n i = 0 := by
  rw [weight, t.invAt_neg (i:=(m:Int)+i) (by omega), Semiring.mul_zero, Semiring.zero_mul]

theorem right_zero {m n : Nat} {i : Int} (hi : (n:Int) < i) : t.weight m n i = 0 := by
  rw [weight, t.invAt_neg (i:=(n:Int)-i) (by omega), Semiring.mul_zero]

theorem weight_right (m n : Nat) (i : Int) :
    (1 - t.q ^ (m+n+1)) * t.weight m (n+1) i =
      t.weight m n i - t.q^n * t.weight m n (i-1) := by
  by_cases lo : i < -(m:Int)
  · rw [t.left_zero (n:=n+1) lo,t.left_zero (n:=n) lo,
      t.left_zero (m:=m) (i:=i-1) (by omega)]
    grobner
  by_cases hi : ((n+1:Nat):Int) < i
  · rw [t.right_zero hi, t.right_zero (n:=n) (i:=i) (by omega),
      t.right_zero (n:=n) (i:=i-1) (by omega)]
    grobner
  have lt := t.invAt_step (i:=(m:Int)+i) (by omega)
  have rt := t.invAt_step (i:=(n:Int)+1-i) (by omega)
  have a : t.q^(m+n+1) = t.q^((m:Int)+i).toNat * t.q^((n:Int)+1-i).toNat := by
    rw [←Semiring.pow_add, show ((m:Int)+i).toNat+((n:Int)+1-i).toNat=m+n+1 by omega]
  have b : t.q^n * t.q^tri (i-1) = t.q^((n:Int)+1-i).toNat * t.q^tri i := by
    have h := tri_step (i-1)
    rw [show i-1+1=i by omega] at h
    rw [←Semiring.pow_add, ←Semiring.pow_add,
      show n + tri (i-1) = ((n:Int)+1-i).toNat + tri i by omega]
  simp only [weight,Int.natCast_succ,eps_back]
  rw [show (m:Int)+(i-1)=(m:Int)+i-1 by omega,
      show (n:Int)-(i-1)=(n:Int)+1-i by omega,
      show (n:Int)-i=(n:Int)+1-i-1 by omega, ←lt, ←rt, a]
  grobner

theorem weight_left (m n : Nat) (i : Int) :
    (1 - t.q ^ (m+n+1)) * t.weight (m+1) n i =
      t.weight m n i - t.q^(m+1) * t.weight m n (i+1) := by
  by_cases hi : (n:Int) < i
  · rw [t.right_zero (m:=m+1) hi,t.right_zero (m:=m) hi,
      t.right_zero (n:=n) (i:=i+1) (by omega)]
    grobner
  by_cases lo : i < -((m+1:Nat):Int)
  · rw [t.left_zero lo, t.left_zero (m:=m) (i:=i) (by omega),
      t.left_zero (m:=m) (i:=i+1) (by omega)]
    grobner
  have lt := t.invAt_step (i:=(m:Int)+1+i) (by omega)
  have rt := t.invAt_step (i:=(n:Int)-i) (by omega)
  have a : t.q^(m+n+1) = t.q^((m:Int)+1+i).toNat * t.q^((n:Int)-i).toNat := by
    rw [←Semiring.pow_add, show ((m:Int)+1+i).toNat+((n:Int)-i).toNat=m+n+1 by omega]
  have b : t.q^(m+1) * t.q^tri (i+1) = t.q^((m:Int)+1+i).toNat * t.q^tri i := by
    have h := tri_step i
    rw [←Semiring.pow_add, ←Semiring.pow_add,
      show m+1 + tri (i+1) = ((m:Int)+1+i).toNat + tri i by omega]
  simp only [weight,Int.natCast_succ,eps_step]
  rw [show (m:Int)+(i+1)=(m:Int)+1+i by omega,
      show (n:Int)-(i+1)=(n:Int)-i-1 by omega,
      show (m:Int)+i=(m:Int)+1+i-1 by omega, ←lt, ←rt, a]
  grobner

/-- A finite linear functional whose two arguments control the left and
right endpoints. The global summation interval remains fixed. -/
def transform (m n : Nat) (f : Int → R) : R :=
  sym (t.H+1) fun i => t.weight m n i * f i

theorem transform_origin (f : Int → R) : t.transform 0 0 f = f 0 := by
  suffices ∀ j : Nat, sym j (fun i => t.weight 0 0 i * f i) = f 0 from this _
  intro j
  induction j with
  | zero =>
    rw [sym,weight,Int.natCast_zero,Int.zero_add,Int.sub_zero,t.invAt_zero,eps_zero,
      tri_zero,Semiring.pow_zero]
    grobner
  | succ j ih =>
    rw [sym,ih,t.left_zero (m:=0) (i:=-((j:Int)+1)) (by omega),
      t.right_zero (n:=0) (i:=(j:Int)+1) (by omega)]
    grobner

theorem transform_right (m n : Nat) (hm : m ≤ t.H+1) (hn : n ≤ t.H)
    (f : Int → R) :
    (1 - t.q ^ (m+n+1)) * t.transform m (n+1) f =
      t.transform m n f - t.q^n * t.transform m n (fun k => f (k+1)) := by
  have h := sym_back (t.H+1) (fun i => t.weight m n i * f (i+1))
  simp only [show ∀ i : Int, i-1+1=i from fun _ => by omega,
    t.left_zero (m:=m) (i:=-((t.H+1:Nat):Int)-1) (by omega),
    t.right_zero (n:=n) (i:=((t.H+1:Nat):Int)) (by omega),
    Semiring.zero_mul, Semiring.add_zero] at h
  rw [show ∀ x : R, x-0=x from fun _ => by grobner] at h
  unfold transform
  rw [←h,←sym_mul,←sym_mul,←sym_sub]
  apply sym_ext
  intro i
  have := t.weight_right m n i
  grobner

theorem transform_left (m n : Nat) (hm : m ≤ t.H) (hn : n ≤ t.H+1)
    (f : Int → R) :
    (1 - t.q ^ (m+n+1)) * t.transform (m+1) n f =
      t.transform m n f - t.q^(m+1) * t.transform m n (fun k => f (k-1)) := by
  have h := sym_shift (t.H+1) (fun i => t.weight m n i * f (i-1))
  simp only [show ∀ i : Int, i+1-1=i from fun _ => by omega,
    t.right_zero (n:=n) (i:=((t.H+1:Nat):Int)+1) (by omega),
    t.left_zero (m:=m) (i:=-((t.H+1:Nat):Int)) (by omega),
    Semiring.zero_mul, Semiring.add_zero] at h
  rw [show ∀ x : R, x-0=x from fun _ => by grobner] at h
  unfold transform
  rw [←h,←sym_mul,←sym_mul,←sym_sub]
  apply sym_ext
  intro i
  have := t.weight_left m n i
  grobner

theorem transform_mul (m n : Nat) (a : R) (f : Int → R) :
    t.transform m n (fun i => a * f i) = a * t.transform m n f := by
  unfold transform
  rw [←sym_mul]
  apply sym_ext
  intro i
  grobner

theorem transform_sub (m n : Nat) (f g : Int → R) :
    t.transform m n (fun i => f i - g i) = t.transform m n f - t.transform m n g := by
  unfold transform
  rw [←sym_sub]
  apply sym_ext
  intro i
  grobner

theorem cancel_factor {x y : R} (j : Nat) (h : (1-t.q^(j+1))*x = (1-t.q^(j+1))*y) :
    x = y := by
  have a := t.geom_inv trivialChar (j+1) (by omega)
  change (1-t.q^(j+1)*(1:R))*t.geom trivialChar (j+1) = 1 at a
  rw [Semiring.mul_one] at a
  calc
    x = ((1-t.q^(j+1))*x)*t.geom trivialChar (j+1) := by rw [←Semiring.one_mul x] at *; grobner
    _ = y := by rw [h]; grobner

/-- The first n factors ∏_{j=1}^n (1−x q^j). -/
def prod (t : Trunc R) (x : R) : Nat → R
  | 0 => 1
  | n+1 => t.prod x n * (1-t.q^(n+1)*x)

theorem transform_base (u : Char R) (m : Nat) (hm : m ≤ t.H) :
    t.transform m 0 u.val = t.prod (u (-1)) m * t.invE m := by
  induction m with
  | zero => rw [t.transform_origin,u.zero,prod,invE,Semiring.one_mul]
  | succ m ih =>
    have step := t.transform_left m 0 (by omega) (by omega) u.val
    have h : (fun k : Int => u (k-1)) = (fun k => u (-1)*u k) := by
      funext k
      rw [show k-1= -1+k by omega,u.add]
    rw [h,t.transform_mul,ih (by omega)] at step
    apply t.cancel_factor m
    rw [step,prod]
    have b := t.step_invE m
    grobner

theorem transform_char_step (u : Char R) (m n : Nat) (hm : m ≤ t.H) (hn : n ≤ t.H) :
    (1-t.q^(m+n+1)) * t.transform m (n+1) u.val =
      (1-t.q^n*u 1)*t.transform m n u.val := by
  have h : (fun k : Int => u (k+1)) = (fun k => u 1*u k) := by
    funext k
    rw [Int.add_comm,u.add]
  rw [t.transform_right m n (by omega) hn, h, t.transform_mul]
  grobner

theorem transform_char (u : Char R) (m n : Nat) (hm : m ≤ t.H) (hn : n ≤ t.H) :
    t.transform m (n+1) u.val =
      (1-u 1)*t.prod (u (-1)) m*t.prod (u 1) n*t.invE (m+n+1) := by
  apply t.cancel_factor (m+n)
  rw [t.transform_char_step u m n hm hn]
  have b := t.step_invE (m+n)
  induction n with
  | zero =>
    rw [Semiring.pow_zero,t.transform_base u m hm,prod,Nat.add_zero] at *
    grobner
  | succ n ih =>
    have a : t.transform m (n+1) u.val =
        (1-u 1)*t.prod (u (-1)) m*t.prod (u 1) n*t.invE (m+n+1) := by
      apply t.cancel_factor (m+n)
      rw [t.transform_char_step u m n hm (by omega)]
      exact ih (by omega) (t.step_invE (m+n))
    rw [a,prod,show m+(n+1)=m+n+1 by omega] at *
    grobner

end ECDLP.Tate.Trunc
