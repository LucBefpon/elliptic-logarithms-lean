import Std

/-!
# Finite Tate identities
Elementary summation, integer characters, and nilpotent geometric series.
All computations take place in a commutative ring. In particular no assumption
about invertibility of 1 − u appears in this development.
-/
namespace ECDLP.Tate
open Lean.Grind
set_option autoImplicit false

variable {R : Type} [CommRing R]

/-- The first n terms of a finite sequence. -/
def total : Nat → (Nat → R) → R
  | 0, _ => 0
  | n+1, f => total n f + f n

theorem total_congr {n : Nat} {f g : Nat → R}
    (h : ∀ i, i < n → f i = g i) : total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih (fun i t => h i (by omega)), h n (by omega)]

theorem total_zero (n : Nat) : total n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, ih, Semiring.add_zero]

theorem total_add (n : Nat) (f g : Nat → R) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rw [total, total, total, Semiring.add_zero]
  | succ n ih => rw [total, total, total, ih]; grobner

theorem total_sub (n : Nat) (f g : Nat → R) :
    total n (fun i => f i - g i) = total n f - total n g := by
  induction n with
  | zero => rw [total, total, total]; grobner
  | succ n ih => rw [total, total, total, ih]; grobner

theorem total_mul (n : Nat) (x : R) (f : Nat → R) :
    total n (fun i => x * f i) = x * total n f := by
  induction n with
  | zero => rw [total, total, Semiring.mul_zero]
  | succ n ih => rw [total, total, ih, Semiring.left_distrib]

theorem total_total (m n : Nat) (f : Nat → Nat → R) :
    total m (fun i => total n (f i)) =
      total n (fun j => total m (fun i => f i j)) := by
  induction m with
  | zero => simp only [total, total_zero]
  | succ m ih => simp only [total, ih, total_add]

theorem total_step (n : Nat) (f : Nat → R) :
    total (n+1) f = f 0 + total n (fun i => f (i+1)) := by
  induction n with
  | zero => simp only [total]; grobner
  | succ n ih =>
    rw [total, ih, Semiring.add_assoc]; rfl

/-- Sum over the symmetric interval [-n,n]. -/
def sym : Nat → (Int → R) → R
  | 0, f => f 0
  | n+1, f => sym n f + (f (-(n+1 : Int)) + f (n+1))

theorem sym_congr {n : Nat} {f g : Int → R}
    (h : ∀ i : Int, -(n : Int) ≤ i → i ≤ n → f i = g i) : sym n f = sym n g := by
  induction n with
  | zero => exact h 0 (by omega) (by omega)
  | succ n ih =>
    rw [sym, sym, ih (fun i a b => h i (by omega) (by omega)),
      h (-(n+1 : Int)) (by omega) (by omega), h ((n : Int)+1) (by omega) (by omega)]

theorem sym_ext (n : Nat) {f g : Int → R} (h : ∀ i, f i = g i) :
    sym n f = sym n g := sym_congr (fun i _ _ => h i)

theorem sym_zero (n : Nat) : sym n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sym, ih, Semiring.add_zero, Semiring.add_zero]

theorem sym_add (n : Nat) (f g : Int → R) :
    sym n (fun i => f i + g i) = sym n f + sym n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sym, sym, sym, ih]; grobner

theorem sym_sub (n : Nat) (f g : Int → R) :
    sym n (fun i => f i - g i) = sym n f - sym n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sym, sym, sym, ih]; grobner

theorem sym_mul (n : Nat) (x : R) (f : Int → R) :
    sym n (fun i => x * f i) = x * sym n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sym, sym, ih]; grobner

theorem sym_neg (n : Nat) (f : Int → R) : sym n (fun i => f (-i)) = sym n f := by
  induction n with
  | zero => rw [sym, sym, Int.neg_zero]
  | succ n ih => rw [sym, sym, ih, Int.neg_neg]; grobner

theorem sym_shift (n : Nat) (f : Int → R) :
    sym n (fun i => f (i+1)) =
      sym n f + f ((n : Int)+1) - f (-(n : Int)) := by
  induction n with
  | zero => simp only [sym,Int.natCast_zero,Int.neg_zero]; grobner
  | succ n ih =>
    rw [sym, sym, ih, Int.natCast_succ,
      show -((n:Int)+1)+1 = -(n:Int) by omega]
    grobner

theorem sym_back (n : Nat) (f : Int → R) :
    sym n (fun i => f (i-1)) =
      sym n f + f (-(n : Int)-1) - f (n : Int) := by
  have h := sym_shift n (fun i => f (i-1))
  simp only [show ∀ i : Int, i+1-1=i from fun _ => by omega] at h
  grobner

/-- A multiplicative character of the additive integers, i.e. all Laurent
powers of a unit together with the exponent law. -/
structure Char (R : Type) [CommRing R] where
  val : Int → R
  zero : val 0 = 1
  add : ∀ i j, val (i+j) = val i * val j

instance : CoeFun (Char R) (fun _ => Int → R) := ⟨Char.val⟩

def trivialChar : Char R := ⟨fun _ => 1, rfl, fun _ _ => (Semiring.one_mul 1).symm⟩

namespace Char
def rev (u : Char R) : Char R where
  val i := u (-i)
  zero := u.zero
  add i j := by rw [show -(i+j) = -i + -j by omega, u.add]

def scale (u : Char R) (M : Nat) : Char R where
  val i := u ((M : Int)*i)
  zero := by rw [Int.mul_zero,u.zero]
  add i j := by rw [Int.mul_add,u.add]

theorem inv (u : Char R) (i : Int) : u i * u (-i) = 1 := by
  rw [← u.add, show i + -i=0 by omega, u.zero]

theorem natPow (u : Char R) (i : Int) (n : Nat) : (u i)^n = u ((n:Int)*i) := by
  induction n with
  | zero => rw [Semiring.pow_zero,Int.natCast_zero,Int.zero_mul,u.zero]
  | succ n ih =>
    rw [Semiring.pow_succ,ih,Int.natCast_succ,Int.add_mul,Int.one_mul,u.add]
end Char

def eps (k : Int) : R := if k % 2 = 0 then 1 else -1

theorem eps_zero : eps 0 = (1 : R) := by simp [eps]

theorem eps_neg (k : Int) : eps (-k) = (eps k : R) := by
  unfold eps
  rw [show (-k)%2=k%2 by omega]

theorem eps_step (k : Int) : eps (k+1) = -(eps k : R) := by
  unfold eps
  split <;> split <;> first | omega | grobner

theorem eps_back (k : Int) : eps (k-1) = -(eps k : R) := by
  rw [show k-1 = -(-k+1) by omega, eps_neg, eps_step, eps_neg]

/-- Triangular numbers and k(k−1)/2 for signed k. -/
def triangle : Nat → Nat
  | 0 => 0
  | n+1 => triangle n + (n+1)

theorem triangle_double (n : Nat) : 2*triangle n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [triangle,Nat.mul_add,ih]; grobner

theorem triangle_le (n : Nat) : n ≤ triangle n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => rw [triangle]; omega

def tri (k : Int) : Nat :=
  if k ≤ 0 then triangle (-k).toNat else triangle (k-1).toNat

theorem tri_neg_nat (k : Nat) : tri (-(k:Int)) = triangle k := by
  rw [tri, ite_eq_left (by omega), Int.neg_neg, Int.toNat_natCast]

theorem tri_nat_succ (k : Nat) : tri ((k:Int)+1) = triangle k := by
  rw [tri, ite_eq_right (by omega), show (k:Int)+1-1=k by omega, Int.toNat_natCast]

theorem tri_zero : tri 0 = 0 := rfl

theorem tri_double (k : Int) : 2 * (tri k : Int) = k*(k-1) := by
  unfold tri
  split
  · have a := triangle_double (-k).toNat
    have b : 2 * (triangle (-k).toNat : Int) =
        ((-k).toNat:Int)*(((-k).toNat:Int)+1) := by exact_mod_cast a
    rw [b,show ((-k).toNat:Int) = -k by omega]; grobner
  · have a := triangle_double (k-1).toNat
    have b : 2 * (triangle (k-1).toNat : Int) =
        ((k-1).toNat:Int)*(((k-1).toNat:Int)+1) := by exact_mod_cast a
    rw [b,show ((k-1).toNat:Int) = k-1 by omega]; grobner

theorem tri_step (k : Int) : (tri (k+1) : Int) = tri k + k := by
  have a := tri_double k
  have b := tri_double (k+1)
  have c : (k+1)*(k+1-1) = k*(k-1)+2*k := by grobner
  omega

theorem tri_neg (k : Int) : tri (-k) = tri (k+1) := by
  have a := tri_double (-k)
  have b := tri_double (k+1)
  have c : -k*(-k-1) = (k+1)*(k+1-1) := by grobner
  omega

theorem tri_lower (k : Int) : -k ≤ (tri k:Int) ∧ k-1 ≤ (tri k:Int) := by
  unfold tri
  split
  · have := triangle_le (-k).toNat
    omega
  · have := triangle_le (k-1).toNat
    omega

/-- A distinguished nilpotent q.  H may be zero. -/
structure Trunc (R : Type) [CommRing R] where
  q : R
  H : Nat
  nil : q ^ (H+1) = 0

namespace Trunc
variable (t : Trunc R)

theorem vanish (n : Nat) (hn : t.H < n) : t.q ^ n = 0 := by
  rw [show n = t.H + 1 + (n - (t.H+1)) by omega, Semiring.pow_add, t.nil, Semiring.zero_mul]

def geom (u : Char R) (k : Nat) : R :=
  total (t.H+1) fun j => t.q ^ (k*j) * u j

theorem geom_inv (u : Char R) (k : Nat) (hk : 0 < k) :
    (1 - t.q ^ k * u 1) * t.geom u k = 1 := by
  have step (j : Nat) :
      (1 - t.q ^ k * u 1) * (t.q ^ (k*j) * u j) =
        t.q ^ (k*j) * u j - t.q ^ (k*(j+1)) * u (j+1 : Nat) := by
    rw [Nat.mul_succ, Semiring.pow_add, Int.natCast_succ, u.add]
    grobner
  have tel (n : Nat) : (1 - t.q ^ k * u 1) *
      total n (fun j => t.q ^ (k*j) * u j) =
        1 - t.q ^ (k*n) * u n := by
    induction n with
    | zero =>
      rw [total, Nat.mul_zero, Semiring.pow_zero, Int.natCast_zero, u.zero]; grobner
    | succ n ih => rw [total, Semiring.left_distrib, ih, step]; grobner
  have h : t.H < k*(t.H+1) := by
    have := Nat.mul_le_mul_right (t.H+1) hk
    omega
  rw [geom, tel, t.vanish _ h, Semiring.zero_mul]; grobner

/-- The inverse of the finite product of the first n factors 1−q^i. -/
def invE (t : Trunc R) : Nat → R
  | 0 => 1
  | n+1 => t.invE n * t.geom trivialChar (n+1)

def E (t : Trunc R) : Nat → R
  | 0 => 1
  | n+1 => t.E n * (1 - t.q ^ (n+1))

theorem step_invE (n : Nat) : (1 - t.q ^ (n+1)) * t.invE (n+1) = t.invE n := by
  have h := t.geom_inv trivialChar (n+1) (by omega)
  change (1-t.q^(n+1)*(1:R))*t.geom trivialChar (n+1) = 1 at h
  rw [Semiring.mul_one] at h
  rw [invE]
  grobner

theorem cancel_invE (n : Nat) : t.E n * t.invE n = 1 := by
  induction n with
  | zero => rw [E, invE, Semiring.one_mul]
  | succ n ih => rw [E, Semiring.mul_assoc, t.step_invE, ih]

/-- Zero extension of the inverse product to all signed lower indices. -/
def invAt (i : Int) := if i < 0 then (0 : R) else t.invE i.toNat

theorem invAt_neg {i : Int} (h : i < 0) : t.invAt i = 0 := by rw [invAt,ite_eq_left h]

theorem invAt_nat (n : Nat) : t.invAt n = t.invE n := by
  rw [invAt, ite_eq_right (by omega), Int.toNat_natCast]

theorem invAt_zero : t.invAt 0 = 1 := by rw [invAt, ite_eq_right (by omega)]; rfl

theorem invAt_step {i : Int} (hi : 0 ≤ i) :
    (1 - t.q ^ i.toNat) * t.invAt i = t.invAt (i-1) := by
  by_cases hz : i = 0
  · rw [hz, t.invAt_neg (i:=0-1) (by omega), Int.toNat_zero, Semiring.pow_zero]; grobner
  · have p : 0 < i.toNat := by omega
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p)
    rw [invAt, ite_eq_right (by omega), hn, t.step_invE,
      invAt, ite_eq_right (by omega), show (i-1).toNat = n by omega]

end Trunc
end ECDLP.Tate
