import Review.formal.TateTheta

/-!
# Theta and the pole-free factor
The Jacobi expansion and the paired expansion of Θ(u)/(1−u) are proved
by finite sums. The latter is a product identity *including* at u=1,
even in rings with zero divisors.
-/
namespace ECDLP.Tate
open Lean.Grind
set_option autoImplicit false
variable {R : Type} [CommRing R]

namespace Char
variable (u : Char R)

/-- The unique sequence with primitive 0 at 0 and step −u^k. -/
def primitive (k : Int) : R :=
  if k < 0 then total (-k).toNat (fun j => u (-(j:Int)-1))
           else -total k.toNat (fun j => u j)

theorem primitive_succ (k : Int) :
    u.primitive (k+1) = u.primitive k - u k := by
  by_cases h : 0 ≤ k
  · rw [primitive,ite_eq_right (by omega),primitive,ite_eq_right (by omega),
      show (k+1).toNat=k.toNat+1 by omega,total,show (k.toNat:Int)=k by omega]
    grobner
  by_cases h' : k = -1
  · rw [h']; simp [primitive,total]; grobner
  rw [primitive,ite_eq_left (by omega),primitive,ite_eq_left (by omega),
    show (-k).toNat=(-(k+1)).toNat+1 by omega, total,
    show -(((-(k+1)).toNat:Int))-1=k by omega]
  grobner

theorem primitive_pair (l : Nat) :
    u.primitive (-(l:Int)) - u.primitive ((l:Int)+1) = sym l u.val := by
  induction l with
  | zero =>
    rw [Int.natCast_zero,Int.neg_zero,u.primitive_succ,sym]
    grobner
  | succ l ih =>
    have a := u.primitive_succ (-((l:Int)+1))
    rw [show -((l:Int)+1)+1= -(l:Int) by omega] at a
    rw [Int.natCast_succ,u.primitive_succ ((l:Int)+1),sym]
    grobner
end Char

namespace Trunc
variable (t : Trunc R)

/-- Beyond the truncation order, changing an inverse q-product has no effect. -/
theorem stable_step (a n : Nat) (h : t.H ≤ a+n) :
    t.q^a * t.invE (n+1) = t.q^a * t.invE n := by
  have z : t.q^a * t.q^(n+1)=0 := by
    rw [←Semiring.pow_add,t.vanish _ (by omega)]
  rw [←t.step_invE n]
  grobner

theorem stable_add (a n d : Nat) (h : t.H ≤ a+n) :
    t.q^a * t.invE (n+d) = t.q^a * t.invE n := by
  induction d with
  | zero => rfl
  | succ d ih => rw [←Nat.add_assoc, t.stable_step _ _ (by omega), ih]

theorem stable (a : Nat) (i : Int) (h : (t.H:Int) ≤ (a:Int)+i) :
    t.q^a * t.invAt i = t.q^a * t.invE t.H := by
  by_cases neg : i<0
  · rw [t.vanish a (by omega)]; grobner
  rw [invAt,ite_eq_right neg,←t.stable_add a i.toNat t.H (by omega),
    Nat.add_comm i.toNat t.H,t.stable_add a t.H i.toNat (by omega)]

theorem stable_large (n : Nat) (h : t.H ≤ n) : t.invE n = t.invE t.H := by
  have a := t.stable 0 n (by omega)
  rw [t.invAt_nat,Semiring.pow_zero,Semiring.one_mul,Semiring.one_mul] at a
  exact a

theorem stable_pair (a : Nat) (i j : Int) (hi : (t.H:Int) ≤ (a:Int)+i)
    (hj : (t.H:Int) ≤ (a:Int)+j) :
    t.q^a * t.invAt i * t.invAt j = t.q^a * (t.invE t.H)^2 := by
  rw [t.stable a i hi,Semiring.mul_assoc,CommSemiring.mul_comm (t.invE t.H),
    ←Semiring.mul_assoc,t.stable a j hj]
  grobner

theorem final_weight (k : Int) : t.weight t.H (t.H+1) k =
    (t.invE t.H)^2 * (eps k * t.q^tri k) := by
  have h := tri_lower k
  have p := t.stable_pair (tri k) ((t.H:Int)+k) (((t.H+1:Nat):Int)-k)
    (by omega) (by omega)
  unfold weight
  grobner

def laurent (f : Int → R) : R :=
  sym (t.H+1) fun k => eps k * t.q^tri k * f k

theorem final_transform (f : Int → R) :
    t.transform t.H (t.H+1) f = (t.invE t.H)^2 * t.laurent f := by
  unfold transform laurent
  rw [←sym_mul]
  apply sym_ext
  intro i
  rw [t.final_weight]
  grobner

/-- The finite product with the factor 1−u omitted. -/
def unitPart (u : Char R) : R :=
  t.prod (u (-1)) t.H * t.prod (u 1) t.H * (t.invE t.H)^2

def theta (u : Char R) := (1-u 1)*t.unitPart u

def c : R := (t.invE t.H)^3

theorem theta_expansion (u : Char R) : t.theta u = t.c * t.laurent u.val := by
  have h := t.transform_char u t.H t.H (by omega) (by omega)
  rw [t.final_transform, t.stable_large (t.H+t.H+1) (by omega)] at h
  unfold theta unitPart c
  grobner

theorem primitive_right (u : Char R) (m n : Nat) (hm : m ≤ t.H) (hn : n ≤ t.H) :
    (1-t.q^(m+n+1))*t.transform m (n+1) u.primitive =
      (1-t.q^n)*t.transform m n u.primitive + t.q^n*t.transform m n u.val := by
  have h : (fun k : Int => u.primitive (k+1)) = (fun k => u.primitive k - u k) :=
    funext u.primitive_succ
  rw [t.transform_right m n (by omega) hn,h,t.transform_sub]
  grobner

theorem transform_primitive (u : Char R) (m n : Nat) (hm : m ≤ t.H) (hn : n ≤ t.H) :
    t.transform m (n+1) u.primitive =
      t.prod (u (-1)) m * t.prod (u 1) n * t.invE (m+n+1) := by
  induction n with
  | zero =>
    apply t.cancel_factor (m+0)
    rw [t.primitive_right u m 0 hm (by omega), Semiring.pow_zero,
      t.transform_base u m hm, prod, Nat.add_zero]
    have b := t.step_invE m
    grobner
  | succ n ih =>
    apply t.cancel_factor (m+(n+1))
    rw [t.primitive_right u m (n+1) hm hn, ih (by omega), t.transform_char u m n hm (by omega),
      prod,show m+(n+1)=m+n+1 by omega]
    have b := t.step_invE (m+n+1)
    grobner

theorem unitPart_expansion (u : Char R) : t.unitPart u = t.c * t.laurent u.primitive := by
  have h := t.transform_primitive u t.H t.H (by omega) (by omega)
  rw [t.final_transform, t.stable_large (t.H+t.H+1) (by omega)] at h
  unfold unitPart c
  grobner

/-- Pair k = −l with k = l+1. -/
theorem paired (f : Int → R) (n : Nat) :
    sym n (fun k => eps k * t.q ^ tri k * f k) +
      eps ((n:Int)+1) * t.q ^ tri ((n:Int)+1) * f ((n:Int)+1) =
    total (n+1) (fun l => eps l * t.q ^ triangle l * (f (-(l:Int)) - f ((l:Int)+1))) := by
  induction n with
  | zero =>
    rw [sym,total,total,Int.natCast_zero,Int.neg_zero,eps_step,show tri (0+1) = 0 from rfl,
      tri_zero,show triangle 0=0 from rfl]
    grobner
  | succ n ih =>
    rw [sym,total,←ih,←Int.natCast_succ,tri_neg_nat (n+1),eps_neg,eps_step (((n+1:Nat)):Int),
      tri_nat_succ (n+1)]
    grobner

theorem laurent_pair (f : Int → R) :
    t.laurent f =
    total (t.H+1) (fun l => eps l * t.q ^ triangle l * (f (-(l:Int)) - f ((l:Int)+1))) := by
  rw [←t.paired, laurent, sym, ←Int.natCast_succ,
    tri_neg_nat, t.vanish _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self t.H) (triangle_le _))]
  grobner

/-- The paired divided difference is a genuine polynomial at every unit. -/
theorem unitPart_pair (u : Char R) :
    t.unitPart u = t.c * total (t.H+1) (fun l => eps l * t.q ^ triangle l * sym l u.val) := by
  rw [t.unitPart_expansion, t.laurent_pair]
  simp only [u.primitive_pair]

end Trunc
end ECDLP.Tate
