import Review.formal.TateReciprocal

/-!
# Pole-free regular quotient of finite theta functions
The denominator is represented by 1 + (1−u) times two geometric branches.
One obtains a positive, a negative, and a central family without ever
inverting 1−u, also in the presence of nilpotents.
-/
namespace ECDLP.Tate
open Lean.Grind
set_option autoImplicit false
variable {R : Type} [CommRing R]
attribute [local instance] Semiring.natCast

namespace Char
variable (u : Char R)

def geometric (M : Nat) := total M fun j => u j

theorem geometric_diff (M : Nat) : (1-u 1)*u.geometric M = 1-u M := by
  induction M with
  | zero => rw [geometric,total,Int.natCast_zero,u.zero]; grobner
  | succ m ih =>
    rw [geometric,total,Int.natCast_succ,u.add]
    unfold geometric at ih
    grobner

theorem geometric_one (M : Nat) (h : u 1 = 1) : u.geometric M = (M : R) := by
  induction M with
  | zero => rw [geometric,total,Semiring.natCast_zero]
  | succ m ih =>
    have a := u.natPow 1 m
    rw [Int.mul_one,h] at a
    have b : (1:R)^m = 1 := by
      clear a ih
      induction m with
      | zero => rw [Semiring.pow_zero]
      | succ n ih => rw [Semiring.pow_succ,ih,Semiring.one_mul]
    rw [b] at a
    rw [geometric,total,←a]
    unfold geometric at ih
    rw [ih,Semiring.natCast_add,Semiring.natCast_one]

theorem scale_one (M : Nat) : u.scale M 1 = u M := by
  change u ((M:Int)*1) = u M
  rw [Int.mul_one]

theorem geometric_block (M : Nat) (k : Int) :
    u.geometric M * u.scale M k = total M fun j => u ((M:Int)*k + j) := by
  rw [CommSemiring.mul_comm,geometric,←total_mul]
  apply total_congr
  intro j _
  rw [u.add]
  rfl

end Char
namespace Trunc
variable (t : Trunc R)

theorem dual_pos_final (u : Char R) (r : Nat) (hr : 0 < r) :
    t.dual t.H t.H r * t.fraction u r =
      (t.invE t.H)^2 * (eps r*t.q^triangle r*(1-u 1)*t.geom u r) := by
  have p := triangle_le r
  have h := t.stable_pair (triangle r) ((t.H:Int)+r) ((t.H:Int)-r) (by omega) (by omega)
  rw [t.dual_explicit,t.frac_pos u r hr,tri_neg_nat]
  grobner

theorem dual_neg_final (u : Char R) (r : Nat) (hr : 0 < r) :
    t.dual t.H t.H (-(r:Int)) * t.fraction u (-(r:Int)) =
      (t.invE t.H)^2 * (eps r*t.q^triangle r*(1-u (-1))*t.geom u.rev r) := by
  have p := triangle_le r
  have h := t.stable_pair (triangle r) ((t.H:Int)+ -(r:Int)) ((t.H:Int)- -(r:Int))
    (by omega) (by omega)
  have a : t.q^tri r * t.q^r = t.q^triangle r := by
    have b := tri_step r
    have c := tri_neg (r:Int)
    rw [tri_neg_nat] at c
    rw [←Semiring.pow_add,show tri r + r = triangle r by omega]
  rw [t.dual_explicit,t.frac_neg u r hr,Int.neg_neg,eps_neg]
  grobner

theorem dual_mid_final (u : Char R) :
    t.dual t.H t.H 0 * t.fraction u 0 = (t.invE t.H)^2 := by
  rw [t.dual_explicit,t.fraction_zero,Int.neg_zero,tri_zero,eps_zero,
    Int.add_zero,Int.sub_zero,t.invAt_nat,Semiring.pow_zero]
  grobner

/-- The two geometric parts after removal of the removable pole. -/
def side (u : Char R) (r : Nat) : R :=
  eps r*t.q^triangle r * (t.geom u r - u (-1)*t.geom u.rev r)

def rest (u : Char R) := total t.H (fun i => t.side u (i+1))

theorem side_pair (u : Char R) (r : Nat) (hr : 0 < r) :
    t.dual t.H t.H (-(r:Int))*t.fraction u (-(r:Int)) +
      t.dual t.H t.H r*t.fraction u r =
      (t.invE t.H)^2 * (1-u 1) * t.side u r := by
  rw [t.dual_neg_final u r hr, t.dual_pos_final u r hr,side]
  have a := u.inv 1
  grobner

theorem partial_final (u : Char R) :
    t.partialSum u t.H t.H = (t.invE t.H)^2 * (1+(1-u 1)*t.rest u) := by
  have aux (n : Nat) :
      sym n (fun k => t.dual t.H t.H k*t.fraction u k) =
      (t.invE t.H)^2 * (1+(1-u 1)*total n (fun i => t.side u (i+1))) := by
    induction n with
    | zero => rw [sym,total,t.dual_mid_final]; grobner
    | succ n ih =>
      rw [sym, ih, ←Int.natCast_succ, t.side_pair u (n+1) (by omega),total]
      grobner
  have z : t.side u (t.H+1)=0 := by
    rw [side,t.vanish _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self t.H) (triangle_le _))]
    grobner
  rw [partialSum,aux,total,z,Semiring.add_zero,rest]

/-- The inverse of the pole-free finite product, not of the vanishing theta. -/
theorem inverse_unitPart (u : Char R) :
    t.unitPart u * (1+(1-u 1)*t.rest u) = 1 := by
  have a := t.partial_product u t.H t.H (by omega) (by omega)
  rw [t.partial_final] at a
  rw [unitPart]
  grobner

/-- A regularized theta ratio defined by geometric cancellation and unit products. -/
def regular (u : Char R) (M : Nat) :=
  u.geometric M * t.unitPart (u.scale M) * (1+(1-u 1)*t.rest u)

theorem regular_unitPart (u : Char R) (M : Nat) :
    t.unitPart u * t.regular u M = u.geometric M * t.unitPart (u.scale M) := by
  have a := t.inverse_unitPart u
  rw [regular]
  grobner

theorem regular_mul (u : Char R) (M : Nat) :
    t.theta u * t.regular u M = t.theta (u.scale M) := by
  rw [theta,theta,Semiring.mul_assoc,t.regular_unitPart,u.scale_one]
  have a := u.geometric_diff M
  grobner

theorem prod_one (n : Nat) : t.prod 1 n = t.E n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prod,E,Semiring.mul_one,ih]

theorem unitPart_one (u : Char R) (h : u 1 = 1) : t.unitPart u = 1 := by
  have a := u.inv 1
  rw [h,Semiring.one_mul] at a
  rw [unitPart,h,a,t.prod_one]
  have b := t.cancel_invE t.H
  grobner

theorem regular_one (u : Char R) (M : Nat) (h : u 1=1) : t.regular u M = (M:R) := by
  have a := u.geometric_diff M
  rw [h] at a
  have b : u.scale M 1 = 1 := by rw [u.scale_one]; grobner
  rw [regular,h,u.geometric_one M h,t.unitPart_one _ b]
  grobner

theorem regular_parts (u : Char R) (M : Nat) :
    t.regular u M =
      u.geometric M*t.unitPart (u.scale M) + t.theta (u.scale M)*t.rest u := by
  rw [regular,theta,u.scale_one]
  have a := u.geometric_diff M
  grobner

end Trunc
end ECDLP.Tate
