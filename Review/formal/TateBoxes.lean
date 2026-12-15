import Review.formal.TateQuotient
import Review.formal.TateReindex

/-!
# Exact rectangular expansion
A single ordinary theta factor uses one integer index.  A regular ratio
uses two central rectangles and a pair of signed side rectangles.  In
each case at most three indices are needed, the exponent of q is an
integer-valued quadratic and the Laurent index is affine-linear.
-/
namespace ECDLP.Tate.Trunc
open Lean.Grind
set_option autoImplicit false
variable {R : Type} [CommRing R] (t : Trunc R)

/-- One central term. Take l=i+j+e, v=i−j, k=0,...,M−1. -/
def centralTerm (u : Char R) (M l : Nat) (v : Int) (k : Nat) :=
  eps l * t.q^triangle l * u ((M:Int)*v+k)

def centralRow (u : Char R) (M l : Nat) (v : Int) :=
  total M (t.centralTerm u M l v)

def centralBox (u : Char R) (M e : Nat) :=
  rectangle t.H (t.centralRow u M) e

/-- Pair the terms at the two nonzero partial-fraction indices ±(i+1).
The geometric index is zero-based on both sides. -/
def sideTerm (u : Char R) (M : Nat) (a : Int) (i j : Nat) :=
  let r := i+1
  eps a * eps r * t.q ^ (tri a + triangle r + r*j) *
    (u ((M:Int)*a+j) - u ((M:Int)*a-j-1))

def sideBoxes (u : Char R) (M : Nat) :=
  sym (t.H+1) fun a =>
    total t.H fun i =>
      total (t.H+1) (t.sideTerm u M a i)

theorem central_row (u : Char R) (M l : Nat) (v : Int) :
    t.centralRow u M l v =
      eps l * t.q^triangle l * (u.geometric M * u.scale M v) := by
  rw [centralRow,u.geometric_block,←total_mul]
  rfl

theorem central_pair (u : Char R) (M : Nat) :
    u.geometric M * t.unitPart (u.scale M) =
      t.c * (t.centralBox u M 0 + t.centralBox u M 1) := by
  have z (l : Nat) (hl : t.H < l) (v : Int) : t.centralRow u M l v = 0 := by
    rw [t.central_row,t.vanish _ (Nat.lt_of_lt_of_le hl (triangle_le l))]
    grobner
  rw [centralBox,centralBox,←two_boxes t.H (t.centralRow u M) z,
    t.unitPart_pair,←Semiring.mul_assoc,CommSemiring.mul_comm (u.geometric M),
    Semiring.mul_assoc,←total_mul]
  apply congrArg (t.c * ·)
  apply total_congr
  intro l _
  rw [←sym_mul,←sym_mul]
  apply sym_ext
  intro i
  rw [t.central_row]
  grobner

theorem side_row (u : Char R) (M : Nat) (a : Int) (i : Nat) :
    total (t.H+1) (t.sideTerm u M a i) =
      eps a*t.q^tri a * u.scale M a * t.side u (i+1) := by
  simp only [side, geom]
  rw [←total_mul,←total_sub,←total_mul,←total_mul]
  apply total_congr
  intro j _
  unfold sideTerm
  dsimp
  rw [Semiring.pow_add,Semiring.pow_add,
    show (M:Int)*a-j-1=(M:Int)*a+(-1+ -(j:Int)) by omega,
    u.add ((M:Int)*a) (j:Int),u.add ((M:Int)*a) (-1+ -(j:Int)),u.add (-1) (-(j:Int))]
  simp only [Char.rev,Char.scale]
  grobner

theorem side_pair_sum (u : Char R) (M : Nat) :
    t.theta (u.scale M) * t.rest u = t.c * t.sideBoxes u M := by
  rw [t.theta_expansion,Semiring.mul_assoc]
  apply congrArg (t.c * ·)
  unfold laurent sideBoxes
  rw [CommSemiring.mul_comm, ←sym_mul]
  apply sym_ext
  intro a
  rw [CommSemiring.mul_comm,rest,←total_mul]
  apply total_congr
  intro i _
  exact (t.side_row u M a i).symm

/-- End-to-end finite Laurent-to-box identity for the regular quotient.
This is valid without restrictions on the characteristic or on u−1. -/
theorem regular_boxes (u : Char R) (M : Nat) :
    t.regular u M =
      t.c * (t.centralBox u M 0 + t.centralBox u M 1 + t.sideBoxes u M) := by
  rw [t.regular_parts,t.central_pair,t.side_pair_sum,←Semiring.left_distrib]

/-- Explicit signed power identities. Multiplying by two makes all
coefficients integral, including the triangular exponents. -/
theorem central_degrees (M i j e k : Nat) :
    2*triangle (i+j+e) = (i+j+e)*(i+j+e+1) ∧
    (M:Int)*((i:Int)-j)+k = (M:Int)*i-(M:Int)*j+k :=
  ⟨triangle_double _, by grobner⟩

theorem side_degrees (M : Nat) (a : Int) (i j : Nat) :
    2*((tri a+triangle (i+1)+(i+1)*j:Nat):Int) =
      a*(a-1)+((i:Int)+1)*(i+2)+2*((i:Int)+1)*j ∧
    (M:Int)*a-j-1=(M:Int)*a-(j+1) := by
  have h : 2*(triangle (i+1):Int)=((i:Int)+1)*(i+2) := by
    have d := triangle_double (i+1)
    have d' : 2*(triangle (i+1):Int)=((i:Int)+1)*((i:Int)+1+1) := by exact_mod_cast d
    rw [d']; grobner
  have b := tri_double a
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one]
  constructor <;> grobner

end ECDLP.Tate.Trunc
