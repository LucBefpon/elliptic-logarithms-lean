import Review.formal.TateLadder

/-!
# Leading term of the lifted polynomial at the identity
This proves the exact value at e = 0 over arbitrary rings. In particular
no division by a coordinate of a vanishing point is justified or used.
-/
namespace ECDLP.Tate.Cubic
open Lean.Grind
set_option autoImplicit false
attribute [local instance] Semiring.natCast
variable {R : Type} [CommRing R] (C : Cubic R)

/-- Squared multiplier and homogeneous powers on the identity fibre. -/
def atHit (x : R) (n : Nat) : Coordinate R :=
  ⟨(n:R)^2 * x^(n*n-1), x^(n*n)⟩

def g (j : Nat) := j*j+j*j+2*j

theorem g_eq (j : Nat) : (2*j+1)*(2*j+1)=2*g j+1 := by
  unfold g
  grobner

theorem even_atHit (x : R) (j : Nat) (hj : 0<j) :
    C.climbEven 0 (atHit x j) = atHit x (2*j) := by
  have pos : 0<j*j := Nat.mul_pos hj hj
  have p : (2*j)*(2*j)=j*j+j*j+j*j+j*j := by grobner
  have a : x^((2*j)*(2*j)-1) = x^(j*j-1)*(x^(j*j))^3 := by
    rw [show (2*j)*(2*j)-1 = j*j-1+j*j+j*j+j*j by omega,
      Semiring.pow_add,Semiring.pow_add,Semiring.pow_add]
    grobner
  have b : x^((2*j)*(2*j)) = (x^(j*j))^4 := by
    rw [p,Semiring.pow_add,Semiring.pow_add,Semiring.pow_add]
    grobner
  apply Coordinate.ext
  · simp only [climbEven,atHit,norm,Coordinate.expand,Semiring.zero_mul,
      Semiring.natCast_mul, a]
    grobner
  · simp only [climbEven,atHit,dbl,Coordinate.expand,Semiring.zero_mul,b]
    grobner

theorem atHit_products (x : R) (j : Nat) :
    (atHit x (j+1)).e * (atHit x j).h = ((j:R)+1)^2 * x^g j ∧
    (atHit x (j+1)).h * (atHit x j).e = (j:R)^2 * x^g j ∧
    (atHit x (j+1)).h * (atHit x j).h = x^g j * x := by
  have p : (j+1)*(j+1) = j*j+2*j+1 := by grobner
  have q : g j = j*j+j*j+2*j := rfl
  simp only [atHit,Semiring.natCast_succ]
  refine ⟨?_,?_,?_⟩
  · rw [show g j = ((j+1)*(j+1)-1)+j*j by omega,
      Semiring.pow_add x ((j+1)*(j+1)-1)]
    grobner
  · by_cases z : j=0
    · rw [z,Semiring.natCast_zero]
      grobner
    have b := Nat.mul_pos (Nat.pos_of_ne_zero z) (Nat.pos_of_ne_zero z)
    rw [show g j = (j+1)*(j+1)+(j*j-1) by omega,
      Semiring.pow_add x ((j+1)*(j+1))]
    grobner
  · rw [←Semiring.pow_add,←Semiring.pow_succ,
      show (j+1)*(j+1)+j*j=g j+1 by omega]

theorem det_atHit (x : R) (j : Nat) :
    (atHit x (j+1)).det (atHit x j) = ((2*j+1:Nat):R) * x^g j := by
  obtain ⟨a,b,-⟩ := atHit_products x j
  rw [Coordinate.det,a,b,Semiring.natCast_succ,Semiring.natCast_mul]
  grobner

theorem odd_atHit (x : R) (j : Nat) :
    C.climbOdd ⟨0,x⟩ (atHit x (j+1)) (atHit x j) = atHit x (2*j+1) := by
  obtain ⟨a,b,d⟩ := atHit_products x j
  have e : x^((2*j+1)*(2*j+1)-1) = (x^g j)^2 := by
    rw [g_eq,Nat.add_sub_cancel,show 2*g j=g j+g j by omega,Semiring.pow_add]
    grobner
  have h : x^((2*j+1)*(2*j+1)) = (x^g j)^2*x := by
    rw [g_eq,Semiring.pow_succ x (2*g j), show 2*g j=g j+g j by omega,Semiring.pow_add]
    grobner
  apply Coordinate.ext
  · dsimp only [climbOdd]
    rw [det_atHit]
    change _ = ((2*j+1:Nat):R)^2*x^((2*j+1)*(2*j+1)-1)
    rw [e]
    grobner
  · dsimp only [climbOdd,mixedReduced]
    rw [det_atHit]
    change _ = x^((2*j+1)*(2*j+1))
    rw [h,Semiring.natCast_succ,Semiring.natCast_mul]
    grobner

theorem ladder_atHit (x : R) (n : Nat) : C.ladder ⟨0,x⟩ n = atHit x n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n=0
    · rw [z,C.ladder_zero]
      apply Coordinate.ext <;>
        simp only [atHit,Coordinate.zero,Semiring.natCast_zero,Nat.zero_mul,Semiring.pow_zero] <;>
        grobner
    by_cases one : n=1
    · rw [one,C.ladder_one]
      apply Coordinate.ext <;>
        simp only [atHit,Semiring.natCast_one,Nat.one_mul,Nat.sub_self,Semiring.pow_zero] <;>
        grobner
    by_cases e : n%2=0
    · rw [show n=2*(n/2) by omega,C.ladder_even _ _ (by omega),ih _ (by omega)]
      exact C.even_atHit x _ (by omega)
    rw [show n=2*(n/2)+1 by omega,C.ladder_odd _ _ (by omega),
      ih (n/2+1) (by omega),ih (n/2) (by omega)]
    exact C.odd_atHit x _

theorem odd_at_zero (x : R) (j : Nat) :
    C.odd ⟨0,x⟩ j = ((2*j+1:Nat):R) * x^g j := by
  rw [odd,C.ladder_atHit,C.ladder_atHit,det_atHit]

end ECDLP.Tate.Cubic
