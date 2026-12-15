import Review.formal.TateFamily
import Review.formal.TateQuotient
import Review.formal.TateSpecial

/-!
# Odd quotient on a chart with cancellable denominator
The noncancellable case is obtained later by Laurent specialization.
-/
namespace ECDLP.Tate
open Lean.Grind
set_option autoImplicit false
variable {R : Type} [CommRing R]

namespace Char
variable (x : Char R)

theorem scale_zero : x.scale 0=trivialChar := by
  apply Char.ext
  intro i
  change x (((0:Nat):Int)*i) = 1
  rw [Int.natCast_zero,Int.zero_mul,x.zero]

theorem scale_single : x.scale 1=x := by
  apply Char.ext
  intro i
  change x (((1:Nat):Int)*i) = x i
  rw [Int.natCast_one,Int.one_mul]

theorem scale_add (a b : Nat) : x.scale (a+b) = x.scale a * x.scale b := by
  apply Char.ext
  intro i
  simp only [scale,mul_val,Int.natCast_add,Int.add_mul,x.add]

theorem scale_twice (a : Nat) : x.scale (2*a) = x.scale a * x.scale a := by
  rw [show 2*a=a+a by omega,x.scale_add]

theorem scale_adj (j : Nat) : x.scale (2*j+1) = x.scale (j+1)*x.scale j := by
  rw [show 2*j+1=j+1+j by omega,x.scale_add]

theorem scale_adj_sub (j : Nat) : x.scale (j+1)*(x.scale j).rev = x.scale 1 := by
  rw [show j+1=1+j by omega,x.scale_add,Char.mul_assoc,Char.mul_rev,Char.mul_trivial]

theorem scale_comm (a b : Nat) : (x.scale a).scale b = (x.scale b).scale a := by
  apply Char.ext
  intro i
  simp only [scale,←Int.mul_assoc,Int.mul_comm (a:Int) (b:Int)]
end Char

namespace Trunc
variable (t : Trunc R)

/-- The regularized ratio in the half-argument normalization. -/
def ratio (x : Char R) (m : Nat) :=
  x (1-(m:Int)) * t.regular (x.scale 2) m

theorem half_ratio (x : Char R) (m : Nat) :
    t.half x * t.ratio x m = t.half (x.scale m) := by
  have a : x (-1)*x (1-(m:Int)) = (x.scale m) (-1) := by
    rw [←x.add]
    change x (-1+(1-(m:Int)))=x ((m:Int)*(-1))
    rw [show -1+(1-(m:Int))=(m:Int)*(-1) by omega]
  rw [half,half,ratio,Char.scale_comm x m 2,←t.regular_mul (x.scale 2) m,←a]
  grobner

namespace Anchors
variable {t : Trunc R} (A : t.Anchors)

def orbit (x : Char R) (r z L : R) (n : Nat) :=
  ((A.coord (x.scale n)).change r z).scale (L^(n*n))

theorem orbit_base (x : Char R) (r z L : R) :
    A.orbit x r z L 1 = ((A.coord x).change r z).scale L := by
  rw [orbit,x.scale_single,Nat.one_mul,Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]

theorem scale_even (L : R) (j : Nat) : L^(2*j*(2*j))=(L^(j*j))^4 := by
  rw [show 2*j*(2*j)=j*j+j*j+j*j+j*j by grobner,
    Semiring.pow_add,Semiring.pow_add,Semiring.pow_add]
  grobner

theorem scale_odd (L : R) (j : Nat) :
    L^((2*j+1)*(2*j+1))*L^(1*1) = (L^((j+1)*(j+1)))^2*(L^(j*j))^2 := by
  rw [←Semiring.pow_add,
    show (2*j+1)*(2*j+1)+1*1=(j+1)*(j+1)+(j+1)*(j+1)+j*j+j*j by grobner,
    Semiring.pow_add,Semiring.pow_add,Semiring.pow_add]
  grobner

theorem orbit_sequence (x : Char R) {s r : R} (inv : s*r=1) (z L : R) :
    (A.curve.change s z).Sequence (A.orbit x r z L) := by
  constructor
  · rw [orbit,x.scale_zero,A.coord_zero,Coordinate.change_zero,
      Nat.zero_mul,Semiring.pow_zero,Coordinate.scale_zero]
  · intro j
    rw [orbit,orbit,x.scale_twice,A.coord_double,scale_even,
      Cubic.scale_dbl,Cubic.change_dbl _ _ _ inv]
  · intro j
    have h := (A.coord_rel (x.scale (j+1)) (x.scale j)).change z inv
    rw [←x.scale_adj,x.scale_adj_sub] at h
    exact h.scale (scale_odd L j)

theorem orbit_det (x : Char R) (r z L : R) (j : Nat) :
    (A.orbit x r z L (j+1)).det (A.orbit x r z L j) =
      L*r*t.E2 x * (L^Cubic.g j * t.ratio x (2*j+1)) := by
  unfold orbit
  rw [Coordinate.det_scale,Coordinate.change_det,A.coord_det,D,
    ←x.scale_adj,x.scale_adj_sub,x.scale_single,←t.half_ratio,←Semiring.pow_add,
    show (j+1)*(j+1)+j*j=Cubic.g j+1 by unfold Cubic.g; grobner,
    Semiring.pow_succ L (Cubic.g j),E2]
  grobner

theorem odd_regular (x : Char R) {s r : R} (inv : s*r=1) (z L : R)
    (hL : Regular L) (hx : Regular (t.E2 x)) (j : Nat) :
    (A.curve.change s z).odd (((A.coord x).change r z).scale L) j =
      L^Cubic.g j * t.ratio x (2*j+1) := by
  have hr : Regular r := regular_of_inv (u:=s) (by rw [CommSemiring.mul_comm,inv])
  have f : Regular (A.orbit x r z L 1).e := by
    rw [A.orbit_base]
    exact hL.mul (hr.mul hx)
  apply f
  rw [←A.orbit_base,(A.orbit_sequence x inv z L).quotient f,A.orbit_det,A.orbit_base]
  simp only [Coordinate.scale,Coordinate.change,coord]
  grobner

/-- The signed product read uses just two homogeneous pairs. -/
theorem signed_read (p g : Char R) (r z l k : R) :
    (((A.coord (p*g)).change r z).scale l).det
        (((A.coord (p*g.rev)).change r z).scale k) =
      l*k*r*(t.half (p*p)*t.half (g*g)) := by
  rw [Coordinate.det_scale,Coordinate.change_det,A.coord_det,t.square_gap]
  grobner

end Anchors
end Trunc
end ECDLP.Tate
