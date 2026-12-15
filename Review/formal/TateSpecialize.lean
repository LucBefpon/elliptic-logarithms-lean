import Review.formal.TateMap
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Monic

/-!
# The regularized odd theta quotient on the entire Kummer chart

Perturb the multiplicative argument by replacing it by a universal Laurent
variable. Its theta factor acts injectively, even over a nonreduced base.
Then specialize. All rings may have zero divisors and the specialized theta
denominator is allowed to vanish.
-/
namespace ECDLP.Tate
set_option autoImplicit false
noncomputable section
open LaurentPolynomial

variable {R : Type} [CommRing R]

namespace Char
def asUnit (x : Char R) : Rˣ :=
  ⟨x 1,x (-1),x.inv 1,by rw [_root_.mul_comm,x.inv]⟩

def argument : Char R[T;T⁻¹] := ⟨T,T_zero,T_add⟩

def specialize (x : Char R) : R[T;T⁻¹] →+* R := eval₂ (RingHom.id R) x.asUnit

theorem specialize_const (x : Char R) (c : R) : x.specialize (C c)=c := by
  rw [specialize,eval₂_C]
  rfl

theorem specialize_argument (x : Char R) : argument.map x.specialize=x := by
  apply ext
  intro i
  change x.specialize (T i)=x i
  induction i using Int.induction_on with
  | zero => rw [T_zero,map_one,x.zero]
  | succ i ih =>
    rw [T_add,map_mul,ih,x.add]
    have h := eval₂_T_n (RingHom.id R) x.asUnit 1
    rw [Nat.cast_one,pow_one] at h
    exact congrArg (x i * ·) h
  | pred i ih =>
    rw [sub_eq_add_neg,T_add,map_mul,ih,x.add]
    have h := eval₂_T_neg_n (RingHom.id R) x.asUnit 1
    rw [Nat.cast_one,pow_one] at h
    exact congrArg (x (-i : Int) * ·) h
end Char

theorem regular_laurent : Regular (1-T 2 : R[T;T⁻¹]) := by
  intro a b h
  have hsub : (T 2-1)*(a-b)=0 := by
    rw [←neg_sub,neg_mul,mul_sub,h,sub_self,neg_zero]
  obtain ⟨n,p,hp⟩ := exists_T_pow (a-b)
  have pz : p=0 := by
    apply (Polynomial.monic_X_pow_sub_C (1:R) (n:=2) (by decide)).isRegular.left
    apply Polynomial.toLaurent_injective
    dsimp only
    rw [mul_zero,map_zero,map_mul,map_sub,Polynomial.toLaurent_X_pow,Polynomial.toLaurent_C,
      map_one,hp,←mul_assoc,show ((2:Nat):Int)=2 by rfl,hsub,zero_mul]
  apply sub_eq_zero.mp
  apply (isUnit_T (R:=R) n).isRegular.right
  dsimp only
  rw [zero_mul,←hp,pz,map_zero]

namespace Trunc
theorem regular_argument (t : Trunc R[T;T⁻¹]) : Regular (t.E2 Char.argument) := by
  apply Regular.square
  apply Regular.mul
  · apply regular_of_inv (u:=-Char.argument (R:=R) 1)
    rw [neg_mul_neg,mul_comm,Char.inv]
  · exact Regular.mul regular_laurent (regular_of_inv (t.inverse_unitPart _))

namespace Anchors
variable {t : Trunc R} (A : t.Anchors)
theorem specialize_coord (x : Char R) :
    ((A.map C).coord Char.argument).map x.specialize = A.coord x := by
  rw [(A.map C).map_coord,x.specialize_argument]
  calc
    _ = ((A.map C).map x.specialize).coord ((x.map C).map x.specialize) := by
      rw [Char.map_back _ _ _ x.specialize_const]
    _ = A.coord x := by
      rw [←map_coord,←map_coord,Coordinate.map_back _ _ _ x.specialize_const]

/-- The chart formula for the odd gate at any argument, including poles. -/
theorem odd_ratio (x : Char R) {s r : R} (inv : s*r=1) (z : R) {L iL : R}
    (hu : L*iL=1) (j : Nat) :
    (A.curve.change s z).odd (((A.coord x).change r z).scale L) j =
      L^Cubic.g j * t.ratio x (2*j+1) := by
  have hs : C s*C r=1 := by rw [←map_mul,inv,map_one]
  have hl : C L*C iL=1 := by rw [←map_mul,hu,map_one]
  have eq := (A.map C).odd_regular Char.argument hs (C z) (C L)
    (regular_of_inv hl) (t.map C).regular_argument j
  apply_fun x.specialize at eq
  rw [Cubic.map_odd,Coordinate.map_scale,Coordinate.map_change,A.specialize_coord,
    Cubic.map_change,←A.map_curve,Cubic.map_back _ _ _ x.specialize_const,
    map_mul,map_pow,Trunc.map_ratio,Char.specialize_argument,t.map_back _ _ x.specialize_const,
    x.specialize_const,x.specialize_const,x.specialize_const,x.specialize_const] at eq
  exact eq

end Anchors
end Trunc
end
end ECDLP.Tate
