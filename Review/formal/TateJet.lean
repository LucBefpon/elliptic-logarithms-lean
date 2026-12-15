import Review.formal.TateScale

/-!
# The first jet of the Tate chart, without a series uniformization theorem
All results in the second section are exact ring identities assuming q²=0.
-/
namespace ECDLP.Tate
set_option autoImplicit false
variable {R : Type} [CommRing R]
namespace Char

def delta (p : Char R) := p 1-p (-1)

def b (p : Char R) := p.delta^2

theorem delta_product (p q : Char R) : (p*q).delta*(p*q.rev).delta=p.b-q.b := by
  have a := p.inv 1
  have c := q.inv 1
  simp only [b,delta,mul_val,rev_val,neg_neg]
  grobner

theorem b_sum (p q : Char R) : (p*q).b+(p*q.rev).b=p.b*q.b+2*p.b+2*q.b := by
  have a := p.inv 1
  have c := q.inv 1
  simp only [b,delta,mul_val,rev_val,neg_neg]
  grobner

theorem b_double (p : Char R) : (p*p).b=p.b^2+4*p.b := by
  have a := p.inv 1
  simp only [b,delta,mul_val]
  grobner

theorem delta_unit (p : Char R) (h : IsUnit (1-p 2)) : IsUnit p.delta := by
  have a := p.inv 1
  have e : p.delta= -p (-1)*(1-p 2) := by
    rw [delta,show (2:Int)=1+1 by rfl,p.add]
    grobner
  rw [e]
  exact (p.unit (-1)).neg.mul h
end Char

namespace Trunc
variable (t : Trunc R)

theorem half_factor (p : Char R) : t.half p=p.delta*t.unitPart (p.scale 2) := by
  have a := p.inv 1
  rw [half,theta,Char.delta,show p.scale 2 1=p 1*p 1 from p.add 1 1]
  grobner

theorem half_unit (p : Char R) (h : IsUnit (1-p 2)) : IsUnit (t.half p) := by
  rw [t.half_factor]
  exact (p.delta_unit h).mul (IsUnit.of_mul_eq_one _ (t.inverse_unitPart _))

theorem E2_unit (p : Char R) (h : IsUnit (1-p 2)) : IsUnit (t.E2 p) :=
  (t.half_unit p h).pow 2

theorem D_unit (p q : Char R) (a : IsUnit (1-(p*q) 2)) (b : IsUnit (1-(p*q.rev) 2)) :
    IsUnit (t.D p q) := (t.half_unit _ a).mul (t.half_unit _ b)

section First
variable (j : t.q^2=0)
include j

theorem prod_jet (a : R) : t.prod a t.H=1-t.q*a := by
  have aux (n : Nat) : t.prod a (n+1)=1-t.q*a := by
    induction n with
    | zero => simp [prod]
    | succ n ih =>
      rw [prod,ih,show n+1+1=n+2 by omega,pow_add,j]
      ring
  cases h : t.H with
  | zero =>
    have z := t.nil
    rw [h,Nat.zero_add,pow_one] at z
    simp [prod,z]
  | succ n => exact aux n

theorem invE_jet : t.invE t.H=1+t.q := by
  have h (n : Nat) : t.E n=t.prod 1 n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [E,prod,ih,mul_one]
  have e := t.cancel_invE t.H
  rw [h,t.prod_jet j,mul_one] at e
  grobner

theorem half_jet (p : Char R) : t.half p=p.delta*(1-t.q*p.b) := by
  have a := p.inv 1
  rw [t.half_factor,unitPart,t.prod_jet j,t.prod_jet j,t.invE_jet j,
    show p.scale 2 1=p 1*p 1 from p.add 1 1,
    show p.scale 2 (-1)=p (-1)*p (-1) by
      rw [←p.add]; exact congrArg p.val (show ((2:Nat):Int)*(-1)= -1+ -1 by omega),Char.b,Char.delta]
  grobner

/-- Raw nodal chart with the Tate abscissa, before subtracting the anchor. -/
def jet (q b : R) : Coordinate R :=
  ⟨b-2*q*b^2,1-2*q*b+q*b^2⟩

theorem E2_jet (p : Char R) : t.E2 p=(jet t.q p.b).e := by
  rw [E2,t.half_jet j,Char.b]
  simp only [jet]
  grobner

theorem D_jet (p u : Char R) : t.D p u=(jet t.q p.b).det (jet t.q u.b) := by
  rw [D,t.half_jet j,t.half_jet j]
  have e : (1-t.q*(p*u).b)*(1-t.q*(p*u.rev).b) =
      1-t.q*(p.b*u.b+2*p.b+2*u.b) := by
    rw [←Char.b_sum]
    grobner
  calc
    _ = ((p*u).delta*(p*u.rev).delta)*((1-t.q*(p*u).b)*(1-t.q*(p*u.rev).b)) := by ring
    _ = _ := by
      rw [e,Char.delta_product]
      simp only [Coordinate.det,jet]
      grobner

end First

def nodal (q : R) : Cubic R := ⟨-1,10*q,4*q,q⟩

theorem dbl_jet {q : R} (j : q^2=0) (b : R) :
    (nodal q).dbl (jet q b) = jet q (b^2+4*b) := by
  apply Coordinate.ext <;>
    simp only [nodal,Cubic.dbl,Cubic.norm,jet] <;> grobner

namespace Anchors
variable {t : Trunc R} (A : t.Anchors)

def jetShift := (jet t.q A.a.b).h*A.ia

theorem coord_jet (j : t.q^2=0) (p : Char R) :
    (A.coord p).change 1 A.jetShift=jet t.q p.b := by
  have e := A.unitA
  rw [t.E2_jet j] at e
  apply Coordinate.ext
  · simp only [Coordinate.change,coord,t.E2_jet j,one_mul]
  · simp only [Coordinate.change,coord,h,jetShift,t.E2_jet j,t.D_jet j,Coordinate.det]
    grobner

end Anchors
end Trunc
end ECDLP.Tate
