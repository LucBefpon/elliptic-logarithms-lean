import Review.formal.TatePowers
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Nat.Cast.Basic

/-!
# Coefficient specialization
All of the finite chart, ladder and ratio operations commute with ring
homomorphisms.  This permits cancellation over a Laurent extension before
specializing to an argument whose theta value may be zero.
-/
namespace ECDLP.Tate
set_option autoImplicit false
variable {R S : Type} [CommRing R] [CommRing S]

namespace Char
def map (x : Char R) (f : R →+* S) : Char S where
  val i := f (x i)
  zero := by rw [x.zero,map_one]
  add i j := by rw [x.add,map_mul]

theorem map_val (x : Char R) (f : R →+* S) (i : Int) : f (x i) = (x.map f) i := rfl
theorem map_rev (x : Char R) (f : R →+* S) : x.rev.map f=(x.map f).rev := by
  apply ext
  intro _
  rfl

theorem map_scale (x : Char R) (f : R →+* S) (m : Nat) :
    (x.scale m).map f=(x.map f).scale m := by
  apply ext
  intro _
  rfl

theorem map_mul_char (x y : Char R) (f : R →+* S) :
    (x*y).map f=x.map f * y.map f := by
  apply ext
  intro i
  exact map_mul f (x i) (y i)

theorem map_trivial (f : R →+* S) : (trivialChar : Char R).map f=trivialChar := by
  apply ext
  intro _
  exact map_one f

theorem map_back (x : Char R) (f : R →+* S) (g : S →+* R)
    (h : ∀ a, g (f a)=a) : (x.map f).map g=x := by
  apply ext
  intro i
  exact h (x i)

end Char

theorem map_total (f : R →+* S) (n : Nat) (a : Nat → R) :
    f (total n a) = total n (fun i => f (a i)) := by
  induction n with
  | zero => exact map_zero _
  | succ n ih => rw [total,total,map_add,ih]

theorem map_eps (f : R →+* S) (n : Int) : f (eps n)=eps n := by
  unfold eps
  split <;> simp

namespace Coordinate

def map (x : Coordinate R) (f : R →+* S) : Coordinate S := ⟨f x.e,f x.h⟩

theorem map_e (x : Coordinate R) (f : R →+* S) : f x.e=(x.map f).e := rfl
theorem map_h (x : Coordinate R) (f : R →+* S) : f x.h=(x.map f).h := rfl

theorem map_det (x y : Coordinate R) (f : R →+* S) :
    f (x.det y)=(x.map f).det (y.map f) := by simp [map,det]

theorem map_change (x : Coordinate R) (r z : R) (f : R →+* S) :
    (x.change r z).map f=(x.map f).change (f r) (f z) := by simp [map,change]

theorem map_scale (x : Coordinate R) (r : R) (f : R →+* S) :
    (x.scale r).map f=(x.map f).scale (f r) := by simp [map,scale]

theorem map_back (x : Coordinate R) (f : R →+* S) (g : S →+* R)
    (h : ∀ a, g (f a)=a) : (x.map f).map g=x := by simp [map,h]

end Coordinate
namespace Cubic

def map (C : Cubic R) (f : R →+* S) : Cubic S :=
  ⟨f C.lam,f C.mu,f C.nu,f C.rho⟩

theorem map_change (C : Cubic R) (r z : R) (f : R →+* S) :
    (C.change r z).map f=(C.map f).change (f r) (f z) := by simp [map,change,map_ofNat]

theorem map_climbEven (C : Cubic R) (r : R) (x : Coordinate R) (f : R →+* S) :
    (C.climbEven r x).map f=(C.map f).climbEven (f r) (x.map f) := by
  simp [map_ofNat,climbEven,map,Coordinate.map,norm,dbl,Coordinate.expand]

theorem map_climbOdd (C : Cubic R) (base x y : Coordinate R) (f : R →+* S) :
    (C.climbOdd base x y).map f=(C.map f).climbOdd (base.map f) (x.map f) (y.map f) := by
  simp [map_ofNat,climbOdd,map,Coordinate.map,mixedReduced,Coordinate.det]

theorem map_ladder (C : Cubic R) (base : Coordinate R) (f : R →+* S) (n : Nat) :
    (C.ladder base n).map f=(C.map f).ladder (base.map f) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n=0
    · rw [z,ladder_zero,ladder_zero]; simp [Coordinate.zero,Coordinate.map]
    by_cases one : n=1
    · rw [one,ladder_one,ladder_one]; simp [Coordinate.map]
    by_cases e : n%2=0
    · rw [show n=2*(n/2) by omega,ladder_even _ _ _ (by omega),ladder_even _ _ _ (by omega),
        map_climbEven,ih _ (by omega)]
      rfl
    rw [show n=2*(n/2)+1 by omega,ladder_odd _ _ _ (by omega),ladder_odd _ _ _ (by omega),
      map_climbOdd,ih (n/2+1) (by omega),ih (n/2) (by omega)]

theorem map_odd (C : Cubic R) (base : Coordinate R) (f : R →+* S) (n : Nat) :
    f (C.odd base n)=(C.map f).odd (base.map f) n := by
  rw [odd,Coordinate.map_det,map_ladder,map_ladder,odd]

theorem map_back (C : Cubic R) (f : R →+* S) (g : S →+* R)
    (h : ∀ a, g (f a)=a) : (C.map f).map g=C := by simp [map,h]

end Cubic

namespace Trunc
variable (t : Trunc R)

def map (f : R →+* S) : Trunc S where
  q := f t.q
  H := t.H
  nil := by rw [←map_pow,t.nil,map_zero]

theorem map_q (f : R →+* S) : f t.q=(t.map f).q := rfl

theorem map_back (f : R →+* S) (g : S →+* R) (h : ∀ a, g (f a)=a) :
    (t.map f).map g=t := by
  cases t
  simp [map,h]

theorem map_geom (x : Char R) (k : Nat) (f : R →+* S) :
    f (t.geom x k) = (t.map f).geom (x.map f) k := by
  simp [geom, Char.map,map_total,map]

theorem map_invE (f : R →+* S) (n : Nat) :
    f (t.invE n)=(t.map f).invE n := by
  induction n with
  | zero => exact map_one _
  | succ n ih => rw [invE,invE,map_mul,ih,t.map_geom,Char.map_trivial]

theorem map_prod (f : R →+* S) (a : R) (n : Nat) :
    f (t.prod a n)=(t.map f).prod (f a) n := by
  induction n with
  | zero => exact map_one _
  | succ n ih => rw [prod,prod,map_mul,ih,map_sub,map_one,map_mul,map_pow,t.map_q]

theorem map_unitPart (x : Char R) (f : R →+* S) :
    f (t.unitPart x)=(t.map f).unitPart (x.map f) := by
  rw [unitPart,unitPart,map_mul,map_mul,t.map_prod,t.map_prod,map_pow,t.map_invE]
  rfl

theorem map_theta (x : Char R) (f : R →+* S) :
    f (t.theta x)=(t.map f).theta (x.map f) := by
  rw [theta,theta,map_mul,map_sub,map_one,t.map_unitPart]
  rfl

theorem map_half (x : Char R) (f : R →+* S) :
    f (t.half x)=(t.map f).half (x.map f) := by
  rw [half,half,map_mul,map_neg,t.map_theta,Char.map_scale]
  rfl

theorem map_E2 (x : Char R) (f : R →+* S) :
    f (t.E2 x)=(t.map f).E2 (x.map f) := by
  rw [E2,E2,map_pow,t.map_half]

theorem map_D (x y : Char R) (f : R →+* S) :
    f (t.D x y)=(t.map f).D (x.map f) (y.map f) := by
  rw [D,D,map_mul,t.map_half,t.map_half,Char.map_mul_char,Char.map_mul_char,Char.map_rev]

theorem map_four (x y z : Char R) (f : R →+* S) :
    f (t.four x y z)=(t.map f).four (x.map f) (y.map f) (z.map f) := by
  rw [four,four,map_mul,t.map_D,t.map_D,Char.map_mul_char,Char.map_mul_char,Char.map_rev]

theorem map_side (x : Char R) (r : Nat) (f : R →+* S) :
    f (t.side x r)=(t.map f).side (x.map f) r := by
  rw [side,side,map_mul,map_mul,map_sub,map_mul,map_eps,map_pow,t.map_q,t.map_geom,
    t.map_geom,Char.map_rev]
  rfl

theorem map_rest (x : Char R) (f : R →+* S) :
    f (t.rest x)=(t.map f).rest (x.map f) := by
  simp only [rest,map_total,t.map_side]
  rfl

theorem map_regular (x : Char R) (m : Nat) (f : R →+* S) :
    f (t.regular x m)=(t.map f).regular (x.map f) m := by
  rw [regular,regular,map_mul,map_mul,t.map_unitPart,Char.map_scale,map_add,map_one,
    map_mul,map_sub,map_one,t.map_rest,Char.geometric,Char.geometric,map_total]
  rfl

theorem map_ratio (x : Char R) (m : Nat) (f : R →+* S) :
    f (t.ratio x m)=(t.map f).ratio (x.map f) m := by
  rw [ratio,ratio,map_mul,t.map_regular,Char.map_scale]
  rfl

namespace Anchors
variable {t : Trunc R} (A : t.Anchors)

def map (f : R →+* S) : (t.map f).Anchors where
  a := A.a.map f
  b := A.b.map f
  ia := f A.ia
  ib := f A.ib
  id := f A.id
  unitA := by rw [←t.map_E2,←map_mul,A.unitA,map_one]
  unitB := by rw [←t.map_E2,←map_mul,A.unitB,map_one]
  unitD := by rw [←t.map_D,←map_mul,A.unitD,map_one]

theorem map_h (x : Char R) (f : R →+* S) :
    f (A.h x)=(A.map f).h (x.map f) := by
  rw [h,map_mul,t.map_D]
  rfl

theorem map_coord (x : Char R) (f : R →+* S) :
    (A.coord x).map f=(A.map f).coord (x.map f) := by
  simp only [coord,Coordinate.map,t.map_E2,A.map_h]

theorem map_curve (f : R →+* S) :
    A.curve.map f=(A.map f).curve := by
  simp only [curve,Frame.fit,coordinates,Cubic.map,rem,universal,map_add,map_mul,map_sub,
    map_pow,map_ofNat,t.map_E2,t.map_four,A.map_h]
  rfl

end Anchors
end Trunc
end ECDLP.Tate
