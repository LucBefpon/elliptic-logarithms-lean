import Review.formal.TateWalk
import Review.formal.TateHit

/-!
# Common finite realization of all Kummer and marker identities

For an additive map into the point group, the resolved parallelogram
determines a family of homogeneous pairs, a signed net with the correct
zero set, and the nonzero weights used on the special fibre.
-/
namespace ECDLP.Tate
set_option autoImplicit false
variable {G H K : Type} [Field K] [AddCommGroup G] [AddCommGroup H]
  [DecidableEq K] [DecidableEq H]

omit [DecidableEq K] in
theorem Coordinate.scale_twice (x : Coordinate K) (u v : K) :
    (x.scale u).scale v=x.scale (v*u) := by
  simp only [scale,mul_assoc]

namespace Secants

def scaled (k : H → Coordinate K) (p : G →+ H) (w : G → K) (x : G) :=
  (k (p x)).scale (w x^2)

def mask (k : H → Coordinate K) (p : G →+ H) (w : G → K) (x : G) :=
  w x*(k (p x)).e

variable {C : Cubic K} {k : H → Coordinate K} {Y : H → K} (d : Secants C k Y)
  (p : G →+ H) (w : G → K) (nz : ∀ x, w x≠0) (o : w 0=1)
  (eq : ∀ x y, w (x+y)*w (x-y)=diff k Y (p x) (p y)*w x^2*w y^2)
include d eq

theorem signed : Signed (mask k p w) (scaled k p w) := by
  constructor
  · intro x
    by_cases z : p x=0
    · simp [mask,scaled,z,d.origin,Coordinate.scale,Coordinate.zero]
    · simp [mask,scaled,Coordinate.scale,d.affine _ z]
  · intro x y
    rw [scaled,scaled,Coordinate.det_scale,mask,mask,map_add,map_sub]
    calc
      _ = w x^2 * w y^2 * (diff k Y (p x) (p y) * (k (p x+p y)).e * (k (p x-p y)).e) := by
        rw [d.support]
      _ = (w (x+y)*w (x-y)) * ((k (p x+p y)).e * (k (p x-p y)).e) := by rw [eq]; ring
      _ = _ := by ring

theorem linear_scaled (x y : G) :
    (scaled k p w (x+y)).h * (scaled k p w (x-y)).e +
      (scaled k p w (x+y)).e * (scaled k p w (x-y)).h =
      C.mixed (scaled k p w x) (scaled k p w y) := by
  simp only [scaled,map_add,map_sub]
  rw [C.scale_mixed]
  calc
    _ = (w (x+y)*w (x-y))^2 *
        ((k (p x+p y)).h*(k (p x-p y)).e+(k (p x+p y)).e*(k (p x-p y)).h) := by
          simp only [Coordinate.scale]; ring
    _ = _ := by rw [eq,←d.linear]; ring

include nz o

theorem realized :
    Resolved C (scaled k p w) p (diff k Y) w (mask k p w) := by
  have signed := d.signed p w eq
  refine ⟨?_,signed,nz,o,?_,?_,d.base _,eq⟩
  · constructor
    · simp only [scaled,map_zero,d.origin,o,one_pow,Coordinate.scale_zero]
    · intro x
      have rev : w (-x)=diff k Y 0 (p x)*w x := by
        have e := eq 0 x
        rw [zero_add,zero_sub,o,map_zero] at e
        apply mul_left_cancel₀ (nz x)
        rw [e]; ring
      rw [scaled,scaled,map_neg,d.even,rev,mul_pow,d.sign,one_mul]
    · intro x
      have h := eq x x
      rw [sub_self,o,mul_one] at h
      rw [scaled,scaled,map_add,C.scale_dbl,←d.double,Coordinate.scale_twice,h]
      congr 1
      ring
    · intro x y
      constructor
      · rw [signed.det,signed.square,signed.square,mul_pow]
      · exact d.linear_scaled p w eq x y
    · exact signed.triple
  · intro x h
    simp [mask,scaled,h,d.origin,Coordinate.scale,Coordinate.zero]
  · intro x h
    simp [mask,d.affine _ h]

end Secants

namespace Orbit
variable {G : Type} [AddCommGroup G]

def integerImage (P : H) (a : G →+ Int) : G →+ H where
  toFun x := a x • P
  map_zero' := by simp
  map_add' _ _ := by rw [map_add,add_smul]

def weight (D : Int → Int → K) (a : G →+ Int) (L : G → K) (x : G) := seq D (a x)*L x

end Orbit

namespace Secants
open Orbit
variable {C : Cubic K} {k : H → Coordinate K} {Y : H → K} (d : Secants C k Y)
  (P : H) (a : G →+ Int) (L : G → K) (l : Quadratic L) (u : ∀ x, L x≠0)
include d l u

theorem cyclic_family :
    let p := integerImage P a
    let w := weight (along k Y P) a L
    Resolved C (scaled k p w) p (diff k Y) w (mask k p w) := by
  have h := d.conditions P
  apply d.realized
  · intro x
    exact mul_ne_zero (h.nonzero _) (u x)
  · simp only [weight,map_zero,Orbit.start,l.origin,one_mul]
  · intro x y
    simp only [weight,map_add,map_sub]
    calc
      _ = (seq (along k Y P) (a x+a y)*seq (along k Y P) (a x-a y))*(L (x+y)*L (x-y)) := by ring
      _ = _ := by
        rw [h.integrated,l.add]
        simp only [integerImage,AddMonoidHom.coe_mk,ZeroHom.coe_mk,along]
        ring

end Secants
end ECDLP.Tate
