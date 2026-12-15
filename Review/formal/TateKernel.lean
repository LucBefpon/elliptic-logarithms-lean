import Review.formal.TateSigned

/-!
# The resolved difference on the finite curve

The replacement at equal abscissae is the *negative* of the generalized
ordinate Y=2y+a₁x+a₃ of the first point. The value at two origins is one.
-/
namespace ECDLP.Tate
set_option autoImplicit false
variable {K H : Type} [Field K] [AddCommGroup H] [DecidableEq K] [DecidableEq H]

/-- The ordinary homogeneous Kummer pair, [1:x] off the origin. -/
structure Canonical (k : H → Coordinate K) (Y : H → K) : Prop where
  origin : k 0=.zero
  affine : ∀ x, x≠0 → (k x).e=1
  even : ∀ x, k (-x)=k x
  odd : ∀ x, Y (-x) = -Y x
  nz : ∀ x, x≠0 → Y x≠0
  kernel : ∀ x y, (k x).det (k y)=0 ↔ x=y ∨ x= -y

def diff (k : H → Coordinate K) (Y : H → K) (x y : H) :=
  if (k x).det (k y)=0 then (if x=0 then 1 else -Y x) else (k x).det (k y)

/-- Addition and subtraction, including at coincident points, in their
homogeneous sum, product and difference forms. -/
structure Secants (C : Cubic K) (k : H → Coordinate K) (Y : H → K) : Prop
    extends Canonical k Y where
  linear : ∀ x y, diff k Y x y ^ 2 *
     ((k (x+y)).h*(k (x-y)).e+(k (x+y)).e*(k (x-y)).h) = C.mixed (k x) (k y)
  product : ∀ x y, diff k Y x y ^ 2 *
     ((k (x+y)).h*(k (x-y)).h) = C.prod (k x) (k y)
  gap : ∀ x y, x≠0 → y≠0 →
     (k (x+y)).det (k (x-y)) * diff k Y x y ^ 2 = Y x * Y y

namespace Canonical
variable {k : H → Coordinate K} {Y : H → K} (b : Canonical k Y)

theorem regular {x y : H} (n : (k x).det (k y) ≠ 0) :
    diff k Y x y = (k x).det (k y) := by rw [diff,ite_eq_right n]

include b

theorem ne (x y : H) : diff k Y x y ≠ 0 := by
  unfold diff
  split
  · split
    · exact one_ne_zero
    · exact neg_ne_zero.mpr (b.nz x (by assumption))
  · assumption

theorem same (x : H) (h : x≠0) : diff k Y x x= -Y x := by
  rw [diff,ite_eq_left ((b.kernel _ _).mpr (.inl rfl)),ite_eq_right h]

theorem neg_last (x y : H) : diff k Y x (-y)=diff k Y x y := by
  rw [diff,diff,b.even]

theorem sqneg (x y : H) : diff k Y (-x) y^2=diff k Y x y^2 := by
  simp only [diff,b.even,b.odd,neg_neg,neg_eq_zero]
  split <;> first | rfl | split <;> ring

theorem base (x : H) : diff k Y x 0=1 := by
  by_cases z : x=0
  · rw [z,diff,ite_eq_left ((b.kernel _ _).mpr (.inl rfl)),ite_eq_left rfl]
  have d : (k x).det (k 0)=1 := by simp [b.origin,Coordinate.det,Coordinate.zero,b.affine _ z]
  rw [regular (d ▸ one_ne_zero : (k x).det (k 0) ≠ 0),d]

theorem first (x : H) (h : x≠0) : diff k Y 0 x= -1 := by
  have d : (k 0).det (k x)= -1 := by simp [b.origin,Coordinate.det,Coordinate.zero,b.affine _ h]
  rw [regular (by rw [d]; simp),d]

theorem sign (x : H) : diff k Y 0 x^2=1 := by
  by_cases z : x=0
  · rw [z,b.base,one_pow]
  rw [b.first _ z,neg_sq,one_pow]

theorem support (x y : H) : diff k Y x y * (k (x+y)).e * (k (x-y)).e=(k x).det (k y) := by
  by_cases m : x=y
  · rw [m,sub_self,b.origin,show (Coordinate.zero : Coordinate K).e=0 from rfl,
      mul_zero,(b.kernel _ _).mpr (.inl rfl)]
  by_cases p : x= -y
  · rw [p,neg_add_cancel,b.origin,show (Coordinate.zero : Coordinate K).e=0 from rfl,
      mul_zero,zero_mul,(b.kernel _ _).mpr (.inr rfl)]
  have h : (k x).det (k y)≠0 := mt (b.kernel _ _).mp (not_or_intro m p)
  rw [b.affine _ (mt eq_neg_of_add_eq_zero_left p),b.affine _ (sub_ne_zero.mpr m),
    mul_one,mul_one,regular h]

theorem square (x y : H) :
    diff k Y x y^2*((k (x+y)).e*(k (x-y)).e)=((k x).det (k y))^2 := by
  rw [←b.support]
  have id (z : H) : (k z).e^2=(k z).e := by
    by_cases h : z=0
    · simp [h,b.origin,Coordinate.zero]
    rw [b.affine _ h,one_pow]
  simp only [mul_pow,id,mul_assoc]

end Canonical
namespace Secants
variable {C : Cubic K} {k : H → Coordinate K} {Y : H → K} (d : Secants C k Y)
include d

theorem separated {x y : H} (a : x≠0) (b : y≠0) :
    (k (x+y)).det (k (x-y)) ≠ 0 := by
  intro h
  have e := d.gap x y a b
  rw [h,zero_mul] at e
  exact mul_ne_zero (d.nz x a) (d.nz y b) e.symm

theorem two_ne (x : H) (h : x≠0) : x+x≠0 := by
  intro z
  apply d.separated h h
  rw [sub_self,z]
  exact (d.kernel _ _).mpr (.inl rfl)

theorem double (x : H) :
    (k (x+x)).scale (diff k Y x x^2)=C.dbl (k x) := by
  have h := d.linear x x
  have q := d.product x x
  simp only [sub_self,d.origin,Coordinate.zero,mul_zero,mul_one,zero_add] at h q
  apply Coordinate.ext
  · simp only [Coordinate.scale,h,Cubic.dbl,Cubic.norm,Cubic.mixed]
    ring
  · simp only [Coordinate.scale,q,Cubic.dbl,Cubic.prod]
    ring

/-- The form obtained by multiplying the two abscissa differences. -/
def resultant (C : Cubic K) (a b z : Coordinate K) :=
  z.e^2 * C.prod a b - z.e*z.h*C.mixed a b + z.h^2*(a.det b)^2

omit d [DecidableEq K] [DecidableEq H] in
theorem cyclic (C : Cubic K) (a b z : Coordinate K) :
    resultant C a b z=resultant C b z a := by
  simp only [resultant,Cubic.prod,Cubic.mixed,Coordinate.det]
  ring

theorem factors (x y z : H) :
    (k z).det (k (x+y)) * (k z).det (k (x-y)) * diff k Y x y ^ 2 =
      resultant C (k x) (k y) (k z) := by
  rw [resultant,←d.square,←d.linear,←d.product]
  unfold Coordinate.det
  ring

end Secants
end ECDLP.Tate
