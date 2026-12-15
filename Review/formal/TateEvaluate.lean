import Review.formal.TateRecipe

/-!
# Semantic correctness of the Kummer addition recipes
The proof tracks every denominator and works over rings with zero divisors.
The supplied inverse need only be correct on units.
-/
namespace ECDLP.Tate.Lattice
set_option autoImplicit false
variable {I R : Type} [CommRing R]

structure Seeds (I R : Type) where
  single : I → Coordinate R
  pair : I → I → Coordinate R

def Admissible (k : (I → Int) → Coordinate R) := ∀ v, Small v → IsUnit (k v).e

variable [DecidableEq I]

structure Matches (s : Seeds I R) (k : (I → Int) → Coordinate R) : Prop where
  single : ∀ i, s.single i = k (basis i)
  pair : ∀ i j, i ≠ j → s.pair i j = k (basis i + basis j)

omit [DecidableEq I] in
theorem Admissible.det {k : (I → Int) → Coordinate R} (h : Admissible k)
    {C : Cubic R} (f : Family C k) {p q : I → Int}
    (a : Small (p+q)) (b : Small (p-q)) : IsUnit ((k p).det (k q)) := by
  have u := (h _ a).mul (h _ b)
  rw [(f.addition p q).square] at u
  obtain ⟨r,hr⟩ := u.exists_right_inv
  rw [sq,mul_assoc] at hr
  exact IsUnit.of_mul_eq_one _ hr

namespace Recipe
variable (C : Cubic R) (s : Seeds I R) (inv : R → R)

def eval : {v : I → Int} → Recipe I v → Coordinate R
  | _, .zero => .zero
  | _, .single i => s.single i
  | _, .pair i j _ => s.pair i j
  | _, .neg x => eval x
  | _, .double x => C.dbl (eval x)
  | _, .add x y d _ => C.addition (eval x) (eval y) (eval d) (inv (eval d).e)
  | _, .triple x y z xy xz yz dm _ _ _ _ _ =>
      Coordinate.join (eval x) (eval y) (eval z) (eval xy) (eval xz) (eval yz)
        (inv ((eval x).det (eval dm))) (inv ((eval x).det (eval z))) (inv (eval y).e)

variable {C s inv}

theorem correct {k : (I → Int) → Coordinate R} (f : Family C k)
    (a : Admissible k) (m : Matches s k) (u : ∀ r, IsUnit r → r*inv r=1)
    {v : I → Int} (t : Recipe I v) : t.eval C s inv = k v := by
  induction t with
  | zero => exact f.zero.symm
  | single i => exact m.single i
  | pair i j h => exact m.pair i j h
  | neg _ ih => rw [eval,ih,f.even]
  | double _ ih => rw [eval,ih,f.double]
  | @add p q _ _ _ hd ix iy id =>
    rw [eval,ix,iy,id]
    exact C.addition_eq (f.addition p q) (u _ (a _ hd))
  | @triple p q r _ _ _ _ _ _ _ h1 h2 h3 h4 h5 ix iy iz ixy ixz iyz idm =>
    rw [eval,ix,iy,iz,ixy,ixz,iyz,idm]
    exact (f.triple p q r).join_eq (u _ (a.det f h1 h2)) (u _ (a.det f h3 h4)) (u _ (a _ h5))

theorem unique {k l : (I → Int) → Coordinate R}
    (f : Family C k) (a : Admissible k) (m : Matches s k)
    (f' : Family C l) (a' : Admissible l) (m' : Matches s l)
    {v : I → Int} (t : Recipe I v) : k v=l v := by
  rw [←t.correct f a m Ring.mul_inverse_cancel,←t.correct f' a' m' Ring.mul_inverse_cancel]

end Recipe
end ECDLP.Tate.Lattice
