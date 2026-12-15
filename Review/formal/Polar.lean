import Review.formal.LaurentBox

/-!
# Integer-valued quadratics by polarization

Use only the evaluations at zero, standard basis vectors and their
pairwise sums to recover the doubled quadratic. In particular the matrix
is integral even for odd triangular terms.
-/
namespace ECDLP.Polar
set_option autoImplicit false
open Finset
variable {V J : Type} [AddCommGroup V] {f g : V → ℤ}

def diff (f : V → ℤ) (x y : V) := f (x+y)-f x-f y+f 0

theorem symm (f : V → ℤ) (x y : V) : diff f x y = diff f y x := by
  unfold diff
  rw [add_comm x y]
  ring

def Aff (f : V → ℤ) := ∀ x y, diff f x y = 0
def Quad (f : V → ℤ) := ∀ x y z, diff f (x+y) z = diff f x z + diff f y z

namespace Aff
theorem const (c : ℤ) : Aff (fun _ : V => c) := by intro x y; simp [diff]
theorem add (a : Aff f) (b : Aff g) : Aff (fun v => f v + g v) := by
  intro x y
  unfold Aff diff at *
  linear_combination a x y + b x y
theorem sub (a : Aff f) (b : Aff g) : Aff (fun v => f v - g v) := by
  intro x y
  unfold Aff diff at *
  linear_combination a x y - b x y
theorem neg (a : Aff f) : Aff (fun v => -f v) := by
  simpa only [zero_sub] using (const 0).sub a
theorem left (c : ℤ) (a : Aff f) : Aff (fun v => c*f v) := by
  intro x y
  unfold Aff diff at *
  linear_combination c * a x y
theorem right (c : ℤ) (a : Aff f) : Aff (fun v => f v*c) := by
  simp only [mul_comm _ c]
  exact a.left c
theorem sum {s : Finset J} {F : J → V → ℤ} (a : ∀ i ∈ s, Aff (F i)) :
    Aff (fun v => ∑ i ∈ s, F i v) := by
  intro x y
  simp only [diff,←sum_sub_distrib,←sum_add_distrib]
  exact sum_eq_zero (fun i h => a i h x y)
theorem quad (a : Aff f) : Quad f := by
  intro x y z
  rw [a,a,a,zero_add]
theorem eval (a : Aff f) (x y : V) : f (x+y) = f x + f y - f 0 := by
  have := a x y
  unfold diff at this
  omega
theorem mul (a : Aff f) (b : Aff g) : Quad (fun v => f v*g v) := by
  intro x y z
  unfold diff
  simp only [a.eval,b.eval]
  ring
theorem tri (a : Aff f) : Quad (fun v => (Tate.tri (f v):ℤ)) := by
  intro x y z
  unfold diff
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  simp only [mul_add,mul_sub,Tate.tri_double]
  simp only [a.eval]
  ring
end Aff

namespace Quad
theorem add (a : Quad f) (b : Quad g) : Quad (fun v => f v+g v) := by
  intro x y z
  unfold Quad diff at *
  linear_combination a x y z + b x y z
theorem sub (a : Quad f) (b : Quad g) : Quad (fun v => f v-g v) := by
  intro x y z
  unfold Quad diff at *
  linear_combination a x y z - b x y z
theorem left (c : ℤ) (a : Quad f) : Quad (fun v => c*f v) := by
  intro x y z
  unfold Quad diff at *
  linear_combination c * a x y z
theorem sum {s : Finset J} {F : J → V → ℤ} (a : ∀ i ∈ s, Quad (F i)) :
    Quad (fun v => ∑ i ∈ s, F i v) := by
  intro x y z
  simp only [diff,←sum_sub_distrib,←sum_add_distrib]
  exact sum_congr rfl fun i h => a i h x y z
theorem second (a : Quad f) (x y z : V) : diff f x (y+z) = diff f x y + diff f x z := by
  rw [symm,a,symm f y,symm f z]
end Quad

def line (f : V → ℤ) (x : V) := 2*(f x - f 0) - diff f x x

theorem line_add (q : Quad f) (x y : V) : line f (x+y) = line f x + line f y := by
  unfold line
  rw [q,q.second,q.second,symm f y x]
  unfold diff
  ring

variable {D : Type} [DecidableEq D] [Fintype D]

def axis (i : D) : D → ℤ := Pi.single i (1:ℤ)

theorem linear (k : (D → ℤ) → ℤ) (a : ∀ x y, k (x+y) = k x + k y) (y : D → ℤ) :
    k y = ∑ i, k (axis i) * y i := by
  have hz : k 0 = 0 := by
    have h := a 0 0; rw [zero_add] at h; omega
  let u : (D → ℤ) →+ ℤ := { toFun := k, map_add' := a, map_zero' := hz }
  have p : ∑ i, (y i) • axis i = y := by
    simp only [axis,← Pi.single_smul',zsmul_eq_mul,Int.cast_id,mul_one,univ_sum_single]
  change u y = ∑ i, u (axis i)*y i
  conv_lhs => rw [←p,map_sum]
  exact sum_congr rfl (fun i _ => by rw [map_zsmul,zsmul_eq_mul,Int.cast_id,mul_comm])

variable (F : (D → ℤ) → ℤ)

def matrix (i j : D) := diff F (axis i) (axis j)

def vector (i : D) := line F (axis i)

theorem twice (q : Quad F) (y : D → ℤ) :
    ∑ i, y i * (∑ j, matrix F i j * y j) + (∑ i, vector F i * y i) + 2*F 0 =
      2*F y := by
  have p : diff F y y = ∑ i, y i * (∑ j, matrix F i j * y j) := by
    rw [linear (fun x => diff F x y) (fun x z => q x z y)]
    refine sum_congr rfl (fun i _ => ?_)
    rw [linear (diff F (axis i)) (q.second _),mul_comm]
    rfl
  unfold vector
  rw [←p,←linear (line F) (line_add q) y]
  unfold line
  ring

end ECDLP.Polar
