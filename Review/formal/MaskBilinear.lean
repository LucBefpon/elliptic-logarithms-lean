import Review.formal.MaskSymmetric

/-!
# Ordinary bilinear phases on subboxes and their transposes

All interval endpoints can be clipped to [0,B]. A separately affine
rational phase includes a bilinear expression, both linear terms and
a constant.
-/

noncomputable section
namespace ECDLP.Mask
open Finset Complex
open scoped Real Classical

variable {D T : Type} {B M : ℕ}

structure Rect (D : Type) (B : ℕ) where
  lo : D → ℤ
  hi : D → ℤ
  low : ∀ i, 0 ≤ lo i
  high : ∀ i, hi i ≤ B

def Rect.inside (box : Rect D B) (x : D → ℤ) := ∀ i, box.lo i ≤ x i ∧ x i < box.hi i

structure Bilinear (D : Type) (B : ℕ) where
  left : Rect D B
  right : Rect D B
  coeff : ℂ
  phase : (D → ℤ) → (D → ℤ) → ℚ
  left_add : ∀ x x' y, phase (x + x') y = phase x y + phase x' y - phase 0 y
  right_add : ∀ x y y', phase x (y + y') = phase x y + phase x y' - phase x 0

def character (t : ℚ) : ℂ := exp ((t:ℂ) * (2*π*I))

theorem character_add (s t : ℚ) : character (s+t) = character s * character t := by
  unfold character
  rw [Rat.cast_add,add_mul,exp_add]

namespace Bilinear

def atom (b : Bilinear D B) : Atom D B where
  lo := b.right.lo
  hi := b.right.hi
  low := b.right.low
  high := b.right.high
  coeff x := if b.left.inside (castVec x)
    then b.coeff * character (b.phase (castVec x) 0) else 0
  char x y := character (b.phase (castVec x) y - b.phase (castVec x) 0)
  add x v w := by
    rw [←character_add,b.right_add]
    congr 1
    ring

def transpose (b : Bilinear D B) : Bilinear D B where
  left := b.right
  right := b.left
  coeff := b.coeff
  phase x y := b.phase y x
  left_add x x' y := b.right_add y x x'
  right_add x y y' := b.left_add y y' x

theorem atom_eq (b : Bilinear D B) (x y : Cube D B) :
    b.atom.value x (castVec y) =
      if b.left.inside (castVec x) ∧ b.right.inside (castVec y)
      then b.coeff * character (b.phase (castVec x) (castVec y)) else 0 := by
  rw [Atom.value]
  change (if b.right.inside (castVec y) then
    (if b.left.inside (castVec x) then b.coeff * character (b.phase (castVec x) 0) else 0) *
      character (b.phase (castVec x) (castVec y) - b.phase (castVec x) 0) else 0) = _
  by_cases l : b.left.inside (castVec x)
  · by_cases r : b.right.inside (castVec y)
    · simp [l,r,mul_assoc,←character_add]
    · simp [r]
  · simp [l]

theorem exchange (b : Bilinear D B) (x y : Cube D B) :
    b.transpose.atom.value x (castVec y) = b.atom.value y (castVec x) := by
  rw [atom_eq,atom_eq]
  simp only [transpose,and_comm]

end Bilinear

def Atom.half (a : Atom D B) : Atom D B :=
  {a with coeff := fun x => a.coeff x / 2}

theorem Atom.half_value (a : Atom D B) (x : Cube D B) (y : D → ℤ) :
    a.half.value x y = a.value x y / 2 := by
  by_cases h : a.inside y
  · rw [value, value, ite_eq_left h, ite_eq_left (show a.half.inside y from h)]
    simp only [half]
    ring
  · rw [value, value, ite_eq_right h, ite_eq_right (show ¬ a.half.inside y from h),zero_div]

def reflect (A : T → Bilinear D B) : (T ⊕ T) → Atom D B
  | .inl j => (A j).atom.half
  | .inr j => (A j).transpose.atom.half

variable [Fintype T] (A : T → Bilinear D B)

theorem reflect_total (x y : Cube D B) :
    total (reflect A) x (castVec y) =
    (total (fun j => (A j).atom) x (castVec y) + total (fun j => (A j).atom) y (castVec x))/2 := by
  rw [total,Fintype.sum_sum_type]
  simp only [reflect,Atom.half_value,Bilinear.exchange,total,←sum_div,add_div]

theorem reflect_symmetric (x y : Cube D B) :
    total (reflect A) x (castVec y) = total (reflect A) y (castVec x) := by
  rw [reflect_total,reflect_total,add_comm]

variable [Fintype D] [DecidableEq D]

theorem reflect_doubled (base : Pairs D B → ℂ) (hs : ∀ p, base p.swap = base p)
    (a : Cube (Coordinates D) M) :
    doubled (reflect A) base symProbe a =
      doubled (fun j => (A j).atom) base symProbe a := by
  let f (p : Pairs D B) := total (fun j => (A j).atom) p.1 (castVec p.2) *
    (base p * sample symProbe a p)
  have eq : ∑ p, f (Prod.swap p) = ∑ p, f p :=
    Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun _ => rfl)
  calc
    _ = ∑ p : Pairs D B, (f p + f p.swap)/2 := by
      apply sum_congr rfl
      intro p _
      have sh : sample symProbe a p.swap = sample symProbe a p := by
        simp [sample,symProbe_swap]
      simp only [f,reflect_total,sh,hs,Prod.fst_swap,Prod.snd_swap]
      ring
    _ = ∑ p, f p := by rw [←sum_div,sum_add_distrib,eq]; ring
    _ = _ := rfl

end ECDLP.Mask
end
