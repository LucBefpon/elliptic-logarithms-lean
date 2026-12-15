import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

/-!
# Rectangular character expansions and local translation matrices

For fixed x the right hand side of a bilinear box summand is a character
of y on an integer box. The left coefficient and the character may both
depend arbitrarily on x. The box endpoints are independent of x.
-/

noncomputable section
namespace ECDLP.Mask
open Finset Matrix

abbrev Cube (D : Type) (n : ℕ) := D → Fin n

variable {D : Type} {B h : ℕ}

def castVec (x : Cube D B) : D → ℤ := fun i => (x i).val

theorem castVec_injective : Function.Injective (castVec (D:=D) (B:=B)) := by
  intro x y e
  funext i
  exact Fin.ext (by exact_mod_cast (show ((x i).val : ℤ) = (y i).val from congrFun e i))

def shift (x : Cube D B) (u v : Cube D h) : D → ℤ :=
  castVec x + (castVec u - castVec v)

theorem shift_eq (x : Cube D B) (u v : Cube D h) :
    shift x u v = castVec x ↔ u = v := by
  rw [shift, add_eq_left, sub_eq_zero, castVec_injective.eq_iff]

theorem shift_injective (x : Cube D B) (u : Cube D h) :
    Function.Injective (shift x u) := by
  intro v w e
  exact castVec_injective (sub_right_inj.mp (add_left_cancel e))

structure Atom (D : Type) (B : ℕ) where
  coeff : Cube D B → ℂ
  char : Cube D B → (D → ℤ) → ℂ
  add : ∀ x u v, char x (u + v) = char x u * char x v
  lo : D → ℤ
  hi : D → ℤ
  low : ∀ i, 0 ≤ lo i
  high : ∀ i, hi i ≤ B

def band (h : ℕ) (a b : ℤ) : Finset ℤ := Ico (a-h) (a+h) ∪ Ico (b-h) (b+h)

theorem band_count (h : ℕ) (a b : ℤ) :
    #(band h a b) ≤ 4*h := by
  apply (card_union_le _ _).trans
  rw [Int.card_Ico, Int.card_Ico]
  omega

theorem away {a b t : ℤ} (e : t ∉ band h a b) (u v : Fin h) :
    (a ≤ t + ((u.val : ℤ) - v.val) ∧ t + ((u.val : ℤ) - v.val) < b) ↔
      (a ≤ t ∧ t < b) := by
  simp only [band, mem_union, mem_Ico] at e
  omega

def options (h : ℕ) [NeZero h] (a b : ℤ) (t : Fin B) : Finset (Fin h) :=
  if (t.val:ℤ) ∈ band h a b then univ else {0}

theorem options_cost (B h : ℕ) [NeZero h] (a b : ℤ) :
    ∑ t : Fin B, #(options h a b t) ≤ B+4*h^2 := by
  let s := univ.filter (fun t : Fin B => (t.val:ℤ) ∈ band h a b)
  have small : #s ≤ 4*h := by
    refine le_trans (card_le_card_of_injOn (fun t : Fin B => (t.val:ℤ)) ?_ ?_)
      (band_count h a b)
    · exact fun _ ht => (mem_filter.mp ht).2
    · intro i _ j _ eq
      exact Fin.ext (Int.ofNat_inj.mp eq)
  calc
    _ ≤ ∑ t : Fin B, (1 + if (t.val:ℤ) ∈ band h a b then h else 0) := by
      apply sum_le_sum
      intro t _
      unfold options
      split <;> simp
    _ = B+#s*h := by
      rw [sum_add_distrib, ←sum_filter, sum_const, sum_const, card_univ, Fintype.card_fin]
      simp [s]
    _ ≤ B+4*h^2 := by
      rw [sq, ←mul_assoc]
      gcongr

namespace Atom
variable [Fintype D] [DecidableEq D]

def inside (a : Atom D B) (y : D → ℤ) : Prop := ∀ i, a.lo i ≤ y i ∧ y i < a.hi i

open scoped Classical in
def value (a : Atom D B) (x : Cube D B) (y : D → ℤ) : ℂ :=
  if a.inside y then a.coeff x * a.char x y else 0

omit [Fintype D] [DecidableEq D] in
theorem outside (a : Atom D B) (x : Cube D B) (y : D → ℤ)
    (hy : ¬ ∃ w : Cube D B, castVec w = y) : a.value x y = 0 := by
  classical
  have off : ¬ a.inside y := by
    intro e
    apply hy
    have ok (i : D) : 0 ≤ y i ∧ y i < B := ⟨(a.low i).trans (e i).1,(e i).2.trans_le (a.high i)⟩
    refine ⟨fun i => ⟨(y i).toNat,by have := ok i; omega⟩, ?_⟩
    funext i
    exact Int.toNat_of_nonneg (ok i).1
  rw [value, ite_eq_right off]

def keys (a : Atom D B) (h : ℕ) [NeZero h] (x : Cube D B) : Finset (Cube D h) :=
  Fintype.piFinset fun i => options h (a.lo i) (a.hi i) (x i)

theorem keys_cost (a : Atom D B) (h : ℕ) [NeZero h] :
    ∑ x : Cube D B, #(a.keys h x) ≤ (B+4*h^2)^Fintype.card D := by
  simp only [keys, Fintype.card_piFinset]
  rw [← Fintype.prod_sum (fun (i : D) (t : Fin B) => #(options h (a.lo i) (a.hi i) t))]
  refine (prod_le_prod (fun i _ => options_cost B h (a.lo i) (a.hi i))).trans ?_
  simp

variable [NeZero h]

def key (a : Atom D B) (x : Cube D B) (u : Cube D h) : ↥(a.keys h x) :=
  ⟨fun i => if ((x i).val:ℤ) ∈ band h (a.lo i) (a.hi i) then u i else 0, by
    rw [keys, Fintype.mem_piFinset]
    intro i
    simp only [options]
    split <;> simp⟩

theorem inside_key (a : Atom D B) (x : Cube D B) (u v : Cube D h) :
    a.inside (shift x u v) ↔ a.inside (shift x (a.key x u).val v) := by
  apply forall_congr'
  intro i
  simp only [key,shift, Pi.add_apply,Pi.sub_apply,castVec]
  by_cases b : ((x i).val:ℤ) ∈ band h (a.lo i) (a.hi i)
  · simp [b]
  · simp only [ite_eq_right b]
    exact (away b (u i) (v i)).trans (away b 0 (v i)).symm

end Atom
end ECDLP.Mask
end
