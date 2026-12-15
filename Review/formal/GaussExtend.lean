import Review.formal.GaussFrame
import Mathlib.Tactic

/-!
# Lifting integral frames through a horizontal symplectic quotient

With a distinguished horizontal unit vector, append an arbitrary
integer row above P and a zero row above Q. The new alternating pairing
stays zero. An explicit left inverse transports primitivity.
-/

namespace ECDLP.Gauss.Layer
open Matrix
open scoped Matrix

variable {ι : Type} [DecidableEq ι]
abbrev Rest (i : ι) := {j // j ≠ i}

def pad {R : Type} (i : ι) (a : R) (v : Rest i → R) : ι → R :=
  fun j => if h : j=i then a else v ⟨j,h⟩

@[simp] theorem pad_self {R : Type} (i : ι) (a : R) (v : Rest i → R) : pad i a v i = a := by
  simp [pad]

@[simp] theorem pad_rest {R : Type} {i : ι} (a : R) (v : Rest i → R) (j : Rest i) :
    pad i a v j.val = v j := by
  simp [pad,j.property]

def block (i : ι) (a : ℤ) (v : Rest i → ℤ)
    (A : Matrix (Rest i) (Rest i) ℤ) : Matrix ι ι ℤ :=
  Matrix.of (pad i (pad i a v) (fun j => pad i 0 (A j)))

variable {i : ι} {A B : Matrix (Rest i) (Rest i) ℤ}
variable {v w : Rest i → ℤ} {a b : ℤ}

@[simp] theorem block_first : block i a v A i = pad i a v := by
  change pad i (pad i a v) (fun j => pad i 0 (A j)) i = _
  rw [pad_self]

@[simp] theorem block_rest (j : Rest i) : block i a v A j.val = pad i 0 (A j) := by
  change pad i (pad i a v) (fun j => pad i 0 (A j)) j.val = _
  rw [pad_rest]

theorem by_coord {C : ι → Prop} (h : C i) (t : ∀ j : Rest i, C j.val) : ∀ j, C j := by
  intro j
  by_cases e : j=i
  · exact e.symm ▸ h
  · exact t ⟨j,e⟩

theorem by_pair {C : ι → ι → Prop} (h : C i i)
    (hi : ∀ k : Rest i, C i k.val) (hj : ∀ j : Rest i, C j.val i)
    (hjk : ∀ j k : Rest i, C j.val k.val) : ∀ j k, C j k :=
  by_coord (i:=i) (by_coord h hi) (fun j => by_coord (hj j) (hjk j))

theorem block_add :
    block i a v A + block i b w B = block i (a+b) (v+w) (A+B) := by
  apply Matrix.ext
  refine by_pair (i:=i) ?_ ?_ ?_ ?_ <;> simp

theorem block_one : block i 1 0 1 = 1 := by
  apply Matrix.ext
  refine by_pair (i:=i) ?_ ?_ ?_ ?_
  · simp
  · intro k
    simp [k.property.symm]
  · intro j
    simp [j.property]
  · intro j k
    simp [Matrix.one_apply, Subtype.val_inj]

variable [Fintype ι]

theorem block_mul : block i a v A * block i b w B =
    block i (a*b) (a • w + v ᵥ* B) (A*B) := by
  apply Matrix.ext
  refine by_pair (i:=i) ?_ ?_ ?_ ?_
  · rw [Matrix.mul_apply,Fintype.sum_eq_add_sum_subtype_ne _ i]
    simp
  · intro k
    rw [Matrix.mul_apply,Fintype.sum_eq_add_sum_subtype_ne _ i]
    simp [vecMul,dotProduct]
  · intro j
    rw [Matrix.mul_apply,Fintype.sum_eq_add_sum_subtype_ne _ i]
    simp
  · intro j k
    rw [Matrix.mul_apply,Fintype.sum_eq_add_sum_subtype_ne _ i]
    simp [Matrix.mul_apply]

def extend (i : ι) (F : Frame (Rest i)) (v : Rest i → ℤ) : Frame ι :=
  ⟨block i 1 v F.p,block i 0 0 F.q⟩

variable {F : Frame (Rest i)}
theorem extend_iso (h : F.Isotropic) (v : Rest i → ℤ) : (extend i F v).Isotropic := by
  apply Matrix.ext
  refine by_pair (i:=i) ?_ ?_ ?_ ?_
  · rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_eq_add_sum_subtype_ne _ i,
        Fintype.sum_eq_add_sum_subtype_ne (fun j => (extend i F v).qᵀ i j * (extend i F v).p j i) i]
    simp [extend]
  · intro k
    rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_eq_add_sum_subtype_ne _ i,
        Fintype.sum_eq_add_sum_subtype_ne (fun j => (extend i F v).qᵀ i j * (extend i F v).p j k.val) i]
    simp [extend]
  · intro j
    rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_eq_add_sum_subtype_ne _ i,
        Fintype.sum_eq_add_sum_subtype_ne (fun k => (extend i F v).qᵀ j.val k * (extend i F v).p k i) i]
    simp [extend]
  · intro j k
    have ht : (F.pᵀ * F.q) j k = (F.qᵀ * F.p) j k :=
      congrArg (fun M : Matrix (Rest i) (Rest i) ℤ => M j k) h
    rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_eq_add_sum_subtype_ne _ i,
        Fintype.sum_eq_add_sum_subtype_ne
          (fun l => (extend i F v).qᵀ j.val l * (extend i F v).p l k.val) i]
    simpa [extend,Matrix.mul_apply] using ht

theorem extend_prim (h : F.Primitive) (v : Rest i → ℤ) : (extend i F v).Primitive := by
  obtain ⟨U,V,eq⟩ := h
  refine ⟨block i 1 (-(v ᵥ* U)) U,block i 0 (-(v ᵥ* V)) V,?_⟩
  have z : (v - v ᵥ* (U*F.p)) - v ᵥ* (V*F.q) = 0 := by
    rw [sub_sub, ← vecMul_add,eq,vecMul_one,sub_self]
  simp only [extend,block_mul,block_add,one_mul,zero_mul,add_zero,one_smul,zero_smul,
    zero_sub,neg_vecMul,vecMul_vecMul, ← sub_eq_add_neg,eq,z,block_one]

end ECDLP.Gauss.Layer

