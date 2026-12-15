import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Integer frames for Fourier reduction

A primitive isotropic d-frame is a pair of integral square matrices P,Q
with PᵀQ=QᵀP and an integral left inverse of their vertical concatenation.
Only upper symmetric shears and Fourier rotations are used. A singular
lower block can be made nonsingular by at most d single-coordinate swaps
without any growth of the maximum absolute entry.
-/

namespace ECDLP.Gauss
open Matrix
open scoped Matrix

structure Frame (ι : Type) where
  p : Matrix ι ι ℤ
  q : Matrix ι ι ℤ

inductive Move (ι : Type)
  | one (i : ι)
  | all
  | shear (K : Matrix ι ι ℤ) (symm : Kᵀ = K)

namespace Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Isotropic (F : Frame ι) : Prop := F.pᵀ * F.q = F.qᵀ * F.p
def Primitive (F : Frame ι) : Prop :=
  ∃ u v : Matrix ι ι ℤ, u * F.p + v * F.q = 1

def rotate (F : Frame ι) (i : ι) : Frame ι :=
  ⟨F.p.updateRow i (-F.q i), F.q.updateRow i (F.p i)⟩

def move (F : Frame ι) (s : Move ι) : Frame ι :=
  match s with
  | .one i => F.rotate i
  | .all => ⟨-F.q, F.p⟩
  | .shear K _ => ⟨F.p-K*F.q, F.q⟩

def walk (F : Frame ι) (l : List (Move ι)) : Frame ι :=
  l.foldl move F

@[simp] theorem walk_nil (F : Frame ι) : F.walk [] = F := rfl
@[simp] theorem walk_cons (F : Frame ι) (m : Move ι) (l : List (Move ι)) :
    F.walk (m::l) = (F.move m).walk l := rfl
theorem walk_append (F : Frame ι) (l r : List (Move ι)) :
    F.walk (l++r) = (F.walk l).walk r := List.foldl_append

variable {F : Frame ι}

theorem Isotropic.rotate (h : F.Isotropic) (i : ι) : (F.rotate i).Isotropic := by
  have eq : (F.rotate i).pᵀ * (F.rotate i).q - (F.rotate i).qᵀ * (F.rotate i).p =
      F.pᵀ * F.q - F.qᵀ * F.p := by
    ext j k
    simp only [Frame.rotate, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    by_cases e : l = i
    · simp only [e, Matrix.updateRow_self, Pi.neg_apply]
      ring
    · simp only [Matrix.updateRow_ne e]
  exact sub_eq_zero.mp (eq.trans (sub_eq_zero.mpr h))

theorem Primitive.rotate (h : F.Primitive) (i : ι) : (F.rotate i).Primitive := by
  obtain ⟨u,v,e⟩ := h
  refine ⟨u.updateCol i (fun j => -v j i), v.updateCol i (fun j => u j i), ?_⟩
  rw [← e]
  ext j k
  simp only [Frame.rotate, Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  by_cases t : l = i
  · simp only [t, Matrix.updateRow_self, Pi.neg_apply, Matrix.updateCol_apply, ↓reduceIte]
    ring
  · simp only [Matrix.updateRow_ne t, Matrix.updateCol_apply, t, ↓reduceIte]

theorem Isotropic.move (h : F.Isotropic) (s : Move ι) : (F.move s).Isotropic := by
  cases s with
  | one i => exact h.rotate i
  | all =>
    change (-F.q)ᵀ * F.p = F.pᵀ * (-F.q)
    unfold Isotropic at h
    rw [transpose_neg, neg_mul, mul_neg, h]
  | shear K hk =>
    change (F.p-K*F.q)ᵀ * F.q = F.qᵀ * (F.p-K*F.q)
    unfold Isotropic at h
    rw [transpose_sub, transpose_mul, hk, sub_mul, mul_sub, h, mul_assoc]

theorem Primitive.move (h : F.Primitive) (s : Move ι) : (F.move s).Primitive := by
  cases s with
  | one i => exact h.rotate i
  | all =>
    obtain ⟨u,v,e⟩ := h
    refine ⟨-v,u,?_⟩
    change -v * -F.q + u*F.p = 1
    rw [neg_mul_neg, add_comm, e]
  | shear K _ =>
    obtain ⟨u,v,e⟩ := h
    refine ⟨u,v+u*K,?_⟩
    change u*(F.p-K*F.q) + (v+u*K)*F.q = 1
    rw [← e]
    noncomm_ring

theorem Isotropic.walk (h : F.Isotropic) (l : List (Move ι)) :
    (F.walk l).Isotropic := by
  induction l generalizing F with
  | nil => exact h
  | cons m _ ih => exact ih (h.move m)

theorem Primitive.walk (h : F.Primitive) (l : List (Move ι)) :
    (F.walk l).Primitive := by
  induction l generalizing F with
  | nil => exact h
  | cons m _ ih => exact ih (h.move m)

theorem Primitive.unit_of_zero (h : F.Primitive) (hq : F.q = 0) : IsUnit F.p.det := by
  obtain ⟨u,v,e⟩ := h
  rw [hq, mul_zero, add_zero] at e
  apply isUnit_of_mul_isUnit_right (x:=u.det)
  rw [← Matrix.det_mul, e, Matrix.det_one]
  exact isUnit_one

theorem Primitive.p_ne (h : F.Primitive) {x : ι → ℤ} (hx : x ≠ 0)
    (hq : F.q *ᵥ x = 0) : ∃ i, (F.p *ᵥ x) i ≠ 0 := by
  obtain ⟨u,v,e⟩ := h
  by_contra! hz
  have hp : F.p *ᵥ x = 0 := funext hz
  apply hx
  calc
    x = (u*F.p + v*F.q) *ᵥ x := by rw [e, one_mulVec]
    _ = 0 := by rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hp, hq, mulVec_zero,
      mulVec_zero, zero_add]

/-- A pivot that increases the rank strictly, by looking at a single
nonzero vector in the current kernel. -/
theorem shrink_kernel (h : F.Isotropic) {x : ι → ℤ} (hx : F.q *ᵥ x = 0)
    {i : ι} (hi : (F.p *ᵥ x) i ≠ 0) {z : ι → ℤ}
    (hz : (F.rotate i).q *ᵥ z = 0) :
    F.q *ᵥ z = 0 ∧ ((F.rotate i).p *ᵥ z) i = 0 := by
  have orth : (F.p *ᵥ x) ⬝ᵥ (F.q *ᵥ z) = 0 := by
    unfold Isotropic at h
    rw [dotProduct_mulVec, vecMul_mulVec, h, ← vecMul_mulVec, hx, zero_vecMul, zero_dotProduct]
  have off (j : ι) (hj : j ≠ i) : (F.q *ᵥ z) j = 0 := by
    have a := congrFun hz j
    simp only [rotate, mulVec, updateRow_ne hj, Pi.zero_apply] at a
    exact a
  have on : (F.q *ᵥ z) i = 0 := by
    unfold dotProduct at orth
    rw [Finset.sum_eq_single i] at orth
    · exact (mul_eq_zero.mp orth).resolve_left hi
    · intro j _ hji
      rw [off j hji, mul_zero]
    · simp
  refine ⟨?_, ?_⟩
  · funext j
    by_cases hj : j = i
    · subst j; exact on
    · exact off j hj
  · change ((F.p.updateRow i (-F.q i)) i) ⬝ᵥ z = 0
    rw [updateRow_self, neg_dotProduct]
    exact neg_eq_zero.mpr on

/-- If every possible P-support of a Q-kernel vector is in s, at most
card(s) rotations suffice to reach a nonsingular Q. -/
theorem full_support (h : F.Isotropic) (hp : F.Primitive) (s : Finset ι)
    (cover : ∀ x : ι → ℤ, F.q *ᵥ x = 0 → ∀ i, (F.p *ᵥ x) i ≠ 0 → i ∈ s) :
    ∃ l : List ι, l.length ≤ s.card ∧ (F.walk (l.map Move.one)).q.det ≠ 0 := by
  induction s using Finset.strongInductionOn generalizing F with
  | _ s ih =>
    by_cases hq : F.q.det = 0
    · obtain ⟨x,hx,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hq
      obtain ⟨i,hi⟩ := hp.p_ne hx hz
      have mem := cover x hz i hi
      have rest : ∀ z : ι → ℤ, (F.rotate i).q *ᵥ z = 0 →
          ∀ j, ((F.rotate i).p *ᵥ z) j ≠ 0 → j ∈ s.erase i := by
        intro z hzz j hj
        obtain ⟨eq, he⟩ := shrink_kernel h hz hi hzz
        have ne : j ≠ i := by intro e; subst j; contradiction
        apply Finset.mem_erase.mpr
        refine ⟨ne, cover z eq j ?_⟩
        simp only [rotate, mulVec, updateRow_ne ne] at hj
        exact hj
      obtain ⟨l,hl,hw⟩ := ih _ (Finset.erase_ssubset mem) (h.rotate i) (hp.rotate i) rest
      refine ⟨i::l, ?_, hw⟩
      rw [List.length_cons]
      have := Finset.card_lt_card (Finset.erase_ssubset mem)
      omega
    · exact ⟨[],Nat.zero_le _,hq⟩

theorem full (h : F.Isotropic) (hp : F.Primitive) :
    ∃ l : List ι, l.length ≤ Fintype.card ι ∧ (F.walk (l.map Move.one)).q.det ≠ 0 :=
  full_support h hp Finset.univ (fun _ _ _ _ => Finset.mem_univ _)

end Frame
end ECDLP.Gauss
