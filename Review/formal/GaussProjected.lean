import Review.formal.GaussExtend
import Review.formal.GaussConcentrate

/-!
# A horizontal quotient and its controlled lifts

The quotient metric is the Gaussian metric of the principal submatrix.
Given any column in the quotient choose an integral representative by
rounding its free horizontal coordinate. This increases the squared
norm by at most the squared length of the distinguished unit vector.
-/

noncomputable section
namespace ECDLP.Gauss.Layer
open Matrix Complex ECDLP.Gauss.Metric
open scoped Matrix ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s : Packet ι} {i : ι}

def sub {R : Type} (i : ι) (A : Matrix ι ι R) : Matrix (Rest i) (Rest i) R :=
  A.submatrix Subtype.val Subtype.val

def lower (s : Packet ι) (i : ι) : Packet (Rest i) where
  H := sub i s.H
  a := s.a ∘ Subtype.val
  b := s.b ∘ Subtype.val
  c := s.c

theorem mul_pad {R : Type} [Semiring R] (A : Matrix ι ι R) (v : Rest i → R) (j : Rest i) :
    (A *ᵥ pad i 0 v) j.val = (sub i A *ᵥ v) j := by
  unfold mulVec dotProduct
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
  simp [sub]

theorem lower_valid (hs : s.Valid) (i : ι) : (lower s i).Valid := by
  constructor
  · change (s.H.submatrix _ _)ᵀ = s.H.submatrix _ _
    rw [transpose_submatrix,hs.1]
  intro v nv
  have ne : pad i 0 v ≠ 0 := by
    intro z
    apply nv
    funext j
    simpa using congrFun z j.val
  have e : energy s.H (pad i 0 v) = energy (lower s i).H v := by
    unfold energy
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
    simp [mul_pad,lower]
  rw [← e]
  exact hs.2 _ ne

theorem dot_pad (v : Rest i → ℝ) (w : ι → ℝ) :
    pad i 0 v ⬝ᵥ w = v ⬝ᵥ (w ∘ Subtype.val) := by
  unfold dotProduct
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
  simp

theorem dot_mul_pad (A : Matrix ι ι ℝ) (v w : Rest i → ℝ) :
    pad i 0 v ⬝ᵥ A *ᵥ pad i 0 w = v ⬝ᵥ sub i A *ᵥ w := by
  rw [dot_pad]
  congr 1
  exact funext (mul_pad A w)

theorem inv_norm (Y : Matrix ι ι ℝ) (hs : Yᵀ=Y) (hy : IsUnit Y.det)
    (v : Rest i → ℝ) (e : ℝ) :
    let w := pad i 0 v
    let p := Y *ᵥ w + Pi.single i e
    p ⬝ᵥ Y⁻¹ *ᵥ p = v ⬝ᵥ sub i Y *ᵥ v + e^2 * Y⁻¹ i i := by
  dsimp only
  have mix : (Y *ᵥ pad i 0 v) ⬝ᵥ Y⁻¹ *ᵥ Pi.single i e = 0 := by
    rw [← vecMul_transpose, hs, ← dotProduct_mulVec, mulVec_mulVec, mul_nonsing_inv _ hy,
      one_mulVec, dotProduct_single, pad_self,zero_mul]
  rw [mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hy, one_mulVec, add_dotProduct,
    dotProduct_add,dotProduct_add,mix,single_dotProduct,single_dotProduct,pad_self,
    dotProduct_comm (Y *ᵥ _),dot_mul_pad]
  rw [show (Y⁻¹ *ᵥ Pi.single i e) i = Y⁻¹ i i * e from dotProduct_single _ e i]
  ring

theorem lift (hs : s.Valid) (i : ι) (p q : Rest i → ℝ) :
    ∃ k : ℤ, lengthSq s.H (pad i (k:ℝ) p) (pad i 0 q) ≤
      lengthSq (lower s i).H p q + (s.H.map re)⁻¹ i i := by
  let M := s.H.map im
  let Y := s.H.map re
  let Q := pad i 0 q
  let D := p + sub i M *ᵥ q
  let v := (sub i Y)⁻¹ *ᵥ D
  let u := Y *ᵥ pad i 0 v
  let a := u i - (M *ᵥ Q) i
  let k : ℤ := ⌊a⌋
  let e := (k:ℝ) - a
  have bound : e^2 ≤ 1 := by
    have h : e ≤ 0 := sub_nonpos.mpr (Int.floor_le a)
    have lo : -1 < e := by unfold e k; linarith [Int.lt_floor_add_one a]
    nlinarith
  have sy : Yᵀ=Y := by unfold Y; rw [← transpose_map,hs.1]
  have uy : IsUnit Y.det := hs.2.unit hs.1
  have ud : IsUnit (sub i Y).det :=
    (lower_valid hs i).2.unit (lower_valid hs i).1
  have ev : sub i Y *ᵥ v = D := by
    unfold v
    rw [mulVec_mulVec,mul_nonsing_inv _ ud,one_mulVec]
  have eq : pad i (k:ℝ) p + M *ᵥ Q = u + Pi.single i e := by
    funext j
    by_cases h : j=i
    · subst j
      simp only [Pi.add_apply,pad_self,Pi.single_eq_same]
      unfold e a
      ring
    · let l : Rest i := ⟨j,h⟩
      change (pad i (k:ℝ) p + M *ᵥ pad i 0 q) l.val =
        (Y *ᵥ pad i 0 v + Pi.single i e : ι → ℝ) l.val
      rw [Pi.add_apply, Pi.add_apply, pad_rest, mul_pad, mul_pad, ev,
        Pi.single_eq_of_ne l.property, add_zero]
      rfl
  have pos : 0 ≤ Y⁻¹ i i := (Metric.real_posdef hs).inv.posSemidef.diag_nonneg
  refine ⟨k,?_⟩
  change (pad i (k:ℝ) p + M *ᵥ Q) ⬝ᵥ Y⁻¹ *ᵥ (pad i (k:ℝ) p + M *ᵥ Q)
    + Q ⬝ᵥ Y *ᵥ Q ≤ D ⬝ᵥ v + q ⬝ᵥ sub i Y *ᵥ q + Y⁻¹ i i
  have inv : (u + Pi.single i e) ⬝ᵥ Y⁻¹ *ᵥ (u + Pi.single i e) =
      v ⬝ᵥ sub i Y *ᵥ v + e^2 * Y⁻¹ i i := inv_norm Y sy uy v e
  rw [eq,inv,ev,dotProduct_comm v,show Q ⬝ᵥ Y *ᵥ Q = _ from dot_mul_pad Y q q]
  linarith [mul_le_of_le_one_left pos bound]

end ECDLP.Gauss.Layer

