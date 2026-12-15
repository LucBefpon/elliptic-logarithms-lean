import Review.formal.GaussMetric
import Mathlib.Tactic.Linarith

/-!
# The covariance of the Gram matrix

For H = Y-iX the real graph coordinates of z are
(q,p) = (Re z, -Im(Hz)). The Fourier pivot rotates the corresponding
coordinate pair (pᵢ,qᵢ) to (-qᵢ,pᵢ). Its energy is exactly the Gram
metric on the integer frame. All transformations below are valid even
if either block of that frame has lost rank.
-/
noncomputable section
namespace ECDLP.Gauss.Metric
open Complex Matrix
open scoped Matrix ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {H : Matrix ι ι ℂ}

def asR : Matrix ι ι ℤ →+* Matrix ι ι ℝ := (Int.castRingHom ℝ).mapMatrix
def asC : Matrix ι ι ℤ →+* Matrix ι ι ℂ := (Int.castRingHom ℂ).mapMatrix

def reV (z : ι → ℂ) := fun i => (z i).re
def imV (z : ι → ℂ) := fun i => (z i).im
def cV (u : ι → ℝ) := fun i => (u i : ℂ)

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem re_cV (u : ι → ℝ) : reV (cV u) = u := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem im_cV (u : ι → ℝ) : imV (cV u) = 0 := by ext; simp [imV,cV]

omit [DecidableEq ι] in
theorem re_mul (M : Matrix ι ι ℂ) (z : ι → ℂ) :
    reV (M *ᵥ z) = M.map re *ᵥ reV z - M.map im *ᵥ imV z := by
  funext j
  simp only [reV, imV, mulVec, dotProduct, re_sum, mul_re, Pi.sub_apply,
    Matrix.map_apply, Finset.sum_sub_distrib]

omit [DecidableEq ι] in
theorem im_mul (M : Matrix ι ι ℂ) (z : ι → ℂ) :
    imV (M *ᵥ z) = M.map re *ᵥ imV z + M.map im *ᵥ reV z := by
  funext j
  simp only [reV, imV, mulVec, dotProduct, im_sum, mul_im, Pi.add_apply,
    Matrix.map_apply, Finset.sum_add_distrib]

omit [DecidableEq ι] in
theorem energy_split (hs : Hᵀ = H) (z : ι → ℂ) :
    energy H z = reV z ⬝ᵥ (H.map re *ᵥ reV z) + imV z ⬝ᵥ (H.map re *ᵥ imV z) := by
  have e : energy H z =
      reV z ⬝ᵥ reV (H *ᵥ z) + imV z ⬝ᵥ imV (H *ᵥ z) := by
    simp only [energy, reV, imV, dotProduct, mul_re, conj_re, conj_im, neg_mul,
      sub_neg_eq_add, Finset.sum_add_distrib]
  have sym : (H.map im)ᵀ = H.map im := by rw [← transpose_map, hs]
  have mix : reV z ⬝ᵥ H.map im *ᵥ imV z = imV z ⬝ᵥ H.map im *ᵥ reV z := by
    rw [dotProduct_mulVec, ← mulVec_transpose, sym, dotProduct_comm]
  rw [e, re_mul, im_mul, dotProduct_sub, dotProduct_add, mix]
  ring

omit [DecidableEq ι] in
theorem energy_real (hs : Hᵀ = H) (x : ι → ℝ) :
    energy H (cV x) = x ⬝ᵥ H.map re *ᵥ x := by simp [energy_split hs]

theorem Positive.unit (hp : Positive H) (hs : Hᵀ = H) :
    IsUnit (H.map re).det := by
  apply isUnit_iff_ne_zero.mpr
  intro hz
  obtain ⟨x,hx,hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hn : cV x ≠ 0 := by
    intro z
    apply hx
    funext j
    exact ofReal_eq_zero.mp (congrFun z j)
  have he := hp (cV x) hn
  rw [energy_real hs, hy, dotProduct_zero] at he
  exact (lt_irrefl _) he

def diff (H : Matrix ι ι ℂ) (F : Frame ι) :=
  asR F.p + H.map im * asR F.q

def gram (H : Matrix ι ι ℂ) (F : Frame ι) :=
  (diff H F)ᵀ * (H.map re)⁻¹ * diff H F +
    (asR F.q)ᵀ * H.map re * asR F.q

theorem gram_symm (hs : Hᵀ = H) (F : Frame ι) :
    (gram H F)ᵀ = gram H F := by
  simp only [gram, transpose_add, transpose_mul, transpose_transpose, transpose_nonsing_inv,
    ← transpose_map, hs, Matrix.mul_assoc]

def Graph (H : Matrix ι ι ℂ) (F : Frame ι) (u : ι → ℝ) (z : ι → ℂ) : Prop :=
  reV z = asR F.q *ᵥ u ∧ - imV (H *ᵥ z) = asR F.p *ᵥ u

variable {F : Frame ι} {u : ι → ℝ} {z : ι → ℂ}

theorem graph_exists (hp : Positive H) (hs : Hᵀ = H) (F : Frame ι) (u : ι → ℝ) :
    ∃ z : ι → ℂ, Graph H F u z := by
  let x := asR F.q *ᵥ u
  let y := - ((H.map re)⁻¹ *ᵥ (diff H F *ᵥ u))
  let z : ι → ℂ := fun i => x i + (y i:ℂ)*I
  have rx : reV z = x := by funext i; simp [reV,z]
  have iy : imV z = y := by funext i; simp [imV,z]
  refine ⟨z, rx, ?_⟩
  rw [im_mul, rx, iy]
  unfold x y diff
  rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ (hp.unit hs), one_mulVec,
    add_mulVec, ← mulVec_mulVec]
  abel

theorem Graph.energy_eq (g : Graph H F u z) (hp : Positive H) (hs : Hᵀ = H) :
    energy H z = u ⬝ᵥ gram H F *ᵥ u := by
  have eq : diff H F *ᵥ u = - (H.map re *ᵥ imV z) := by
    rw [diff, add_mulVec, ← mulVec_mulVec, ← g.1, ← g.2, im_mul]
    abel
  have e : (H.map re)⁻¹ *ᵥ (diff H F *ᵥ u) = -imV z := by
    rw [eq, mulVec_neg, mulVec_mulVec, nonsing_inv_mul _ (hp.unit hs), one_mulVec]
  rw [energy_split hs, gram, add_mulVec, dotProduct_add]
  simp only [← mulVec_mulVec, e, dotProduct_mulVec u _ _, vecMul_transpose]
  rw [← g.1, eq, neg_dotProduct, dotProduct_neg, dotProduct_comm (imV z)]
  ring

theorem Graph.forward (g : Graph H F u z) (hp : Positive H) (hs : Hᵀ = H) (i : ι) :
    Graph (pivot H i) (F.rotate i) u (Metric.forward H i z) := by
  constructor
  · funext j
    by_cases t : j=i
    · subst j
      change (Metric.forward H i z i).re = _
      rw [Metric.forward, Function.update_self, I_mul_re]
      rw [show -((H *ᵥ z) i).im = _ from congrFun g.2 i]
      simp only [Frame.rotate, asR, RingHom.mapMatrix_apply, mulVec, dotProduct, map_apply,
        updateRow_self]
    · change (Metric.forward H i z j).re = _
      rw [Metric.forward, Function.update_of_ne t, show (z j).re = _ from congrFun g.1 j]
      simp only [Frame.rotate, asR, RingHom.mapMatrix_apply, mulVec, dotProduct, map_apply,
        updateRow_ne t]
  · rw [forward_mul hs (hp.ne i)]
    funext j
    by_cases t : j=i
    · subst j
      simp only [Pi.neg_apply, imV, Function.update_self, I_mul_im]
      rw [show (z i).re = _ from congrFun g.1 i]
      simp only [Frame.rotate, asR, RingHom.mapMatrix_apply, mulVec, dotProduct, map_apply,
        updateRow_self, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]
    · simp only [Pi.neg_apply, imV, Function.update_of_ne t]
      rw [show -((H *ᵥ z) j).im = _ from congrFun g.2 j]
      simp only [Frame.rotate, asR, RingHom.mapMatrix_apply, mulVec, dotProduct, map_apply,
        updateRow_ne t]

private theorem eq_of_quad (M N : Matrix ι ι ℝ) (hm : Mᵀ = M) (hn : Nᵀ = N)
    (h : ∀ x : ι → ℝ, x ⬝ᵥ M *ᵥ x = x ⬝ᵥ N *ᵥ x) : M=N := by
  ext i j
  let b (k : ι) : ι → ℝ := Pi.single k 1
  have ii := h (b i)
  have jj := h (b j)
  have ij := h (b i+b j)
  simp only [mulVec_add, add_dotProduct, dotProduct_add, b, single_dotProduct,
      one_mul, mulVec_single_one, col_apply] at ii jj ij
  have m : M j i = M i j := congrArg (fun A : Matrix ι ι ℝ => A i j) hm
  have n : N j i = N i j := congrArg (fun A : Matrix ι ι ℝ => A i j) hn
  linarith

theorem gram_pivot (hp : Positive H) (hs : Hᵀ = H) (F : Frame ι) (i : ι) :
    gram (pivot H i) (F.rotate i) = gram H F := by
  apply eq_of_quad _ _ (gram_symm (pivot_symm hs _) _) (gram_symm hs _)
  intro x
  obtain ⟨w,g⟩ := graph_exists hp hs F x
  rw [← (g.forward hp hs i).energy_eq (hp.pivot hs i) (pivot_symm hs _),
    energy_forward hs (hp.ne i), g.energy_eq hp hs]

def shear (H : Matrix ι ι ℂ) (K : Matrix ι ι ℤ) : Matrix ι ι ℂ :=
  H + I • asC K

theorem shear_re (H : Matrix ι ι ℂ) (K : Matrix ι ι ℤ) :
    (shear H K).map re = H.map re := by
  ext i j
  simp [shear, asC]

theorem shear_im (H : Matrix ι ι ℂ) (K : Matrix ι ι ℤ) :
    (shear H K).map im = H.map im + asR K := by
  ext i j
  simp [shear, asC, asR]

theorem shear_symm (hs : Hᵀ = H) {K : Matrix ι ι ℤ} (hk : Kᵀ = K) :
    (shear H K)ᵀ = shear H K := by
  have ksym : (asC K)ᵀ = asC K := by
    rw [asC, RingHom.mapMatrix_apply, ← transpose_map, hk]
  rw [shear, transpose_add, transpose_smul, hs, ksym]

theorem Positive.shear (hp : Positive H) (hs : Hᵀ = H) {K : Matrix ι ι ℤ} (hk : Kᵀ=K) :
    Positive (Metric.shear H K) := by
  intro z hz
  rw [energy_split (shear_symm hs hk), shear_re, ← energy_split hs]
  exact hp z hz

theorem gram_shear (H : Matrix ι ι ℂ) (F : Frame ι) {K : Matrix ι ι ℤ} (hk : Kᵀ=K) :
    gram (shear H K) (F.move (.shear K hk)) = gram H F := by
  have aux : diff (shear H K) (F.move (.shear K hk)) = diff H F := by
    change asR (F.p-K*F.q)+(shear H K).map im * asR F.q = _
    rw [map_sub, map_mul, shear_im, add_mul, diff]
    abel
  rw [gram, aux, shear_re]
  rfl

/-- At a horizontal primitive frame, the Gaussian is in the original dual
metric after a unimodular change of summation coordinates. -/
theorem gram_final (hp : Positive H) (hs : Hᵀ=H)
    (hq : F.q=0) (hu : IsUnit F.p.det) :
    H.map re = asR F.p * (gram H F)⁻¹ * (asR F.p)ᵀ := by
  have unit : IsUnit (asR F.p).det :=
    ((asR F.p).isUnit_iff_isUnit_det).mp (((F.p.isUnit_iff_isUnit_det).mpr hu).map asR)
  have ut : IsUnit (asR F.p)ᵀ.det := by rw [det_transpose]; exact unit
  simp only [gram, diff, hq, map_zero, mul_zero, add_zero, transpose_zero, zero_mul]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ (hp.unit hs),
    Matrix.mul_nonsing_inv_cancel_left _ _ unit, Matrix.nonsing_inv_mul_cancel_right _ _ ut]

end ECDLP.Gauss.Metric
