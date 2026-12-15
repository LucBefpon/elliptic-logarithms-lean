import Review.formal.GaussFrame
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Complex Gaussian matrix under one coordinate Fourier transform

The quadratic form uses an ordinary transpose. Positivity uses the real
part of the Hermitian form. The graph calculation below also tracks the
real metric of every integral frame through the swap.
-/

noncomputable section
namespace ECDLP.Gauss
open Complex Matrix
open scoped Matrix ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Metric

def energy (H : Matrix ι ι ℂ) (z : ι → ℂ) : ℝ :=
  ∑ j, (conj (z j) * (H *ᵥ z) j).re

def Positive (H : Matrix ι ι ℂ) : Prop :=
  ∀ z : ι → ℂ, z ≠ 0 → 0 < energy H z

def quad (H : Matrix ι ι ℂ) (z : ι → ℂ) : ℂ := z ⬝ᵥ H *ᵥ z

/-- Erase one coordinate without changing the index type. -/
def clear (i : ι) (z : ι → ℂ) := Function.update z i 0

def cut (H : Matrix ι ι ℂ) (i : ι) : Matrix ι ι ℂ :=
  Matrix.of (fun j k => if j=i ∨ k=i then 0 else H j k)

def side (H : Matrix ι ι ℂ) (i : ι) := Function.update (H i) i I

def pivot (H : Matrix ι ι ℂ) (i : ι) : Matrix ι ι ℂ :=
  cut H i - (H i i)⁻¹ • vecMulVec (side H i) (side H i)

variable {H : Matrix ι ι ℂ} {i : ι}

theorem Positive.diag (hp : Positive H) (i : ι) : 0 < (H i i).re := by
  have hn : (Pi.single i 1 : ι → ℂ) ≠ 0 := by
    intro e
    have := congrFun e i
    simp at this
  have p := hp _ hn
  unfold energy at p
  rw [Finset.sum_eq_single i] at p
  · simpa [mulVec_single_one] using p
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · simp

theorem Positive.ne (hp : Positive H) (i : ι) : H i i ≠ 0 :=
  fun e => by have := hp.diag i; simp [e] at this

omit [Fintype ι] in
theorem pivot_symm (hs : Hᵀ = H) (i : ι) : (pivot H i)ᵀ = pivot H i := by
  have c : (cut H i)ᵀ = cut H i := by
    ext j k
    have e : H k j = H j k := congrArg (fun M : Matrix ι ι ℂ => M j k) hs
    simp only [transpose_apply, cut, of_apply, e, or_comm]
  rw [pivot, transpose_sub, transpose_smul, transpose_vecMulVec, c]

omit [Fintype ι] in
theorem update_eq (v : ι → ℂ) (i : ι) (t : ℂ) :
    Function.update v i t = clear i v + Pi.single i t := by
  funext j
  by_cases e : j=i
  · simp [e,clear]
  · simp [e,clear]

omit [Fintype ι] in
theorem decomp (v : ι → ℂ) (i : ι) : v = clear i v + Pi.single i (v i) := by
  simpa using update_eq v i (v i)

theorem update_dot (v z : ι → ℂ) (i : ι) (t : ℂ) :
    v ⬝ᵥ Function.update z i t = v ⬝ᵥ clear i z + v i*t := by
  rw [update_eq, dotProduct_add, dotProduct_single]

theorem update_mul (M : Matrix ι ι ℂ) (v : ι → ℂ) (i j : ι) (t : ℂ) :
    (M *ᵥ (Function.update v i t)) j = (M *ᵥ clear i v) j + M j i*t :=
  update_dot (M j) v i t

theorem mul_split (M : Matrix ι ι ℂ) (v : ι → ℂ) (i j : ι) :
    (M *ᵥ v) j = (M *ᵥ clear i v) j + M j i*v i := by
  simpa using update_mul M v i j (v i)

theorem cut_mul (M : Matrix ι ι ℂ) (i : ι) (v : ι → ℂ) :
    cut M i *ᵥ v = clear i (M *ᵥ clear i v) := by
  funext j
  by_cases e : j=i
  · subst j
    simp [mulVec, dotProduct, cut, clear]
  · rw [show clear i (M *ᵥ clear i v) j = (M *ᵥ clear i v) j by simp [clear,e]]
    apply Finset.sum_congr rfl
    intro k _
    by_cases t : k = i
    · simp [cut,clear,t]
    · simp [cut,clear,t,e]

theorem side_dot (M : Matrix ι ι ℂ) (i : ι) (v : ι → ℂ) :
    side M i ⬝ᵥ v = (M *ᵥ clear i v) i + I*v i := by
  rw [dotProduct_comm, side, update_dot, mul_comm (v i), dotProduct_comm v]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : j=i
  · simp [clear,e]
  · simp [clear,e]

theorem clear_dot (v z : ι → ℂ) (i : ι) :
    v ⬝ᵥ clear i z = clear i v ⬝ᵥ z := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : j=i <;> simp [clear,e]

omit [DecidableEq ι] in
theorem sym_dot (hs : Hᵀ = H) (z w : ι → ℂ) :
    z ⬝ᵥ H *ᵥ w = w ⬝ᵥ H *ᵥ z := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]

theorem quad_update (hs : Hᵀ = H) (i : ι) (v : ι → ℂ) (t : ℂ) :
    quad H (Function.update v i t) =
      H i i*t^2 + 2*(H *ᵥ clear i v) i*t + quad H (clear i v) := by
  rw [quad, update_eq, add_dotProduct, mulVec_add, dotProduct_add, dotProduct_add,
      sym_dot hs (clear i v) (Pi.single i t), single_dotProduct,
      single_dotProduct]
  have e : (H *ᵥ Pi.single i t) i = H i i*t := dotProduct_single (H i) t i
  rw [e]
  unfold quad
  ring

theorem pivot_mul (M : Matrix ι ι ℂ) (i j : ι) (v : ι → ℂ) :
    (pivot M i *ᵥ v) j =
      clear i (M *ᵥ clear i v) j -
        (M i i)⁻¹ * (side M i j * ((M *ᵥ clear i v) i + I*v i)) := by
  rw [pivot, sub_mulVec, cut_mul, smul_mulVec, vecMulVec_mulVec, side_dot]
  rfl

theorem pivot_quad (M : Matrix ι ι ℂ) (i : ι) (v : ι → ℂ) :
    quad (pivot M i) v =
      quad M (clear i v) - ((M *ᵥ clear i v) i + I*v i)^2 / M i i := by
  have out : (vecMulVec (side M i) (side M i)) *ᵥ v =
      (side M i ⬝ᵥ v) • side M i := by
    rw [vecMulVec_mulVec]
    funext j
    change side M i j * (side M i ⬝ᵥ v) = (side M i ⬝ᵥ v)*side M i j
    ring
  rw [quad, pivot, sub_mulVec, cut_mul, smul_mulVec, out,
    dotProduct_sub, clear_dot, dotProduct_smul, dotProduct_smul,
    dotProduct_comm v (side M i), side_dot, smul_eq_mul, smul_eq_mul]
  unfold quad
  ring

/-- The transformed graph coordinate. -/
def forward (H : Matrix ι ι ℂ) (i : ι) (z : ι → ℂ) :=
  Function.update z i (I*(H *ᵥ z) i)

theorem forward_mul (hs : Hᵀ = H) (hn : H i i ≠ 0) (z : ι → ℂ) :
    pivot H i *ᵥ forward H i z = Function.update (H *ᵥ z) i (I*z i) := by
  have same : clear i (forward H i z) = clear i z := by simp [clear,forward]
  have fine : forward H i z i = I*(H *ᵥ z) i := by simp [forward]
  have eq : (H *ᵥ clear i z) i + I*(I*(H *ᵥ z) i) = -(H i i * z i) := by
    rw [← mul_assoc I, I_mul_I, mul_split H z i i]
    ring
  funext j
  rw [pivot_mul, same, fine, eq]
  by_cases e : j=i
  · subst j
    simp only [clear, side, Function.update_self]
    field_simp
    ring
  · have hj : H i j = H j i := congrArg (fun M : Matrix ι ι ℂ => M j i) hs
    rw [Function.update_of_ne e, mul_split H z i j]
    simp only [clear, side, Function.update_of_ne e, hj]
    field_simp
    ring

theorem energy_forward (hs : Hᵀ = H) (hn : H i i ≠ 0) (z : ι → ℂ) :
    energy (pivot H i) (forward H i z) = energy H z := by
  unfold energy
  rw [forward_mul hs hn]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : j=i
  · subst j
    simp [forward, mul_re, mul_comm]
  · simp only [forward, Function.update_of_ne e]

theorem forward_surj (hn : H i i ≠ 0) (w : ι → ℂ) :
    ∃ z : ι → ℂ, forward H i z = w := by
  let t := (-I*w i - (H *ᵥ clear i w) i) / H i i
  refine ⟨Function.update w i t,?_⟩
  funext j
  by_cases e : j=i
  · subst j
    rw [forward, Function.update_self, update_mul]
    unfold t
    field_simp
    ring_nf
    simp [I_sq]
  · simp [forward,e]

theorem Positive.pivot (hp : Positive H) (hs : Hᵀ = H) (i : ι) :
    Positive (Metric.pivot H i) := by
  intro w hw
  obtain ⟨z,rfl⟩ := forward_surj (hp.ne i) w
  rw [energy_forward hs (hp.ne i)]
  apply hp
  intro e
  subst z
  apply hw
  simp [forward]

end Metric
end ECDLP.Gauss
