import Review.formal.CorrPolarQuery

/-!
Finite weighted correlations, Fourier shifts and padded bilinear queries.
The enlarged sum is defined even if its weight is not supported in the original
boxes.  This permits trigonometric approximations on the whole envelope.
-/
noncomputable section
namespace Correlation.Polar
set_option autoImplicit false
open Finset
open scoped ComplexConjugate

variable {ι τ : Type}

abbrev Weight (ι : Type) := Point ι → Point ι → ℂ

def envelope (D : ι → Axis) (x y : Point ι) : Prop :=
  ∀ i, (-2*(D i).w ≤ x i - (D i).a ∧ x i - (D i).a ≤ 4*(D i).w) ∧
       (-2*(D i).v ≤ y i - (D i).b ∧ y i - (D i).b ≤ 4*(D i).v)

variable [Fintype ι] [DecidableEq ι]

def Supported (D : ι → Axis) (W : Weight ι) : Prop :=
  ∀ x y, x ∉ leftBox D ∨ y ∉ rightBox D → W x y = 0

theorem envelope_decode {D : ι → Axis} {t : Tag ι} (ht : t ∈ tags D) :
    envelope D (decode D t).1 (decode D t).2 := by
  obtain ⟨hk,hl⟩ := (mem_tags D t).mp ht
  exact fun i => (rect_of_mem hk hl i).envelope

def corr (D : ι → Axis) (W : Weight ι) (A : Matrix ι ι ℚ)
    (α β : ι → ℚ) (c d : ℚ) : ℂ :=
  ∑ p ∈ pairs D, W p.1 p.2 * (chirp A α c p.1 * conj (chirp A β d p.2))

def enlarged (D : ι → Axis) (W : Weight ι) (A : Matrix ι ι ℚ)
    (α β : ι → ℚ) (c d : ℚ) : ℂ :=
  ∑ t ∈ tags D, W (decode D t).1 (decode D t).2 *
    (chirp A α c (decode D t).1 * conj (chirp A β d (decode D t).2))

theorem corr_eq_enlarged (D : ι → Axis) (W : Weight ι) (hW : Supported D W)
    (A : Matrix ι ι ℚ) (α β : ι → ℚ) (c d : ℚ) :
    corr D W A α β c d = enlarged D W A α β c d := by
  let F (x y : Point ι) := W x y * (chirp A α c x * conj (chirp A β d y))
  have hF : ∀ x y, x ∉ leftBox D ∨ y ∉ rightBox D → F x y = 0 :=
    fun x y h => by unfold F; rw [hW x y h, zero_mul]
  rw [corr, sum_rectangles D F hF, enlarged, tags, sum_sigma]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_product]
  rfl

theorem weighted_bilinear (D : ι → Axis) (W : Weight ι) (hW : Supported D W)
    (A : Matrix ι ι ℚ) (hA : ∀ i j, A i j = A j i) (α β : ι → ℚ) (c d : ℚ) :
    corr D W A α β c d =
    ∑ r : Bits ι, ∑ k ∈ box (sumAP D r), ∑ l ∈ box (diffAP D r),
      W (invX D r k l) (invY D r k l) *
      bilinear (queryMatrix D r A α β c d) (appendOne k) (appendOne l) := by
  rw [corr_eq_enlarged D W hW, enlarged, tags, sum_sigma]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_
  exact congrArg (W (invX D r k l) (invY D r k l) * ·) (chirp_on_indices hk hl A hA α β c d)

/-- The second copy is conjugated throughout, including its Fourier shift. -/
def wave (u v : ι → ℚ) (x y : Point ι) :=
  character (u ⬝ᵥ embed x) * conj (character (v ⬝ᵥ embed y))

def expansion (T : Finset τ) (a : τ → ℂ) (u v : τ → ι → ℚ) : Weight ι :=
  fun x y => ∑ t ∈ T, a t * wave (u t) (v t) x y

omit [DecidableEq ι] in
theorem shift_chirp (A : Matrix ι ι ℚ) (α u : ι → ℚ) (c : ℚ) (x : Point ι) :
    chirp A (α+u) c x = character (u ⬝ᵥ embed x) * chirp A α c x := by
  have he : quadratic A (α+u) c (embed x) =
      u ⬝ᵥ embed x + quadratic A α c (embed x) := by
    rw [quadratic, add_dotProduct, quadratic]
    ring
  rw [chirp, he, character_add, chirp]

omit [DecidableEq ι] in
theorem wave_chirp (A : Matrix ι ι ℚ) (α β u v : ι → ℚ) (c d : ℚ) (x y : Point ι) :
    wave u v x y * (chirp A α c x * conj (chirp A β d y)) =
      chirp A (α+u) c x * conj (chirp A (β+v) d y) := by
  rw [wave, shift_chirp, shift_chirp, map_mul]
  ring

def querySum (D : ι → Axis) (A : Matrix ι ι ℚ) (α β : ι → ℚ) (c d : ℚ) : ℂ :=
  ∑ r : Bits ι, query (sumAP D r) (diffAP D r) (queryMatrix D r A α β c d)

theorem enlarged_wave (D : ι → Axis) (A : Matrix ι ι ℚ) (hA : ∀ i j, A i j = A j i)
    (α β u v : ι → ℚ) (c d : ℚ) :
    enlarged D (wave u v) A α β c d = querySum D A (α+u) (β+v) c d := by
  rw [enlarged, tags, sum_sigma, querySum]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_product, query_eq]
  refine sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_
  rw [wave_chirp]
  exact chirp_on_indices hk hl A hA _ _ _ _

theorem enlarged_expansion (D : ι → Axis) (T : Finset τ) (a : τ → ℂ)
    (u v : τ → ι → ℚ) (A : Matrix ι ι ℚ) (hA : ∀ i j, A i j = A j i)
    (α β : ι → ℚ) (c d : ℚ) :
    enlarged D (expansion T a u v) A α β c d =
    ∑ t ∈ T, a t * querySum D A (α+u t) (β+v t) c d := by
  simp only [enlarged, expansion, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← enlarged_wave D A hA, enlarged, mul_sum]

/-- An exact expansion is only needed on the tested envelope. -/
theorem corr_queries (D : ι → Axis) (W : Weight ι) (hW : Supported D W)
    (T : Finset τ) (a : τ → ℂ) (u v : τ → ι → ℚ)
    (hE : ∀ x y, envelope D x y → W x y = expansion T a u v x y)
    (A : Matrix ι ι ℚ) (hA : ∀ i j, A i j = A j i) (α β : ι → ℚ) (c d : ℚ) :
    corr D W A α β c d =
    ∑ t ∈ T, a t * querySum D A (α+u t) (β+v t) c d := by
  rw [corr_eq_enlarged D W hW, ← enlarged_expansion D T a u v A hA, enlarged, enlarged]
  refine sum_congr rfl fun t ht => ?_
  rw [hE _ _ (envelope_decode ht)]

end Correlation.Polar
end
