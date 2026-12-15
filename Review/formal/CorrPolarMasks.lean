import Review.formal.CorrPolarError

/-!
Factor a product of one-dimensional finite Fourier expansions and apply the
correlation identity.  The divisor restriction is optional, and the two
mask families may differ.
-/
noncomputable section
namespace Correlation.Polar
set_option autoImplicit false
open Finset
open scoped ComplexConjugate

variable {ι : Type}

abbrev Masks (ι : Type) := ι → ℤ → ℂ

/-- Per-axis frequency sets, rational frequencies and complex coefficients. -/
structure Modes (ι : Type) where
  band : ι → Finset ℤ
  freq : ι → ℤ → ℚ
  coeff : ι → ℤ → ℂ

def Modes.synth (S : Modes ι) : Masks ι := fun i x =>
  ∑ k ∈ S.band i, S.coeff i k * character (S.freq i k * x)

def Modes.shift (S : Modes ι) (k : Point ι) (i : ι) := S.freq i (k i)

variable [Fintype ι]

def productMask (f : Masks ι) (x : Point ι) := ∏ i, f i (x i)

def paired (f g : Masks ι) : Weight ι :=
  fun x y => productMask f x * conj (productMask g y)

def Modes.coefficient (S : Modes ι) (k : Point ι) := ∏ i, S.coeff i (k i)

def Modes.joint (S T : Modes ι) (p : Point ι × Point ι) :=
  S.coefficient p.1 * conj (T.coefficient p.2)

theorem character_sum (q : ι → ℚ) : character (∑ i, q i) = ∏ i, character (q i) := by
  simp only [character, Rat.cast_sum, sum_mul, Complex.exp_sum]

variable [DecidableEq ι]

def Modes.tuples (S : Modes ι) := Fintype.piFinset S.band

theorem Modes.synth_prod (S : Modes ι) (x : Point ι) :
    productMask S.synth x = ∑ k ∈ S.tuples,
      S.coefficient k * character (S.shift k ⬝ᵥ embed x) := by
  rw [productMask]
  simp only [synth, prod_univ_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [prod_mul_distrib, dotProduct, character_sum]
  rfl

theorem paired_synth (S T : Modes ι) (x y : Point ι) :
    paired S.synth T.synth x y =
    expansion (S.tuples ×ˢ T.tuples) (S.joint T) (S.shift ∘ Prod.fst) (T.shift ∘ Prod.snd) x y := by
  rw [paired, Modes.synth_prod, Modes.synth_prod, map_sum, sum_mul, expansion, sum_product]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  simp only [map_mul, Modes.joint, wave, Function.comp_apply]
  ring

theorem paired_supported (D : ι → Axis) (f g : Masks ι)
    (hf : ∀ i n, n ∉ (D i).left → f i n = 0)
    (hg : ∀ i n, n ∉ (D i).right → g i n = 0) : Supported D (paired f g) := by
  intro x y h
  rw [paired, productMask, productMask]
  rcases h with hx|hy
  · rw [leftBox, Fintype.mem_piFinset, not_forall] at hx
    obtain ⟨i,hi⟩ := hx
    rw [prod_eq_zero (mem_univ i) (hf i _ hi), zero_mul]
  · rw [rightBox, Fintype.mem_piFinset, not_forall] at hy
    obtain ⟨i,hi⟩ := hy
    rw [prod_eq_zero (f := fun j => g j (y j)) (mem_univ i) (hg i _ hi), map_zero, mul_zero]

/-- Exact restricted correlation as a sum of bilinear queries.  The hypotheses
on the one-dimensional syntheses only require the periodized mask values. -/
theorem mask_queries (D : ι → Axis) (f g : Masks ι)
    (hf : ∀ i n, n ∉ (D i).left → f i n = 0)
    (hg : ∀ i n, n ∉ (D i).right → g i n = 0) (S T : Modes ι)
    (hs : ∀ i n, S.synth i n = f i (residue (D i).a (D i).w n))
    (ht : ∀ i n, T.synth i n = g i (residue (D i).b (D i).v n))
    (A : Matrix ι ι ℚ) (hA : ∀ i j, A i j = A j i) (α β : ι → ℚ) (c d : ℚ) :
    corr D (paired f g) A α β c d =
    ∑ k ∈ S.tuples, ∑ l ∈ T.tuples,
      (S.coefficient k * conj (T.coefficient l)) *
        querySum D A (α+S.shift k) (β+T.shift l) c d := by
  rw [corr_queries D _ (paired_supported D f g hf hg) (S.tuples ×ˢ T.tuples)
    (S.joint T) (S.shift ∘ Prod.fst) (T.shift ∘ Prod.snd) _ A hA, sum_product]
  · rfl
  · intro x y h
    rw [← paired_synth, paired, paired]
    have hx : productMask S.synth x = productMask f x := by
      refine prod_congr rfl fun i _ => ?_
      exact (hs i _).trans (periodized_eq (D i).pw (h i).1 (f i) (hf i))
    have hy : productMask T.synth y = productMask g y := by
      refine prod_congr rfl fun i _ => ?_
      exact (ht i _).trans (periodized_eq (D i).pv (h i).2 (g i) (hg i))
    rw [hx, hy]

/-- Without a divisor restriction the correlation is a product of two
weighted sums, with conjugation on the second sum. -/
theorem corr_product (D : ι → Axis) (hm : ∀ i, (D i).m = 1)
    (f g : Masks ι) (A : Matrix ι ι ℚ) (α β : ι → ℚ) (c d : ℚ) :
    corr D (paired f g) A α β c d =
    (∑ x ∈ leftBox D, productMask f x * chirp A α c x) *
      conj (∑ y ∈ rightBox D, productMask g y * chirp A β d y) := by
  have he : pairs D = leftBox D ×ˢ rightBox D :=
    filter_true_of_mem (fun _ _ i => by rw [hm]; exact one_dvd _)
  rw [corr, he, sum_product, map_sum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [paired, map_mul]
  ring

end Correlation.Polar
end
