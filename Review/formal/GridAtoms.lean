import Review.formal.GridTensor

/-!
The Gaussian mixture has rational centers and widths. Each noninitial
term is indexed by a dyadic level and one of the two short boundary
bands. The scalar coefficient has magnitude at most one.
-/
noncomputable section
namespace ECDLP.Poisson
open Finset Real

abbrev Atom := Option (Σ _ : ℕ, ℤ)

def nodes (n : ℕ) : Finset Atom :=
  insert none (((range (levels n)).sigma (fun i => band (2^i) (scheme n).L)).image some)

def multiplicity : Atom → ℤ
  | none => 1
  | some ⟨j,_⟩ => 2*(2:ℤ)^j

def sample : Atom → ℤ
  | none => 0
  | some ⟨_,r⟩ => r

def amplitude (n : ℕ) : Atom → ℝ
  | none => 1/(scheme n).k
  | some ⟨j,r⟩ => (scheme n).delta (2^j) r / (scheme n).k

def center (a B : ℤ) (t : Atom) : ℚ :=
  (a:ℚ) - 1/2 + sample t * (B:ℚ)/multiplicity t

def span (n : ℕ) (B : ℤ) (t : Atom) : ℚ :=
  (width n:ℚ)*B/multiplicity t

theorem multi_pos (t : Atom) : 0 < multiplicity t := by
  rcases t with _ | ⟨i,s⟩ <;> simp [multiplicity]

theorem span_pos (n : ℕ) {B : ℤ} (b : 0<B) (t : Atom) : 0 < span n B t := by
  have h := multi_pos t
  have u : 0 < width n := lt_of_lt_of_le (by norm_num) (width_lower n)
  unfold span; positivity

theorem amplitude_le (n : ℕ) (t : Atom) : |amplitude n t| ≤ 1 := by
  have k := (scheme n).large
  have h := (scheme n).kp
  rcases t with _ | ⟨i,s⟩
  · rw [amplitude, abs_div, abs_one,abs_of_pos h,div_le_iff₀ h]; linarith
  · rw [amplitude, abs_div, abs_of_pos h,div_le_iff₀ h]
    linarith [(scheme n).delta_bound (2^i) s]

theorem node_count (n : ℕ) : (nodes n).card ≤ 1 + levels n * (8*(width n)^2) := by
  rw [nodes, card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective _),
    card_sigma, add_comm]
  exact terms n

theorem atom_at (n : ℕ) (a : ℤ) {B : ℤ} (b : 0<B) (x : ℤ) (t : Atom) :
    gauss (span n B t) (center a B t) x =
    gauss (scheme n).k (coord a B (multiplicity t) x) (sample t) := by
  rw [swap_gauss a b (multi_pos _)]
  simp [span,center,scheme]

theorem mixture (n : ℕ) (a : ℤ) {B : ℤ} (b : 0<B) (x : ℤ) :
    (scheme n).sparse a B (levels n) x =
      ∑ t ∈ nodes n, amplitude n t * gauss (span n B t) (center a B t) x := by
  simp_rw [atom_at n a b]
  rw [nodes,sum_insert (by simp),sum_image (by exact (Option.some_injective _).injOn),sum_sigma]
  unfold Scale.sparse Scale.raw
  rw [add_div,sum_div]
  simp only [amplitude,multiplicity,sample,coord_double, Scale.edge, sum_div, div_mul_eq_mul_div,
    one_mul]

end ECDLP.Poisson
