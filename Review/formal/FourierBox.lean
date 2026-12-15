import Review.formal.PolarPhase

/-!
# A common interface for the real parts of sharp quadratic sums
The numerator is rounded to sixteenths. The tolerance 4 therefore gives
a uniformly bounded error of one quarter. Arbitrary integer functions
are accepted and sampled only at the polarization points.
-/
namespace ECDLP.FourierBox
set_option autoImplicit false
open Laurent Polar Finset
open scoped ComplexConjugate

abbrev Oracle := ∀ {d : ℕ}, Vec (Fin d) → Vec (Fin d) → ℕ →
  (Vec (Fin d) → ℤ) → ℕ → ℕ → ℤ

def Accurate (o : Oracle) :=
  ∀ {d : ℕ} (lo B : Vec (Fin d)) (T : ℕ) (F : Vec (Fin d) → ℤ) (j a : ℕ),
    0 < T → (∀ i, 0 < B i) →
    |(o lo B T F j a:ℝ) - 16*(∑ y ∈ Poisson.box lo B, (phase F T j a).twist y).re| ≤ 4

variable {D : Type} [Fintype D] [DecidableEq D] {d : ℕ} (e : D ≃ Fin d)
    (o : Oracle) (lo B : Vec D) (T : ℕ) (F : Vec D → ℤ)

def pull (z : Vec (Fin d)) := z ∘ e

def sample (j a : ℕ) := o (lo ∘ e.symm) (B ∘ e.symm) T (F ∘ pull e) j a

omit [Fintype D] [DecidableEq D] in
theorem quad_pull (q : Quad F) : Quad (F ∘ pull e) := by
  intro x y z
  exact q (pull e x) (pull e y) (pull e z)

theorem mem_pull (z : Vec (Fin d)) :
    z ∈ Poisson.box (lo ∘ e.symm) (B ∘ e.symm) ↔ pull e z ∈ Poisson.box lo B := by
  simp only [Poisson.box,Fintype.mem_piFinset,Function.comp_apply,pull]
  exact ⟨fun h i => by simpa using h (e i),fun h i => by simpa using h (e.symm i)⟩

theorem change (f : Vec D → ℂ) :
    (∑ z ∈ Poisson.box (lo ∘ e.symm) (B ∘ e.symm), f (pull e z)) =
    ∑ y ∈ Poisson.box lo B, f y := by
  refine sum_bij' (fun z _ => pull e z) (fun y _ => y ∘ e.symm)
    (fun _ h => (mem_pull ..).mp h) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y h
    rw [mem_pull]
    simpa [pull,Function.comp_def]
  · intro z _
    ext
    simp [pull]
  · intro y _
    ext
    simp [pull]

theorem sample_spec (ok : Accurate o) (size : ∀ i, 0 < B i) (p : 0 < T) (j a : ℕ)
    (q : Quad F) (A : Vec D → ℕ) (agr : ∀ y ∈ Poisson.box lo B, F y = A y) :
    |(sample e o lo B T F j a:ℝ) - 16*
      (Histogram.inner (Poisson.box lo B) (Deform.phaseIndex A) (2*(j:ℤ)) T a).re| ≤ 4 := by
  have u := ok (lo ∘ e.symm) (B ∘ e.symm) T (F ∘ pull e) j a p (fun i => size _)
  rw [fourier _ _ (quad_pull e F q) p _ _ _ (A ∘ pull e)
    (fun z hz => agr _ ((mem_pull ..).mp hz))] at u
  unfold Histogram.inner at *
  change |(sample e o lo B T F j a:ℝ) - 16*
    (∑ z ∈ Poisson.box (lo ∘ e.symm) (B ∘ e.symm),
      Histogram.phase T (Deform.phaseIndex A (pull e z) - 2*(j:ℤ)) a).re| ≤ 4 at u
  rw [change e lo B (fun y => Histogram.phase T (Deform.phaseIndex A y - 2*(j:ℤ)) a)] at u
  exact u

def layout (d : ℕ) (a : Gates) : Ax (Fin d) a ≃ Fin (d+a.length*4) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

end ECDLP.FourierBox
