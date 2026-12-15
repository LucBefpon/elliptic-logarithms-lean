import Review.formal.CorrPacket

/-!
# Obtain a nonzero reference from the same restricted correlation estimator

The quadratic part stays fixed. Varying the low bits of the rational linear
term realizes exactly the characters of the finite twist grid.
-/
noncomputable section
namespace Correlation.Reduction
open Finset
set_option autoImplicit false
variable {d p R : ℕ}

/-- The exact period-product condition for a vector of positive scales. -/
def Fits (p R : ℕ) (s : Fin d → ℕ) : Prop :=
  (∀ i, 0 < s i) ∧ (∏ i, 16 * p * s i) ≤ 2^R ∧ ∀ i, 16 * p * s i ≤ 2^(2*Nat.sqrt R)

def reference (p : ℕ) (s k : Fin d → ℕ) : Packet d where
  scale := s
  len i := Window.refLength p (s i)
  start := 0
  linear i := k i / (2 : ℚ)^Twist.widths p s i
  constant := 0

theorem allowed_reference (hp : 0 < p) {s : Fin d → ℕ} (hs : Fits p R s) (k : Fin d → ℕ) :
    Allowed p R (reference p s k) := by
  refine ⟨hs.1, fun i => ?_, hs.2⟩
  dsimp only [reference, Window.refLength]
  split
  · exact ⟨by decide,Nat.mul_pos hp (hs.1 i)⟩
  · exact ⟨Nat.mul_pos hp (hs.1 i),le_rfl⟩

def purePhase (A : Form d) (x : Vec d) : ℝ :=
  (Polar.quadratic A 0 0 (Polar.embed x) : ℝ)

theorem ref_domain (p : ℕ) (s k : Fin d → ℕ) :
    domain p (reference p s k) = Window.refBox p s := by
  simp [domain, reference, Window.refBox]

theorem ref_term (p : ℕ) (A : Form d) (s k : Fin d → ℕ) (x : Vec d) :
    term p A (reference p s k) x =
      Twist.phaseWeight (Window.refWeight p s) (purePhase A) x *
        Twist.character (Twist.widths p s) k x := by
  have hf : Polar.productMask (weights p (reference p s k)) x = (Window.refWeight p s x : ℂ) := by
    simp only [Polar.productMask, weights, reference, Window.refWeight, Pi.zero_apply,
      Complex.ofReal_prod]
  rw [term, hf, Twist.phaseWeight, Twist.character_eq, mul_assoc, ← Complex.exp_add, ← mul_add,
    Polar.chirp, Polar.character, mul_comm _ (2 * (Real.pi:ℂ) * Complex.I)]
  congr 3
  simp only [purePhase, reference, Polar.quadratic, zero_dotProduct, add_zero, Complex.ofReal_ratCast,
    Rat.cast_add]
  simp only [dotProduct, Polar.embed, Rat.cast_sum, Rat.cast_mul, Complex.ofReal_ratCast,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, Rat.cast_intCast]

theorem ref_value (p : ℕ) (A : Form d) (s k : Fin d → ℕ) :
    value p A (reference p s k) =
      Twist.amplitude (Twist.widths p s) (Window.refBox p s)
        (Twist.phaseWeight (Window.refWeight p s) (purePhase A)) k := by
  simp only [value, ref_domain, ref_term, Twist.amplitude]

def compare (p : ℕ) (o : Estimator d) (s : Fin d → ℕ) : Twist.Estimate d :=
  fun r b => (o (reference p s b) (reference p s b) (fun i => Twist.widths p s i - r i)).1

def selected (p : ℕ) (o : Estimator d) (s : Fin d → ℕ) :=
  reference p s (Twist.select (Twist.widths p s) (compare p o s)).1

theorem accurate {A : Form d} {o : Estimator d} (hp : 0 < p) (ho : Reliable p R A o)
    {s : Fin d → ℕ} (hs : Fits p R s) :
    Twist.Accurate (Twist.widths p s) (Window.refBox p s)
      (Twist.phaseWeight (Window.refWeight p s) (purePhase A))
      (Twist.tolerance R) (compare p o s) := by
  let f : Twist.Estimate d :=
    fun r b => (o (reference p s b) (reference p s b) (fun i => Twist.widths p s i - r i)).2
  apply Twist.accurate_of_complex (f := f)
  intro r _ b _
  let X := reference p s b
  have hx := allowed_reference hp hs b
  have hm (i : Fin d) : Twist.widths p s i - r i ≤ R := by
    have h : Twist.widths p s i ≤ ∑ j, Twist.widths p s j :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact (Nat.sub_le _ _).trans (h.trans (Twist.widths_cost hp hs.1 hs.2.1))
  have h := ho X X hx hx (self_near X) _ hm
  simp only [X, asComplex, restricted, ref_term, ref_domain] at h
  exact h

theorem selection {A : Form d} {o : Estimator d} (hp : 0 < p) (ho : Reliable p R A o)
    {s : Fin d → ℕ} (hs : Fits p R s) :
    Allowed p R (selected p o s) ∧
    (Twist.select (Twist.widths p s) (compare p o s)).2.length ≤ 2 * R ∧
    3 / 4 ≤ ‖value p A (selected p o s)‖^2 := by
  obtain ⟨a,b⟩ := Window.reference_box hp hs.1
  have h := Twist.reference_selection hp hs.1 hs.2.1 a b (accurate hp ho hs)
  refine ⟨allowed_reference hp hs _,h.2.1,?_⟩
  rw [selected, ref_value]
  exact h.2.2.2.1

theorem unit_reference (hp : 0 < p) (A : Form d) (k : Fin d → ℕ) :
    value p A (reference p 1 k) = 1 := by
  have hz : (0 : Vec d) ∈ domain p (reference p 1 k) := by
    rw [ref_domain, Window.refBox_mem]
    intro i
    simp [hp]
  rw [value, sum_eq_single_of_mem 0 hz]
  · simp [term, Polar.productMask, weights, reference, Window.refLength, Window.mask_one,
      Window.sharp, Polar.chirp, Polar.character, Polar.quadratic, Polar.embed, dotProduct]
  · intro x _ hne
    have hn : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hne (funext h)
    obtain ⟨i,hi⟩ := hn
    have he : weights p (reference p 1 k) i (x i) = 0 := by
      simp only [weights, reference, Pi.one_apply, Window.refLength, ↓reduceIte, Pi.zero_apply,
        Window.mask_one, Window.sharp, Nat.cast_one]
      rw [ite_eq_right (by omega), Complex.ofReal_zero]
    rw [term, Polar.productMask, prod_eq_zero (mem_univ i) he, zero_mul]

end Correlation.Reduction
end
