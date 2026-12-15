import Review.formal.GaussDecay

/-!
# An explicit height bound for the initial integer frame

Given bounds for the imaginary entries and for the diagonal entries of
the real part and its inverse, every short frame has a polynomial cap.
This theorem concerns size. It does not prescribe an efficient way to
find the short frame.
-/

noncomputable section
namespace ECDLP.Gauss.Packet
open Complex Matrix ECDLP.Gauss.Metric
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s : Packet ι} {F : Frame ι} {A : ℕ}

structure Controls (s : Packet ι) (A : ℕ) : Prop where
  re_le : ∀ i, s.H.map re i i ≤ (A:ℝ)
  inv_le : ∀ i, (s.H.map re)⁻¹ i i ≤ (A:ℝ)
  im_le : ∀ i j, |s.H.map im i j| ≤ (A:ℝ)

def cap (d A : ℕ) : ℕ := (1+d*A) * (A * ((d+1)^2*2) + 1)

theorem cap_real (ι : Type) [Fintype ι] (A : ℕ) :
    (cap (Fintype.card ι) A:ℝ) =
      (1+(Fintype.card ι:ℝ)*A) * (A*envelope ι+1) := by
  simp [cap,envelope]

theorem controls (s : Packet ι) : ∃ A, s.Controls A := by
  let B (i j : ι) := ⌈s.H.map re i i⌉₊ + ⌈(s.H.map re)⁻¹ i i⌉₊ + ⌈|s.H.map im i j|⌉₊
  let A := Finset.univ.sup fun i => Finset.univ.sup (B i)
  have h (i j : ι) : B i j ≤ A :=
    (Finset.le_sup (s:=Finset.univ) (f:=B i) (Finset.mem_univ j)).trans
      (Finset.le_sup (s:=Finset.univ) (f:=fun k => Finset.univ.sup (B k)) (Finset.mem_univ i))
  refine ⟨A,?_,?_,?_⟩
  · intro i
    apply (Nat.le_ceil _).trans
    exact Nat.cast_le.mpr ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (h i i)))
  · intro i
    apply (Nat.le_ceil _).trans
    exact Nat.cast_le.mpr ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (h i i)))
  · intro i j
    apply (Nat.le_ceil _).trans
    exact Nat.cast_le.mpr ((Nat.le_add_left _ _).trans (h i j))

private theorem root_bound {x t : ℝ} (h : x^2 ≤ t) : |x| ≤ t+1 := by
  nlinarith [sq_abs x,sq_nonneg (|x|-1)]

theorem bounded_column (hs : s.Valid) (ha : s.Controls A)
    (p q : ι → ℝ) (h : lengthSq s.H p q ≤ envelope ι) (i : ι) :
    |p i| ≤ (cap (Fintype.card ι) A:ℝ) ∧ |q i| ≤ (cap (Fintype.card ι) A:ℝ) := by
  let u := p + s.H.map im *ᵥ q
  let T := (A:ℝ)*envelope ι + 1
  have tp : 0 < T := by unfold T; have := envelope_pos ι; positivity
  have hy := real_posdef hs
  have a := Metric.nonneg hy.inv u
  have b := Metric.nonneg hy q
  change (u ⬝ᵥ (s.H.map re)⁻¹ *ᵥ u) + (q ⬝ᵥ s.H.map re *ᵥ q) ≤ envelope ι at h
  have u_le : |u i| ≤ T := root_bound ((Metric.coord_bound hy u i).trans
    (mul_le_mul (ha.re_le i) (by linarith : u ⬝ᵥ (s.H.map re)⁻¹ *ᵥ u ≤ envelope ι)
      a (Nat.cast_nonneg _)))
  have q_le (j : ι) : |q j| ≤ T := root_bound ((Metric.primal_bound hy q j).trans
    (mul_le_mul (ha.inv_le j) (by linarith : q ⬝ᵥ s.H.map re *ᵥ q ≤ envelope ι)
      b (Nat.cast_nonneg _)))
  have m : |(s.H.map im *ᵥ q) i| ≤ (Fintype.card ι:ℝ)*(A*T) := by
    unfold mulVec dotProduct
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [← Finset.card_univ, ← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro j _
    rw [abs_mul]
    exact mul_le_mul (ha.im_le i j) (q_le j) (abs_nonneg _) (Nat.cast_nonneg _)
  rw [cap_real]
  change |p i| ≤ (1+(Fintype.card ι:ℝ)*A) * T ∧ |q i| ≤ (1+(Fintype.card ι:ℝ)*A) * T
  constructor
  · have eq : p i = u i - (s.H.map im *ᵥ q) i := by simp [u]
    rw [eq]
    exact (abs_sub _ _).trans ((add_le_add u_le m).trans_eq (by ring))
  · exact (q_le i).trans (le_mul_of_one_le_left tp.le (by
      exact le_add_of_nonneg_right (by positivity)))

theorem bounded_frame (hs : s.Valid) (hf : s.Good F) (ha : s.Controls A) :
    F.Bounded (cap (Fintype.card ι) A) := by
  intro i j
  have h := hf.2.2 j
  rw [gram_axis] at h
  have e := bounded_column hs ha _ _ h i
  exact_mod_cast e

/-- A bounded-height primitive isotropic frame exists for every valid packet,
and the bounded Fourier word realizes the stated dual energy exactly. -/
theorem reduced (hs : s.Valid) (ha : s.Controls A) :
    let B := cap (Fintype.card ι) A
    ∃ (F : Frame ι) (l : List (Move ι)),
      s.Good F ∧ F.Bounded B ∧
      l.length ≤ Frame.maxMoves (Fintype.card ι) B ∧
      (∀ m ∈ l, Move.Small (Frame.maxShear (Fintype.card ι) B) m) ∧
      (F.walk l).q = 0 ∧ IsUnit (F.walk l).p.det ∧
      (s.transform l).1 ≠ 0 ∧ (s.result F l).Valid ∧
      s.theta = (s.transform l).1 * (s.result F l).theta ∧
      (s.result F l).H.map re = (gram s.H F)⁻¹ ∧
      (s.result F l).AxisDecay ∧ (s.result F l).Decay := by
  obtain ⟨F,hf⟩ := short_frame hs
  have hb := bounded_frame hs hf ha
  obtain ⟨l,hl⟩ := transform_decay hs hf hb
  exact ⟨F,l,hf,hb,hl⟩

theorem decay_exists (hs : s.Valid) :
    ∃ (t : Packet ι) (a : ℂ), a ≠ 0 ∧ t.Valid ∧ t.AxisDecay ∧ t.Decay ∧
      s.theta = a * t.theta := by
  obtain ⟨A,ha⟩ := controls s
  obtain ⟨F,l,_,_,_,_,_,_,ne,v,e,_,ax,h⟩ := reduced hs ha
  exact ⟨s.result F l,(s.transform l).1,ne,v,ax,h,e⟩

end ECDLP.Gauss.Packet

