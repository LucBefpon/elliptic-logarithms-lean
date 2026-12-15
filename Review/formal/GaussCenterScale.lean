import Review.formal.GaussGraphBounds

/-!
# The denominators of shifts never grow along a word

For initial common denominator D, use 2D for each linear shift and
2(2D)² for the constant phase. This already pays for every occurrence
of the half-diagonal characteristic and every term quadratic in shifts.
-/

noncomputable section
namespace ECDLP.Gauss.Packet
open Matrix Complex ECDLP.Gauss.Metric
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s t : Packet ι} {H : Matrix ι ι ℂ} {L R : Frame ι}
variable {D A B S N : ℕ}

variable {x y : ℝ} {E : ℕ}

def Scaled (D : ℕ) (x : ℝ) : Prop := ∃ a : ℤ, (D:ℝ)*x = a

theorem Scaled.add (hx : Scaled D x) (hy : Scaled D y) : Scaled D (x+y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a+b,by rw [mul_add,ha,hb,Int.cast_add]⟩

theorem Scaled.neg (hx : Scaled D x) : Scaled D (-x) := by
  obtain ⟨a,ha⟩ := hx
  exact ⟨-a,by rw [mul_neg,ha,Int.cast_neg]⟩

theorem Scaled.sub (hx : Scaled D x) (hy : Scaled D y) : Scaled D (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem Scaled.times (hx : Scaled D x) (z : ℤ) : Scaled D ((z:ℝ)*x) := by
  obtain ⟨a,ha⟩ := hx
  exact ⟨z*a,by rw [mul_left_comm,ha,Int.cast_mul]⟩

theorem Scaled.mul (hx : Scaled D x) (hy : Scaled E y) : Scaled (D*E) (x*y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a*b,by rw [Nat.cast_mul,mul_mul_mul_comm,ha,hb,Int.cast_mul]⟩

theorem Scaled.extend (hx : Scaled D x) (E : ℕ) : Scaled (E*D) x := by
  obtain ⟨a,ha⟩ := hx
  exact ⟨(E:ℤ)*a,by rw [Nat.cast_mul,mul_assoc,ha,Int.cast_mul,Int.cast_natCast]⟩

theorem Scaled.half (hx : Scaled D x) : Scaled (2*D) (x/2) := by
  obtain ⟨a,ha⟩ := hx
  exact ⟨a,by rw [←ha,Nat.cast_mul,Nat.cast_ofNat]; ring⟩

omit [DecidableEq ι] in
theorem Scaled.sum {v : ι → ℝ} (h : ∀ i, Scaled D (v i)) : Scaled D (∑ i, v i) := by
  unfold Scaled at h
  choose z hz using h
  exact ⟨∑ i, z i,by rw [Finset.mul_sum,Int.cast_sum]; simp only [hz]⟩

omit [DecidableEq ι] in
theorem Scaled.dot {v w : ι → ℝ} (hv : ∀ i, Scaled D (v i)) (hw : ∀ i, Scaled E (w i)) :
    Scaled (D*E) (v ⬝ᵥ w) := Scaled.sum (fun i => (hv i).mul (hw i))

theorem Scaled.linear (K : Matrix ι ι ℤ) {v : ι → ℝ} (hv : ∀ i, Scaled D (v i)) :
    ∀ i, Scaled D ((asR K *ᵥ v) i) := fun i => Scaled.sum (fun j => (hv j).times (K i j))

omit [DecidableEq ι] [Fintype ι] in
theorem Scaled.halfdiag (K : Matrix ι ι ℤ) (i : ι) (D : ℕ) :
    Scaled (2*D) (Packet.halfdiag K i) := by
  refine ⟨(D:ℤ)*K i i,?_⟩
  simp only [Packet.halfdiag,diagR,Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_natCast,
    Nat.cast_mul,Nat.cast_ofNat]
  ring

def phaseDen (D : ℕ) := 2*((2*D)*(2*D))

structure ExactCenters (s : Packet ι) (D : ℕ) : Prop where
  fst : ∀ i, Scaled (2*D) (s.a i)
  snd : ∀ i, Scaled (2*D) (s.b i)
  phase : Scaled (phaseDen D) s.c

omit [DecidableEq ι] [Fintype ι] in
theorem ExactCenters.start (ha : ∀ i, Scaled D (s.a i)) (hb : ∀ i, Scaled D (s.b i))
    (hc : Scaled D s.c) : ExactCenters s D :=
  ⟨fun i => (ha i).extend _,fun i => (hb i).extend _,((hc.extend 2).extend (2*D)).extend 2⟩

omit [Fintype ι] in
theorem ExactCenters.flip (h : ExactCenters s D) (i : ι) : ExactCenters (s.flip i) D := by
  constructor
  · intro j
    by_cases e : j=i
    · subst j; simpa only [Packet.flip,Function.update_self] using h.snd i
    · simpa only [Packet.flip,Function.update_of_ne e] using h.fst j
  · intro j
    by_cases e : j=i
    · subst j; simpa only [Packet.flip,Function.update_self] using (h.fst i).neg
    · simpa only [Packet.flip,Function.update_of_ne e] using h.snd j
  · exact h.phase.sub (((h.fst i).mul (h.snd i)).extend 2)

theorem ExactCenters.twist (h : ExactCenters s D) (K : Matrix ι ι ℤ) :
    ExactCenters (s.twist K) D := by
  have m := Scaled.linear K h.fst
  have k := fun i => Scaled.halfdiag K i D
  exact ⟨h.fst,fun i => ((h.snd i).sub (m i)).add (k i),
    (h.phase.add ((Scaled.dot k h.fst).extend 2)).sub (Scaled.dot h.fst m).half⟩

theorem ExactCenters.basis (h : ExactCenters s D) (U : Matrix ι ι ℤ) :
    ExactCenters (s.basis U) D :=
  ⟨Scaled.linear U h.fst,Scaled.linear U⁻¹ᵀ h.snd,h.phase⟩

theorem ExactCenters.transform (h : ExactCenters s D) {l : List (Move ι)}
    (hl : ∀ m ∈ l, m ≠ .all) : ExactCenters (s.transform l).2 D := by
  induction l generalizing s with
  | nil => exact h
  | cons m l ih =>
    have step : ExactCenters (s.perform m).2 D := by
      cases m with
      | one i => exact h.flip i
      | all => exact (hl _ (List.mem_cons_self ..) rfl).elim
      | shear K _ => exact h.twist K
    exact ih step (fun k e => hl k (List.mem_cons_of_mem _ e))

end ECDLP.Gauss.Packet
