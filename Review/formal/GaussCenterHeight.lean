import Review.formal.GaussCenterScale

/-!
# Polynomial binary height of linear shifts and phase

One move increases the shift bound by at most 2+(d+1)²S. A squared
budget covers the accumulated constant phase, including all half-turns.
-/

noncomputable section
namespace ECDLP.Gauss.Packet
open Matrix Complex ECDLP.Gauss.Metric
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s t : Packet ι} {H : Matrix ι ι ℂ} {L R : Frame ι}
variable {D A B S N : ℕ}


structure CenterBound (s : Packet ι) (A : ℕ) : Prop where
  one : 1 ≤ A
  fst : ∀ i, |s.a i| ≤ (A:ℝ)
  snd : ∀ i, |s.b i| ≤ (A:ℝ)
  phase : |s.c| ≤ (A:ℝ)^2

def centerGrowth (d S : ℕ) := 2+(d+1)^2*S
def centerCap (d A S N : ℕ) := (centerGrowth d S)^N * A

theorem centerGrowth_two (d S : ℕ) : 2 ≤ centerGrowth d S := Nat.le_add_right _ _

omit [Fintype ι] [DecidableEq ι] in
theorem CenterBound.mono (h : CenterBound s A) (b : A ≤ B) : CenterBound s B :=
  ⟨h.one.trans b,fun i => (h.fst i).trans (Nat.cast_le.mpr b),
    fun i => (h.snd i).trans (Nat.cast_le.mpr b),
    h.phase.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr b) 2)⟩

omit [DecidableEq ι] in
theorem dot_limit {v w : ι → ℝ} {a b : ℝ} (hv : ∀ i, |v i| ≤ a) (hw : ∀ i, |w i| ≤ b) :
    |v ⬝ᵥ w| ≤ (Fintype.card ι:ℝ)*(a*b) := by
  rw [dotProduct]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [← Finset.card_univ,← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro i _
  rw [abs_mul]
  exact mul_le_mul (hv i) (hw i) (abs_nonneg _) ((abs_nonneg _).trans (hv i))

theorem linear_limit {K : Matrix ι ι ℤ} {v : ι → ℝ}
    (hk : ∀ i j, |K i j| ≤ (S:ℤ)) (hv : ∀ i, |v i| ≤ (A:ℝ)) :
    ∀ i, |(asR K *ᵥ v) i| ≤ (Fintype.card ι:ℝ)*(S*A) := by
  intro i
  exact dot_limit (v:=fun j => (K i j:ℝ)) (fun j => by exact_mod_cast hk i j) hv

omit [Fintype ι] [DecidableEq ι] in
theorem diag_limit {K : Matrix ι ι ℤ} (hk : ∀ i j, |K i j| ≤ (S:ℤ)) (i : ι) :
    |halfdiag K i| ≤ (S:ℝ) := by
  have e : |(K i i:ℝ)| ≤ (S:ℝ) := by exact_mod_cast hk i i
  change |(2:ℝ)⁻¹ * (K i i:ℝ)| ≤ _
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
  linarith [abs_nonneg (K i i:ℝ)]

private theorem linear_budget {d : ℕ} (ha : 1 ≤ A) :
    (A:ℝ) + d*((S:ℝ)*A) + S ≤ ((centerGrowth d S*A:ℕ):ℝ) := by
  have one : (1:ℝ) ≤ A := by exact_mod_cast ha
  have e := mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (α:=ℝ) S)
  rw [centerGrowth]
  push_cast
  linarith [show (0:ℝ) ≤ A + (d:ℝ)*S*A + (d:ℝ)^2*S*A by positivity]

private theorem phase_budget {d : ℕ} (ha : 1 ≤ A) :
    (A:ℝ)^2 + d*((S:ℝ)*A) + d*((A:ℝ)*(d*((S:ℝ)*A))) ≤ ((centerGrowth d S*A:ℕ):ℝ)^2 := by
  have one : (1:ℝ) ≤ A := by exact_mod_cast ha
  have e := mul_le_mul_of_nonneg_left (le_self_pow₀ one (by decide : (2:ℕ) ≠ 0))
    (show (0:ℝ) ≤ (d:ℝ)*S by positivity)
  rw [Nat.cast_mul,mul_pow]
  have g : (1:ℝ) ≤ centerGrowth d S :=
    Nat.one_le_cast.mpr (by have := centerGrowth_two d S; omega)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (le_self_pow₀ g (by decide : (2:ℕ) ≠ 0)) (sq_nonneg _))
  rw [centerGrowth]
  push_cast
  linarith [show (0:ℝ) ≤ (A:ℝ)^2 + (d:ℝ)*S*(A:ℝ)^2 + S*(A:ℝ)^2 by positivity]

theorem CenterBound.twist {K : Matrix ι ι ℤ} (h : CenterBound s A)
    (hk : ∀ i j, |K i j| ≤ (S:ℤ)) :
    CenterBound (s.twist K) (centerGrowth (Fintype.card ι) S*A) := by
  have b := h.mono (Nat.le_mul_of_pos_left A
    (show 0 < centerGrowth (Fintype.card ι) S by unfold centerGrowth; omega))
  have d := diag_limit hk
  have m := linear_limit hk h.fst
  refine ⟨b.one,b.fst,?_,?_⟩
  · intro i
    change |s.b i - (asR K *ᵥ s.a) i + halfdiag K i| ≤ _
    exact (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (h.snd i) (m i)))
      (d i)).trans (linear_budget h.one))
  · have c : |(s.a ⬝ᵥ asR K *ᵥ s.a)/2| ≤ |s.a ⬝ᵥ asR K *ᵥ s.a| := by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [abs_nonneg (s.a ⬝ᵥ asR K *ᵥ s.a)]
    exact (abs_sub _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add h.phase (dot_limit d h.fst)))
      (c.trans (dot_limit h.fst m))).trans (phase_budget h.one))

omit [Fintype ι] in
theorem CenterBound.flip (h : CenterBound s A) (i : ι) : CenterBound (s.flip i) (2*A) := by
  have b := h.mono (Nat.le_mul_of_pos_left A (by decide : 0 < 2))
  refine ⟨b.one,?_,?_,?_⟩
  · intro j
    by_cases e : j=i
    · subst j; simpa only [Packet.flip,Function.update_self] using b.snd i
    · simpa only [Packet.flip,Function.update_of_ne e] using b.fst j
  · intro j
    by_cases e : j=i
    · subst j; simpa only [Packet.flip,Function.update_self,abs_neg] using b.fst i
    · simpa only [Packet.flip,Function.update_of_ne e] using b.snd j
  · apply (abs_sub _ _).trans
    rw [abs_mul,Nat.cast_mul,Nat.cast_ofNat]
    have e := mul_le_mul (h.fst i) (h.snd i) (abs_nonneg _) (Nat.cast_nonneg _)
    linarith [h.phase, sq_nonneg (A:ℝ)]

theorem CenterBound.transform (h : CenterBound s A) {l : List (Move ι)}
    (hl : l.length ≤ N) (sm : ∀ m ∈ l, Move.Small S m) (scalar : ∀ m ∈ l, m ≠ .all) :
    CenterBound (s.transform l).2 (centerCap (Fintype.card ι) A S N) := by
  have g := centerGrowth_two (Fintype.card ι) S
  apply CenterBound.mono (B:=centerCap (Fintype.card ι) A S N)
    (A:=centerCap (Fintype.card ι) A S l.length) _
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hl))
  clear hl
  induction l generalizing s A with
  | nil => simpa [centerCap,Packet.transform] using h
  | cons m l ih =>
    have step : CenterBound (s.perform m).2 (centerGrowth (Fintype.card ι) S * A) := by
      cases m with
      | one i => exact (h.flip i).mono (Nat.mul_le_mul_right _ g)
      | all => exact (scalar _ (List.mem_cons_self ..) rfl).elim
      | shear K hk => exact h.twist (K:=K) (sm _ (List.mem_cons_self ..))
    rw [centerCap,List.length_cons,pow_succ,mul_assoc]
    exact ih step (fun u e => sm u (List.mem_cons_of_mem _ e))
      (fun u e => scalar u (List.mem_cons_of_mem _ e))

def basisCenter (d A B J : ℕ) := (1+d*(B+J))*A

theorem CenterBound.basis {U : Matrix ι ι ℤ} {J : ℕ} (h : CenterBound s A)
    (hu : ∀ i j, |U i j| ≤ (B:ℤ)) (hj : ∀ i j, |U⁻¹ i j| ≤ (J:ℤ)) :
    CenterBound (s.basis U) (basisCenter (Fintype.card ι) A B J) := by
  let n := Fintype.card ι
  have b := h.mono (Nat.le_mul_of_pos_left A
    (show 0 < 1 + n*(B+J) by omega))
  have bound (p : ℕ) (hp : p ≤ B+J) :
      (n:ℝ)*(p*A) ≤ (basisCenter n A B J:ℝ) := by
    rw [← mul_assoc]
    exact_mod_cast Nat.mul_le_mul_right A
      ((Nat.mul_le_mul_left n hp).trans (Nat.le_add_left _ 1))
  exact ⟨b.one,fun i => (linear_limit hu h.fst i).trans (bound B (Nat.le_add_right _ _)),
    fun i => (linear_limit (K:=U⁻¹ᵀ) (fun k l => hj l k) h.snd i).trans
      (bound J (Nat.le_add_left _ _)),b.phase⟩

end ECDLP.Gauss.Packet
