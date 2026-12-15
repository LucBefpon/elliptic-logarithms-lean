import Review.formal.GaussPlane

/-!
# Numeric bounds for both graph blocks of a bounded word

The graph calculation uses the original matrix only once. Each row
replacement determinant is bounded by d! times the dth power of the
scaled block height. This estimate applies to every prefix separately.
-/

noncomputable section
namespace ECDLP.Gauss.Packet
open Matrix Complex ECDLP.Gauss.Metric
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s t : Packet ι} {H : Matrix ι ι ℂ} {L R : Frame ι}
variable {D A B S N : ℕ}

variable {x y : ℂ}

theorem PlaneBound.mono (h : PlaneBound x A) (e : A ≤ B) : PlaneBound x B :=
  ⟨h.mem,h.size.trans (Nat.cast_le.mpr e)⟩

theorem PlaneBound.mul (h : PlaneBound x A) (g : PlaneBound y B) : PlaneBound (x*y) (A*B) := by
  refine ⟨plane.mul_mem h.mem g.mem,?_⟩
  rw [norm_mul,Nat.cast_mul]
  exact mul_le_mul h.size g.size (norm_nonneg _) (Nat.cast_nonneg _)

theorem PlaneBound.add (h : PlaneBound x A) (g : PlaneBound y B) : PlaneBound (x+y) (A+B) :=
  ⟨plane.add_mem h.mem g.mem, (norm_add_le _ _).trans
    ((add_le_add h.size g.size).trans_eq (Nat.cast_add _ _).symm)⟩

theorem PlaneBound.int {z : ℤ} (hz : |z| ≤ (B:ℤ)) : PlaneBound (z:ℂ) B := by
  refine ⟨plane_int z,?_⟩
  rw [Complex.norm_intCast]
  exact_mod_cast hz

theorem PlaneBound.nat (n : ℕ) : PlaneBound (n:ℂ) n :=
  ⟨plane_nat n,by simp⟩

theorem PlaneBound.timesI (h : PlaneBound x A) : PlaneBound (I*x) A :=
  ⟨plane.mul_mem I_mem h.mem,by simpa only [norm_mul,norm_I,one_mul] using h.size⟩

omit [DecidableEq ι] in
theorem PlaneBound.sum {f : ι → ℂ} (h : ∀ i, PlaneBound (f i) A) :
    PlaneBound (∑ i, f i) (Fintype.card ι * A) := by
  refine ⟨plane.sum_mem (fun i _ => (h i).mem),?_⟩
  apply (norm_sum_le _ _).trans
  rw [Nat.cast_mul,← Finset.card_univ,← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ (fun i _ => (h i).size)

omit [DecidableEq ι] in
theorem plane_matrix_mul {X Y : Matrix ι ι ℂ} (hx : ∀ i j, PlaneBound (X i j) A)
    (hy : ∀ i j, PlaneBound (Y i j) B) :
    ∀ i j, PlaneBound ((X*Y) i j) (Fintype.card ι * (A*B)) := by
  intro i j
  rw [Matrix.mul_apply]
  exact PlaneBound.sum fun k => (hx i k).mul (hy k j)

def blockCap (d D A B : ℕ) := d * (B*(D*A)) + D*B

theorem block_bounded {U V : Matrix ι ι ℤ} (hu : ∀ i j, |U i j| ≤ (B:ℤ))
    (hv : ∀ i j, |V i j| ≤ (B:ℤ))
    (hc : Clears D H) (ha : ∀ i j, ‖H i j‖ ≤ (A:ℝ)) :
    ∀ i j, PlaneBound (((D:ℂ) • block H U V) i j) (blockCap (Fintype.card ι) D A B) := by
  have left (i j : ι) : PlaneBound (asC U i j) B := PlaneBound.int (hu i j)
  have right (i j : ι) : PlaneBound (((D:ℂ) • (I • H)) i j) (D*A) := by
    rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]
    apply PlaneBound.timesI
    refine ⟨hc i j,?_⟩
    rw [norm_mul,Complex.norm_natCast,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (ha i j) (Nat.cast_nonneg _)
  intro i j
  rw [block,smul_add,← Matrix.mul_smul,Matrix.add_apply]
  exact (plane_matrix_mul left right i j).add ((PlaneBound.nat D).mul (PlaneBound.int (hv i j)))

theorem Tracks.certify (h : Tracks H t L R) (hl : L.Bounded B) (hr : R.Bounded B)
    (hd : 0 < D) (hc : Clears D H) (ha : ∀ i j, ‖H i j‖ ≤ (A:ℝ)) :
    Certified t.H (Frame.maxDet (Fintype.card ι) (blockCap (Fintype.card ι) D A B)) := by
  have hx := block_bounded (U:=L.q) (V:=R.q) (B:=B)
    (fun i j => (hl i j).2) (fun i j => (hr i j).2) hc ha
  have hy := block_bounded (U:=L.p) (V:=R.p) (B:=B)
    (fun i j => (hl i j).1) (fun i j => (hr i j).1) hc ha
  apply from_graph hx hy
  · rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hd.ne')) h.nz
  · rw [Matrix.mul_smul,smul_comm I,h.graph]

theorem leftFrame_bound (ι : Type) [DecidableEq ι] : (leftFrame ι).Bounded 1 := by
  intro i j
  simp [leftFrame,Matrix.one_apply]
  split <;> simp

theorem rightFrame_bound (ι : Type) [DecidableEq ι] : (rightFrame ι).Bounded 1 := by
  intro i j
  exact (leftFrame_bound ι i j).symm

theorem walk_cap {F : Frame ι} (hf : F.Bounded B) {l : List (Move ι)}
    (hl : l.length ≤ N) (sm : ∀ m ∈ l, Move.Small S m) :
    (F.walk l).Bounded ((Frame.growth (Fintype.card ι) S)^N*B) :=
  (hf.walk l sm).mono (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by unfold Frame.growth; omega) hl))

def graphCap (d D A S N : ℕ) :=
  Frame.maxDet d (blockCap d D A ((Frame.growth d S)^N))

theorem transformed_matrix (hs : s.Valid) (hd : 0 < D) (hc : Clears D s.H)
    (ha : ∀ i j, ‖s.H i j‖ ≤ (A:ℝ)) {l : List (Move ι)} (hl : l.length ≤ N)
    (sm : ∀ m ∈ l, Move.Small S m) (scalar : ∀ m ∈ l, m ≠ .all) :
    Certified (s.transform l).2.H (graphCap (Fintype.card ι) D A S N) := by
  have left := walk_cap (leftFrame_bound ι) hl sm
  have right := walk_cap (rightFrame_bound ι) hl sm
  rw [mul_one] at left right
  exact ((tracks_start hs).walk scalar).certify left right hd hc ha

def basisCap (d B J : ℕ) := B + d * (d*(J*B)*J)

theorem Certified.basis {U : Matrix ι ι ℤ} {J : ℕ} (h : Certified s.H B)
    (hj : ∀ i j, |U⁻¹ i j| ≤ (J:ℤ)) :
    Certified (s.basis U).H (basisCap (Fintype.card ι) B J) := by
  obtain ⟨v,nz,hv,b⟩ := h
  have x (i j : ι) : PlaneBound ((asC U⁻¹)ᵀ i j) J := PlaneBound.int (hj j i)
  have y (i j : ι) : PlaneBound (asC U⁻¹ i j) J := PlaneBound.int (hj i j)
  have z (i j : ι) : PlaneBound ((v • s.H) i j) B := b i j
  refine ⟨v,nz,hv.mono (Nat.le_add_right _ _),?_⟩
  intro i j
  change PlaneBound ((v • ((asC U⁻¹)ᵀ * s.H * asC U⁻¹)) i j) _
  rw [← Matrix.smul_mul,← Matrix.mul_smul]
  exact (plane_matrix_mul (plane_matrix_mul x z) y i j).mono (Nat.le_add_left _ _)

end ECDLP.Gauss.Packet
