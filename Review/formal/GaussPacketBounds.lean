import Review.formal.GaussCenterHeight

/-!
# Exact rational envelopes at the output and every intermediate prefix

All caps depend only on original heights, the original denominator
and the word bounds. In particular the matrix denominator bound is
independent of the order and conditioning of individual pivots.
-/
noncomputable section
namespace ECDLP.Gauss.Packet
open Matrix Complex ECDLP.Gauss.Metric
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s t : Packet ι} {H : Matrix ι ι ℂ} {L R : Frame ι}
variable {D A B S N : ℕ}


structure Origin (s : Packet ι) (D A : ℕ) : Prop where
  positive : 0 < D
  clears : Clears D s.H
  matrix : ∀ i j, ‖s.H i j‖ ≤ (A:ℝ)
  exactCenters : ExactCenters s D
  centers : CenterBound s A

structure Envelope (s : Packet ι) (D B A : ℕ) : Prop where
  matrix : Certified s.H B
  exactCenters : ExactCenters s D
  centers : CenterBound s A

theorem Origin.transform (o : Origin s D A) (hs : s.Valid) {l : List (Move ι)}
    (hl : l.length ≤ N) (sm : ∀ m ∈ l, Move.Small S m) (scalar : ∀ m ∈ l, m ≠ .all) :
    Envelope (s.transform l).2 D (graphCap (Fintype.card ι) D A S N)
      (centerCap (Fintype.card ι) A S N) :=
  ⟨transformed_matrix hs o.positive o.clears o.matrix hl sm scalar,
    o.exactCenters.transform scalar, o.centers.transform hl sm scalar⟩

theorem Origin.prefix (o : Origin s D A) (hs : s.Valid) {u l : List (Move ι)}
    (hl : l.length ≤ N) (sm : ∀ m ∈ l, Move.Small S m) (scalar : ∀ m ∈ l, m ≠ .all)
    (hu : u <+: l) :
    Envelope (s.transform u).2 D (graphCap (Fintype.card ι) D A S N)
      (centerCap (Fintype.card ι) A S N) :=
  o.transform hs (hu.length_le.trans hl) (fun m hm => sm m (hu.subset hm))
    (fun m hm => scalar m (hu.subset hm))

theorem Origin.pivot (o : Origin s D A) (hs : s.Valid) {u l : List (Move ι)}
    (hl : l.length ≤ N) (sm : ∀ m ∈ l, Move.Small S m) (scalar : ∀ m ∈ l, m ≠ .all)
    (hu : u <+: l) (i : ι) :
    let U := graphCap (Fintype.card ι) D A S N
    let v := ((s.transform u).2.H i i)⁻¹
    ‖v‖ ≤ (U:ℝ) ∧ ∃ E : ℕ, 0 < E ∧ E ≤ U^2 ∧ (E:ℂ)*v ∈ plane :=
  (o.prefix hs hl sm scalar hu).matrix.inverse i i ((keeps_transform hs (leftFrame ι) u).valid.2.ne i)

theorem Envelope.basis {U : Matrix ι ι ℤ} {J K : ℕ} (h : Envelope s D B A)
    (hu : ∀ i j, |U i j| ≤ (K:ℤ)) (hj : ∀ i j, |U⁻¹ i j| ≤ (J:ℤ)) :
    Envelope (s.basis U) D (basisCap (Fintype.card ι) B J)
      (basisCenter (Fintype.card ι) A K J) :=
  ⟨h.matrix.basis hj,h.exactCenters.basis U,h.centers.basis hu hj⟩

def wordCap (d B S N : ℕ) := (Frame.growth d S)^N*B
def reindexCap (d B S N : ℕ) := Quotient.cofactorCap d (wordCap d B S N)
def finalMatrix (d D A B S N : ℕ) :=
  basisCap d (graphCap d D A S N) (reindexCap d B S N)
def finalCenter (d A B S N : ℕ) :=
  basisCenter d (centerCap d A S N) (wordCap d B S N) (reindexCap d B S N)

section Finite
variable {d : ℕ} {F : Frame (Fin d)} {p : Packet (Fin d)} {l : List (Move (Fin d))}

theorem reindex_limits (hb : F.Bounded B) (hl : l.length ≤ N) (sm : ∀ m ∈ l, Move.Small S m)
    (hu : IsUnit (F.walk l).p.det) :
    Quotient.ZLimit (F.walk l).pᵀ (wordCap d B S N) ∧
    Quotient.ZLimit ((F.walk l).pᵀ)⁻¹ (reindexCap d B S N) := by
  have h := walk_cap hb hl sm
  rw [Fintype.card_fin] at h
  have lim : Quotient.ZLimit (F.walk l).pᵀ (wordCap d B S N) := fun i j => (h j i).1
  have u : IsUnit (F.walk l).pᵀ := by rw [isUnit_iff_isUnit_det,det_transpose]; exact hu
  have a := lim.unitInv u le_rfl
  rw [Quotient.unitInv_eq u] at a
  exact ⟨lim,a⟩

theorem Origin.result (o : Origin p D A) (hs : p.Valid) (hb : F.Bounded B) (hl : l.length ≤ N)
    (sm : ∀ m ∈ l, Move.Small S m) (scalar : ∀ m ∈ l, m ≠ .all)
    (hu : IsUnit (F.walk l).p.det) :
    Envelope (p.result F l) D (finalMatrix d D A B S N) (finalCenter d A B S N) := by
  obtain ⟨a,b⟩ := reindex_limits hb hl sm hu
  have e := (o.transform hs hl sm scalar).basis (U:=(F.walk l).pᵀ) a b
  rw [Fintype.card_fin] at e
  exact e

theorem Origin.selected (o : Origin p D A) (hs : p.Valid) (hf : p.Good F) (hb : F.Bounded B) :
    let S := Frame.maxShear d B
    let N := Frame.lengthCap d B
    Envelope (p.result F (F.select B)) D
      (finalMatrix d D A B S N) (finalCenter d A B S N) := by
  obtain ⟨hl,sm,sc,_,hu⟩ := Frame.select_spec hf.1 hf.2.1 hb
  exact o.result hs hb hl sm sc hu

end Finite
end ECDLP.Gauss.Packet
