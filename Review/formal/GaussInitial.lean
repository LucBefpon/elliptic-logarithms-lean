import Review.formal.GaussAmbient
import Review.formal.GaussEnvelope

/-!
# The executable rational frame realizes the required metric

The dimension index is flattened only for the rational reduction.
The two blocks are unflattened and passed unchanged to the Fourier
word interface. Every field of Packet.Good is proved for this frame.
-/

namespace ECDLP.Gauss.Quotient.Ambient
open Matrix
open DLog.RationalGeometry (QMat QV QCols castMatrix castVec)
open DLog.GramMatrix (Valid change)
open DLog.Realization (ZMat)
open DLog.Kannan (onTail project)
open DLog.FastMatrix (tabulate tabulate_eq)
open scoped Matrix

variable {n : ℕ}

variable {d : ℕ}


open ECDLP.Gauss.Metric
open DLog.GramShortest (normSq)
variable {R : Type}

def left (x : Fin (rank d) → R) (i : Fin d) := x ((order d).symm (.inl i))
def right (x : Fin (rank d) → R) (i : Fin d) := x ((order d).symm (.inr i))

theorem dot [CommRing R] (x y : Fin (rank d) → R) :
    x ⬝ᵥ y = left x ⬝ᵥ left y + right x ⬝ᵥ right y := by
  rw [dotProduct,← (order d).symm.sum_comp,Fintype.sum_sum_type]
  rfl

theorem unpack [CommRing R] (x : Fin (rank d) → R) (A : Matrix (Both d) (Both d) R) :
    (A.submatrix (order d) (order d)) *ᵥ x =
    (A *ᵥ Sum.elim (left x) (right x)) ∘ (order d) := by
  rw [submatrix_mulVec_equiv]
  have e : x ∘ (order d).symm = Sum.elim (left x) (right x) :=
    (Sum.elim_comp_inl_inr _).symm
  rw [e]

theorem alternating (x y : Fin (rank d) → ℤ) :
    x ⬝ᵥ omega d *ᵥ y = left x ⬝ᵥ right y - right x ⬝ᵥ left y := by
  rw [omega,unpack,dot]
  have e (v : Both d → ℤ) : left (v ∘ order d) = v ∘ Sum.inl ∧
      right (v ∘ order d) = v ∘ Sum.inr := by
    constructor <;> funext i <;> simp [left,right]
  rw [(e _).1,(e _).2]
  simp [skew,fromBlocks_mulVec,sub_eq_add_neg, Matrix.neg_mulVec]

def extract (X : Columns (rank d) d) : Frame (Fin d) :=
  ⟨Matrix.of (fun i j => left (X.col j) i),Matrix.of (fun i j => right (X.col j) i)⟩

theorem extract_iso {s : State (rank d)} (hj : s.J=omega d)
    {X : Columns (rank d) d} (hx : Output s X) : (extract X).Isotropic := by
  ext i j
  have e := hx.iso i j
  rw [hj,alternating] at e
  exact sub_eq_zero.mp e

theorem extract_prim {s : State (rank d)} {X : Columns (rank d) d} (h : Output s X) :
    (extract X).Primitive := by
  have e (i : Fin d) := h.prim (Pi.single i 1)
  choose u hu using e
  refine ⟨Matrix.of (fun i => left (u i)), Matrix.of (fun i => right (u i)),?_⟩
  ext i j
  have a : X.col j ⬝ᵥ u i = (Pi.single i 1 : Fin d → ℤ) j := congrFun (hu i) j
  rw [dotProduct_comm,dot,Pi.single_apply] at a
  change left (u i) ⬝ᵥ left (X.col j) + right (u i) ⬝ᵥ right (X.col j) =
    (1 : ZMat d) i j
  rw [a,Matrix.one_apply]
  simp [eq_comm]

variable {w : QV d} {M : QMat d}

theorem norm_formula (w : QV d) (M : QMat d) (z : Fin (rank d) → ℤ) :
    let p := left (ratVec z)
    let q := right (ratVec z)
    let v := p + M *ᵥ q
    normSq (start w M).G z =
      (∑ i, w i * v i * (w i * v i)) + ∑ i, (w i)⁻¹ * q i * ((w i)⁻¹ * q i) := by
  change ratVec z ⬝ᵥ (start w M).G *ᵥ ratVec z = _
  rw [start_G,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,basis,tabulate_eq,unpack]
  have red (v : Both d → ℚ) : (v ∘ order d) ⬝ᵥ (v ∘ order d) = v ⬝ᵥ v := by
    exact (order d).sum_comp (fun j => v j * v j)
  rw [red,lattice,fromBlocks_mulVec,sumElim_dotProduct_sumElim]
  simp [← mulVec_mulVec, mul_add,dotProduct,Matrix.mulVec_diagonal]

open Complex in
def Matches (s : Packet (Fin d)) (w : QV d) (M : QMat d) : Prop :=
  s.H.map re = diagonal (fun i => ((w i:ℝ)⁻¹)^2) ∧ s.H.map im = castMatrix M

variable {s : Packet (Fin d)}

open Complex in
theorem Matches.inv (h : Matches s w M) (hw : ∀ i, w i ≠ 0) :
    (s.H.map re)⁻¹ = diagonal (fun i => (w i:ℝ)^2) := by
  rw [h.1]
  apply Matrix.inv_eq_right_inv
  rw [diagonal_mul_diagonal]
  have nz (i : Fin d) : (w i:ℝ) ≠ 0 := by exact_mod_cast hw i
  simp [nz]

theorem metric (h : Matches s w M) (hw : ∀ i, w i ≠ 0)
    (X : Columns (rank d) d) (j : Fin d) :
    gram s.H (extract X) j j = (normSq (start w M).G (X.col j) : ℝ) := by
  rw [gram_axis, norm_formula]
  let z := X.col j
  let p := left (ratVec z)
  let q := right (ratVec z)
  have ep : (fun i => ((extract X).p i j:ℝ)) = castVec p := by
    funext i; simp [extract,castVec,p,left,ratVec,z]
  have eq : (fun i => ((extract X).q i j:ℝ)) = castVec q := by
    funext i; simp [extract,castVec,q,right,ratVec,z]
  rw [ep, eq, lengthSq, h.inv hw, h.1,h.2, ← DLog.RationalGeometry.cast_mulVec,
    ← DLog.RationalGeometry.cast_add]
  simp only [dotProduct, Matrix.mulVec_diagonal,castVec, Rat.cast_add, Rat.cast_sum,
    Rat.cast_mul, Rat.cast_inv]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> dsimp only [p,q,z] <;> ring

/-- Compute the frame with no real-valued operations. -/
def frame (w : QV d) (M : QMat d) : Frame (Fin d) :=
  extract (build d (start w M))

theorem good (hw : ∀ i, w i ≠ 0) (hm : Mᵀ=M) (h : Matches s w M) :
    s.Good (frame w M) := by
  have out := correct d (regular hw hm)
  refine ⟨extract_iso rfl out,extract_prim out,?_⟩
  intro j
  unfold frame
  rw [metric h hw]
  have e : Packet.envelope (Fin d) = (limit d:ℝ) := by
    simp [Packet.envelope,limit]
  rw [e]
  exact Rat.cast_le.mpr (out.size j)

end ECDLP.Gauss.Quotient.Ambient


namespace ECDLP.Gauss.Quotient.Ambient
open Matrix
open DLog.RationalGeometry (QMat QV QCols castMatrix castVec)
open DLog.GramMatrix (Valid change)
open DLog.Realization (ZMat)
open DLog.Kannan (onTail project)
open DLog.FastMatrix (tabulate tabulate_eq)
open scoped Matrix

variable {n : ℕ}

variable {d : ℕ}


open ECDLP.Gauss.Metric
variable {w : QV d} {M : QMat d} {s : Packet (Fin d)} {A : ℕ}

structure InputBound (w : QV d) (M : QMat d) (A : ℕ) : Prop where
  one : 1 ≤ A
  width : ∀ i, |w i| ≤ (A:ℚ)
  inv : ∀ i, |(w i)⁻¹| ≤ (A:ℚ)
  phase : ∀ i j, |M i j| ≤ (A:ℚ)

theorem controls (hw : ∀ i, w i ≠ 0) (h : Matches s w M) (ha : InputBound w M A) :
    s.Controls (A^2) := by
  constructor
  · intro i
    rw [h.1, diagonal_apply_eq, Nat.cast_pow]
    have hi : |(w i:ℝ)⁻¹| ≤ A := by exact_mod_cast ha.inv i
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hi _
  · intro i
    rw [h.inv hw, diagonal_apply_eq, Nat.cast_pow]
    have hi : |(w i:ℝ)| ≤ A := by exact_mod_cast ha.width i
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hi _
  · intro i j
    rw [h.2]
    have hi : |(M i j:ℝ)| ≤ A := by exact_mod_cast ha.phase i j
    exact hi.trans (Nat.cast_le.mpr (Nat.le_self_pow (by decide) A))

/-- The actual rational frame can be used without any choice of short
vectors in the packet reduction. The word is still existential here. -/
theorem constructed (hs : s.Valid) (hw : ∀ i, w i ≠ 0) (hm : Mᵀ=M) (h : Matches s w M)
    (ha : s.Controls A) :
    let B := Packet.cap d A
    let F := frame w M
    s.Good F ∧ F.Bounded B ∧ nodes d (start w M) ≤ d * (32*(2*d+1))^(2*d) ∧
    ∃ l : List (Move (Fin d)),
      l.length ≤ Frame.maxMoves d B ∧
      (∀ m ∈ l, Move.Small (Frame.maxShear d B) m) ∧
      (F.walk l).q = 0 ∧ IsUnit (F.walk l).p.det ∧
      (s.transform l).1 ≠ 0 ∧ (s.result F l).Valid ∧
      s.theta = (s.transform l).1 * (s.result F l).theta ∧
      (s.result F l).H.map Complex.re = (gram s.H F)⁻¹ ∧
      (s.result F l).AxisDecay ∧ (s.result F l).Decay := by
  have hg := good hw hm h
  have hb := Packet.bounded_frame hs hg ha
  rw [Fintype.card_fin] at hb
  refine ⟨hg,hb,(construction d (regular hw hm)).2,?_⟩
  simpa only [Fintype.card_fin] using Packet.transform_decay hs hg hb

end ECDLP.Gauss.Quotient.Ambient
