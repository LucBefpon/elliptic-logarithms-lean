import Review.formal.GaussLagrangian

/-!
# Bounding each coordinate of the dual sum in the original integer basis

The full frame is size controlled before any Fourier transformation.
After unimodular reindexing, a Cartesian box therefore suffices. There
is no second reduction or enumeration in skew coordinates.
-/

noncomputable section
namespace ECDLP.Gauss
open Complex Matrix ECDLP.Gauss.Metric
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Metric
theorem coord_bound {G : Matrix ι ι ℝ} (hg : G.PosDef) (x : ι → ℝ) (i : ι) :
    (x i)^2 ≤ G i i * (x ⬝ᵥ G⁻¹ *ᵥ x) := by
  let w := G⁻¹ *ᵥ x
  let z : ι → ℝ := Pi.single i (x i)
  have sym : Gᵀ = G := by simpa [IsHermitian] using hg.isHermitian
  have gu := G.isUnit_iff_isUnit_det.mp hg.isUnit
  have eq : G *ᵥ w = x := by unfold w; rw [mulVec_mulVec,mul_nonsing_inv _ gu,one_mulVec]
  have a : z ⬝ᵥ x = x i*x i := by rw [show z=Pi.single i (x i) from rfl,single_dotProduct]
  have b : w ⬝ᵥ G *ᵥ z = x i*x i := by
    rw [dotProduct_mulVec,← mulVec_transpose,sym,eq,dotProduct_comm,a]
  have c : z ⬝ᵥ G *ᵥ z = x i*(G i i*x i) := by
    unfold z
    rw [single_dotProduct, show (G *ᵥ Pi.single i (x i)) i = _ from dotProduct_single _ _ _]
  have n := hg.posSemidef.dotProduct_mulVec_nonneg (G i i • w-z)
  simp only [star_trivial,mulVec_sub,mulVec_smul,eq,sub_dotProduct,smul_dotProduct,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,a,b,c,dotProduct_comm w x] at n
  change _ ≤ G i i * (x ⬝ᵥ w)
  apply le_of_mul_le_mul_left _ (show 0 < G i i from hg.diag_pos)
  linarith

theorem primal_bound {G : Matrix ι ι ℝ} (hg : G.PosDef) (x : ι → ℝ) (i : ι) :
    (x i)^2 ≤ G⁻¹ i i * (x ⬝ᵥ G *ᵥ x) := by
  have h := coord_bound hg.inv x i
  rwa [nonsing_inv_nonsing_inv G (G.isUnit_iff_isUnit_det.mp hg.isUnit)] at h

omit [DecidableEq ι] in
theorem nonneg {G : Matrix ι ι ℝ} (hg : G.PosDef) (x : ι → ℝ) :
    0 ≤ (x ⬝ᵥ G *ᵥ x) := by simpa using hg.posSemidef.dotProduct_mulVec_nonneg x
end Metric

namespace Packet
variable {s t : Packet ι} {F : Frame ι}

theorem axis_decay (hf : s.Good F) (ht : t.Valid)
    (e : t.H.map re = (gram s.H F)⁻¹) : t.AxisDecay := by
  have unit := ht.2.unit ht.1
  rw [e,isUnit_nonsing_inv_det_iff] at unit
  intro x i
  apply (Metric.primal_bound (real_posdef ht) x i).trans
  apply mul_le_mul_of_nonneg_right _ (Metric.nonneg (real_posdef ht) x)
  rw [e,nonsing_inv_nonsing_inv _ unit]
  exact hf.2.2 i

theorem transform_decay (hs : s.Valid) (hf : s.Good F) {B : ℕ} (hb : F.Bounded B) :
    ∃ l : List (Move ι),
      l.length ≤ Frame.maxMoves (Fintype.card ι) B ∧
      (∀ m ∈ l, Move.Small (Frame.maxShear (Fintype.card ι) B) m) ∧
      (F.walk l).q = 0 ∧ IsUnit (F.walk l).p.det ∧
      (s.transform l).1 ≠ 0 ∧ (s.result F l).Valid ∧
      s.theta = (s.transform l).1 * (s.result F l).theta ∧
      (s.result F l).H.map re = (gram s.H F)⁻¹ ∧
      (s.result F l).AxisDecay ∧ (s.result F l).Decay := by
  obtain ⟨l,a,b,c,d,e,v,f,g⟩ := reduce hs hf.1 hf.2.1 hb
  have h := axis_decay hf v g
  exact ⟨l,a,b,c,d,e,v,f,g,h,h.decay⟩

end Packet
end ECDLP.Gauss

