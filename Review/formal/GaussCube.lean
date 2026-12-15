import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Tactic

/-!
# A cube bound for square real lattices

This version uses the standard volume in real coordinate space. Only
the fundamental-domain facts in Mathlib's ZLattice.Basic are needed.
The translate argument is Blichfeldt's principle, also treated in
Mathlib.MeasureTheory.Group.GeometryOfNumbers.
-/

noncomputable section
namespace ECDLP.Gauss.Cube
open Matrix Module MeasureTheory Submodule Set
open scoped Matrix Pointwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem overlap (L : AddSubgroup (ι → ℝ)) [Countable L]
    {D A : Set (ι → ℝ)} (fund : IsAddFundamentalDomain L D volume)
    (ha : MeasurableSet A) (h : volume D < volume A) :
    ∃ x y : L, x ≠ y ∧ ((x +ᵥ A) ∩ (y +ᵥ A)).Nonempty := by
  by_contra! hno
  let part (x : L) := (x +ᵥ A) ∩ D
  have dis : Pairwise (fun i j => Disjoint (part i) (part j)) := by
    intro x y ne
    refine Set.disjoint_left.mpr ?_
    intro z hx hy
    have m : z ∈ (x +ᵥ A) ∩ (y +ᵥ A) := ⟨hx.1,hy.1⟩
    rw [hno x y ne] at m
    exact m
  have meas (x : L) : NullMeasurableSet (part x) volume :=
    (ha.nullMeasurableSet.vadd x).inter fund.nullMeasurableSet
  apply h.not_ge
  rw [fund.measure_eq_tsum A]
  exact (measure_iUnion₀ (dis.mono fun _ _ e => e.aedisjoint) meas).symm.trans_le
    (measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_right))

theorem box (b : Basis ι ℝ (ι → ℝ)) (h : |(Matrix.of b).det| = 1)
    [Nonempty ι] {r : ℝ} (hr : 1 < r) :
    ∃ z ∈ span ℤ (Set.range b), z ≠ (0 : ι → ℝ) ∧ ‖z‖ < r := by
  let A := Set.pi Set.univ fun _ : ι => Set.Ico (0:ℝ) r
  let L := (span ℤ (Set.range b)).toAddSubgroup
  have count : Countable L := inferInstanceAs (Countable (span ℤ (Set.range b)))
  have ha : MeasurableSet A := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have vol : volume (ZSpan.fundamentalDomain b) < volume A := by
    rw [ZSpan.volume_fundamentalDomain, h, ENNReal.ofReal_one]
    unfold A
    rw [volume_pi, Measure.pi_pi, Real.volume_Ico, sub_zero, Finset.prod_const,
        Finset.card_univ]
    exact one_lt_pow₀ (by simpa using (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < r)).mpr hr)
      Fintype.card_pos.ne'
  obtain ⟨x,y,ne,z,⟨v,hv,hx⟩,⟨w,hw,hy⟩⟩ :=
    overlap L (ZSpan.isAddFundamentalDomain' b volume) ha vol
  have eq : (x.val - y.val) = w-v := by
    change x.val + v = z at hx
    change y.val + w = z at hy
    rw [sub_eq_sub_iff_add_eq_add]
    exact hx.trans (hy.symm.trans (add_comm _ _))
  refine ⟨x.val-y.val,sub_mem x.property y.property,
    sub_ne_zero.mpr (fun e => ne (Subtype.ext e)),?_⟩
  rw [eq, pi_norm_lt_iff (by linarith : 0 < r)]
  intro i
  have a : 0 ≤ v i ∧ v i < r := hv i (Set.mem_univ i)
  have c : 0 ≤ w i ∧ w i < r := hw i (Set.mem_univ i)
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_lt]
  constructor <;> linarith

theorem closed_box (b : Basis ι ℝ (ι → ℝ)) (h : |(Matrix.of b).det| = 1)
    [Nonempty ι] : ∃ z ∈ span ℤ (Set.range b), z ≠ (0 : ι → ℝ) ∧ ‖z‖ ≤ 1 := by
  let V := span ℤ (Set.range b)
  let S := (_root_.Metric.closedBall (0 : ι → ℝ) 2 ∩ (V : Set (ι → ℝ))) \ {0}
  have hf : S.Finite := (ZSpan.setFinite_inter b (_root_.Metric.isBounded_closedBall ..)).sdiff
  have incl (z : ι → ℝ) (hz : z ∈ V) (ne : z ≠ 0) (hz2 : ‖z‖ ≤ 2) : z ∈ S :=
    ⟨⟨by simpa using hz2, hz⟩,ne⟩
  obtain ⟨z,hz,ne,hz2⟩ := box b h (show (1:ℝ)<2 by norm_num)
  obtain ⟨u,hu,hm⟩ := Set.exists_min_image S (fun x => ‖x‖) hf ⟨z,incl z hz ne hz2.le⟩
  refine ⟨u,hu.1.2,hu.2,?_⟩
  by_contra! big
  obtain ⟨v,hv,nv,lt⟩ := box b h big
  have bnd : ‖u‖ ≤ 2 := by simpa using hu.1.1
  exact lt.not_ge (hm v (incl v hv nv (lt.le.trans bnd)))

def lin {A : Matrix ι ι ℝ} (h : IsUnit A.det) : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) where
  toLinearMap := Matrix.toLin' A
  invFun := A⁻¹.mulVec
  left_inv x := by
    change A⁻¹ *ᵥ A *ᵥ x = _
    rw [mulVec_mulVec, nonsing_inv_mul _ h, one_mulVec]
  right_inv x := by
    change A *ᵥ A⁻¹ *ᵥ x = _
    rw [mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec]

theorem vector [Nonempty ι] (A : Matrix ι ι ℝ) (h : |A.det| = 1) :
    ∃ z : ι → ℤ, z ≠ 0 ∧ ‖A *ᵥ (fun i => (z i : ℝ))‖ ≤ 1 := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr
    (fun e => by rw [e,abs_zero] at h; exact zero_ne_one h)
  let b := (Pi.basisFun ℝ ι).map (lin hu)
  have e (i j : ι) : b i j = A j i := by
    change (Matrix.toLin' A (Pi.basisFun ℝ ι i)) j = _
    simp
  have eq : Matrix.of b = Aᵀ := Matrix.ext e
  have hb : |(Matrix.of b).det| = 1 := by rw [eq,det_transpose,h]
  obtain ⟨v,hv,nv,bv⟩ := closed_box b hb
  obtain ⟨z,hz⟩ := (mem_span_range_iff_exists_fun ℤ).mp hv
  refine ⟨z,?_,?_⟩
  · intro z0
    apply nv
    rw [← hz,z0]
    simp
  · have calcV : A *ᵥ (fun i => (z i : ℝ)) = v := by
      rw [← hz]
      funext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, e, mul_comm]
    rw [calcV]
    exact bv

end ECDLP.Gauss.Cube

