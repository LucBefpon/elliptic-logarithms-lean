import Review.formal.GaussGraph

/-!
# One Gaussian integer denominator controls a matrix and all nonzero reciprocals

The ratio z = u/v with u and v in ℤ[i] and both norms at most B
has a positive real integer denominator at most B². Reversing the
ratio gives the same bound for the reciprocal whenever z is nonzero.
-/

noncomputable section
namespace ECDLP.Gauss.Packet
open Matrix Complex ECDLP.Gauss.Metric
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s t : Packet ι} {H : Matrix ι ι ℂ} {L R : Frame ι}
variable {D A B S N : ℕ}

open scoped ComplexConjugate

structure PlaneBound (z : ℂ) (B : ℕ) : Prop where
  mem : z ∈ plane
  size : ‖z‖ ≤ (B:ℝ)

def Certified (H : Matrix ι ι ℂ) (B : ℕ) : Prop :=
  ∃ v : ℂ, v ≠ 0 ∧ PlaneBound v B ∧ ∀ i j, PlaneBound (v*H i j) B

theorem plane_conj {z : ℂ} (h : z ∈ plane) : conj z ∈ plane := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨a,-b,by simp⟩

theorem plane_norm_sq {z : ℂ} (h : z ∈ plane) :
    ∃ E : ℕ, (E:ℝ) = ‖z‖^2 := by
  obtain ⟨a,b,rfl⟩ := h
  refine ⟨a.natAbs^2 + b.natAbs^2,?_⟩
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  have e (x : ℤ) : (x.natAbs:ℝ) = |(x:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  simp [e,sq]

theorem PlaneBound.norm_den {v : ℂ} (h : PlaneBound v B) (nz : v ≠ 0) :
    ∃ E : ℕ, 0 < E ∧ E ≤ B^2 ∧ (E:ℂ) = v * conj v := by
  obtain ⟨E,e⟩ := plane_norm_sq h.mem
  have p : 0 < (E:ℝ) := e.symm ▸ pow_pos (norm_pos_iff.mpr nz) 2
  have b : (E:ℝ) ≤ (B:ℝ)^2 := e.trans_le (pow_le_pow_left₀ (norm_nonneg _) h.size _)
  refine ⟨E,by exact_mod_cast p,by exact_mod_cast b,?_⟩
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,← e,Complex.ofReal_natCast]

theorem PlaneBound.clear {v z : ℂ} (h : PlaneBound v B) (nz : v ≠ 0) :
    ∃ E : ℕ, 0 < E ∧ E ≤ B^2 ∧ (v*z ∈ plane → (E:ℂ)*z ∈ plane) := by
  obtain ⟨E,hE,b,e⟩ := h.norm_den nz
  refine ⟨E,hE,b,fun a => ?_⟩
  rw [e,mul_right_comm]
  exact plane.mul_mem a (plane_conj h.mem)

theorem PlaneBound.ratio {v z : ℂ} (h : PlaneBound v B) (nz : v ≠ 0)
    (a : PlaneBound (v*z) B) : ‖z‖ ≤ (B:ℝ) := by
  have e := a.size
  rw [norm_mul] at e
  exact (le_mul_of_one_le_left (norm_nonneg _) (norm_ge h.mem nz)).trans e

omit [Fintype ι] [DecidableEq ι] in
theorem Certified.data (h : Certified H B) :
    (∃ E : ℕ, 0 < E ∧ E ≤ B^2 ∧ Clears E H) ∧ ∀ i j, ‖H i j‖ ≤ (B:ℝ) := by
  obtain ⟨v,nz,hv,a⟩ := h
  obtain ⟨E,hE,b,e⟩ := hv.norm_den nz
  refine ⟨⟨E,hE,b,fun i j => ?_⟩,fun i j => hv.ratio nz (a i j)⟩
  rw [e,mul_right_comm]
  exact plane.mul_mem (a i j).mem (plane_conj hv.mem)

omit [Fintype ι] [DecidableEq ι] in
theorem Certified.inverse (h : Certified H B) (i j : ι) (ne : H i j ≠ 0) :
    ‖(H i j)⁻¹‖ ≤ (B:ℝ) ∧
      ∃ E : ℕ, 0 < E ∧ E ≤ B^2 ∧ (E:ℂ) * (H i j)⁻¹ ∈ plane := by
  obtain ⟨v,nz,hv,a⟩ := h
  have f : PlaneBound (v*H i j*(H i j)⁻¹) B := by rw [mul_inv_cancel_right₀ ne]; exact hv
  have p := mul_ne_zero nz ne
  obtain ⟨E,hE,b,e⟩ := (a i j).clear (z:=(H i j)⁻¹) p
  exact ⟨(a i j).ratio p f,E,hE,b,e f.mem⟩

theorem determinant_size (h : ∀ i j, ‖H i j‖ ≤ (B:ℝ)) :
    ‖H.det‖ ≤ (Frame.maxDet (Fintype.card ι) B:ℝ) := by
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  have term (σ : Equiv.Perm ι) :
      ‖((Equiv.Perm.sign σ : ℤ):ℂ) * ∏ i, H (σ i) i‖ ≤ (B:ℝ)^(Fintype.card ι) := by
    rw [norm_mul,norm_prod,Complex.norm_intCast]
    have e : |((Equiv.Perm.sign σ : ℤ):ℝ)| = 1 := by
      exact_mod_cast (Int.isUnit_iff_abs_eq.mp (Equiv.Perm.sign σ).isUnit)
    rw [e,one_mul]
    calc
      _ ≤ ∏ _i : ι, (B:ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h _ i)
      _ = _ := by simp
  have b := Finset.sum_le_card_nsmul Finset.univ
    (fun σ : Equiv.Perm ι => ‖((Equiv.Perm.sign σ : ℤ):ℂ) * ∏ i, H (σ i) i‖)
    ((B:ℝ)^(Fintype.card ι)) (fun σ _ => term σ)
  rw [Finset.card_univ,Fintype.card_perm,nsmul_eq_mul] at b
  rw [Frame.maxDet,Nat.cast_mul,Nat.cast_pow]
  exact b

theorem determinant_bound (h : ∀ i j, PlaneBound (H i j) B) :
    PlaneBound H.det (Frame.maxDet (Fintype.card ι) B) :=
  ⟨integral_det (fun i j => (h i j).mem),determinant_size fun i j => (h i j).size⟩

theorem numerator_det (X Y : Matrix ι ι ℂ) (i j : ι) :
    (Y*X.adjugate) i j = (X.updateRow j (Y i)).det := by
  rw [Matrix.det_eq_sum_mul_adjugate_row _ j,Matrix.mul_apply]
  simp only [adjugate_apply, updateRow_self, updateRow_idem]

theorem from_graph {X Y : Matrix ι ι ℂ} (hx : ∀ i j, PlaneBound (X i j) B)
    (hy : ∀ i j, PlaneBound (Y i j) B) (ne : X.det ≠ 0) (e : I • (H*X) = Y) :
    Certified H (Frame.maxDet (Fintype.card ι) B) := by
  have a := determinant_bound hx
  have eq : Y*X.adjugate = (I*X.det) • H := by
    rw [←e,Matrix.smul_mul,Matrix.mul_assoc,mul_adjugate,Matrix.mul_smul,Matrix.mul_one,smul_smul]
  refine ⟨I*X.det,mul_ne_zero I_ne_zero ne,⟨plane.mul_mem I_mem a.mem,?_⟩,?_⟩
  · simpa only [norm_mul,norm_I,one_mul] using a.size
  · intro i j
    change PlaneBound (((I*X.det) • H) i j) _
    rw [←eq,numerator_det]
    apply determinant_bound
    intro k l
    by_cases q : k=j
    · rw [q,updateRow_self]
      exact hy _ _
    · rw [updateRow_ne q]
      exact hx _ _

end ECDLP.Gauss.Packet
