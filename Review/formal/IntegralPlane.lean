import Review.formal.PacketDet

/-!
An elementary denominator certificate for the Fourier multiplier.
For this purpose it suffices to work in the subring of complex numbers
with integral real and imaginary parts. Its nonzero elements have norm
at least one.
-/
noncomputable section
namespace ECDLP.Gauss.Packet
open Matrix Complex ECDLP.Gauss.Metric

def plane : Subring ℂ where
  carrier := {z | ∃ a b : ℤ, z = a + b*I}
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d, by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    refine ⟨a*c-b*d,a*d+b*c,?_⟩
    push_cast
    linear_combination (b:ℂ)*d*I_sq
  neg_mem' := by
    rintro _ ⟨a,b,rfl⟩
    exact ⟨-a,-b,by push_cast; ring⟩
  zero_mem' := ⟨0,0,by simp⟩
  one_mem' := ⟨1,0,by simp⟩

theorem I_mem : I ∈ plane := ⟨0,1,by simp⟩

theorem plane_int (z : ℤ) : (z:ℂ) ∈ plane := ⟨z,0,by simp⟩
theorem plane_nat (z : ℕ) : (z:ℂ) ∈ plane := ⟨z,0,by simp⟩

theorem norm_ge {z : ℂ} (h : z ∈ plane) (ne : z ≠ 0) : 1 ≤ ‖z‖ := by
  obtain ⟨a,b,eq⟩ := h
  by_cases u : a = 0
  · have v : b ≠ 0 := by intro v; simp [eq,u,v] at ne
    have e : z.im = (b:ℝ) := by simp [eq]
    apply le_trans _ (abs_im_le_norm z)
    rw [e]
    exact_mod_cast (show (1:ℤ) ≤ |b| by rw [le_abs]; omega)
  · have e : z.re = (a:ℝ) := by simp [eq]
    apply le_trans _ (abs_re_le_norm z)
    rw [e]
    exact_mod_cast (show (1:ℤ) ≤ |a| by rw [le_abs]; omega)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem integral_det {A : Matrix ι ι ℂ} (h : ∀ i j, A i j ∈ plane) :
    A.det ∈ plane := by
  let T : Matrix ι ι plane := Matrix.of fun i j => ⟨A i j,h i j⟩
  have e : A = plane.subtype.mapMatrix T := rfl
  rw [e,←RingHom.map_det]
  exact T.det.property

def Clears (D : ℕ) (H : Matrix ι ι ℂ) : Prop := ∀ i j, (D:ℂ)*H i j ∈ plane

omit [DecidableEq ι] in
theorem clear_signal {D : ℕ} {H : Matrix ι ι ℂ} (clr : Clears D H) (F : Frame ι) :
    Clears D (signal H F) := by
  intro i j
  simp only [signal,of_apply,mul_sub,mulVec,dotProduct]
  refine plane.sub_mem (plane.mul_mem (plane_nat _) (plane_int _)) ?_
  rw [mul_left_comm,Finset.mul_sum]
  refine plane.mul_mem I_mem (plane.sum_mem fun k _ => ?_)
  rw [←mul_assoc]
  exact plane.mul_mem (clr _ _) (plane_int _)

theorem integral_lower {D : ℕ} (hd : 0<D) {A : Matrix ι ι ℂ} (clr : Clears D A)
    (ne : A.det ≠ 0) :
    1 ≤ (D:ℝ)^(Fintype.card ι) * ‖A.det‖ := by
  have mem := integral_det (A:=(D:ℂ) • A) (fun i j => clr i j)
  rw [det_smul] at mem
  have low := norm_ge mem (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hd.ne')) ne)
  simpa [norm_mul,norm_pow] using low

theorem bounded_multiplier {s : Packet ι} (hs : s.Valid) {F : Frame ι} {l : List (Move ι)}
    (hq : (F.walk l).q = 0) (hu : IsUnit (F.walk l).p.det)
    {D : ℕ} (hd : 0<D) (clr : Clears D s.H) :
    ‖(s.transform l).1‖ ≤ (D:ℝ)^(Fintype.card ι) := by
  have h := amplification hs hq hu
  have ne : (signal s.H F).det ≠ 0 := by
    intro bad
    simp [bad] at h
  have lower := integral_lower hd (clear_signal clr F) ne
  have u := le_of_mul_le_mul_right (h.le.trans lower) (norm_pos_iff.mpr ne)
  have d : (1:ℝ) ≤ D := by exact_mod_cast hd
  nlinarith [one_le_pow₀ (n:=Fintype.card ι) d]

end ECDLP.Gauss.Packet
